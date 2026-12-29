import SQLean.DDLContract.StandalonePlacement
import SQLean.DDLContract.CopyRequirement
import SQLean.DDLContract.CreationRequirementJson
import SQLean.InitialCatalog.Administration

/-! Conditional table creation with an ordinary owner, explicit name
resolution and an optional family of unconstrained integer domains.
The declaration remains separate from its physical representation. -/
namespace SQLean.DDLContract.DeclarationActions
open Advanced SelectContract TableStorage
open Lean (Json toJson)

def profileName := "sqlean-pg16-table-declaration-actions-v0.1"

def conditions := [
  "The effective creation schema is public. The ordinary owner has CREATE there and TEMP on the database. There are no application relations, views, standalone composite types, overloads or other objects apart from the listed domains and their arrays.",
  "PostgreSQL 16.15 stock system objects, UTF8 collations, LZ4, heap and tablespaces apply. pg_catalog precedes public, with a private temporary schema for temporary placement.",
  "Each named domain is an unconstrained public integer domain with default privileges and no default value. Registration precedes any row writes and commit actions. System catalog modifications are disabled. No event hooks, concurrent catalog changes or resource failures intervene."]

def names (c : CreateTable) : TableNamespace.State :=
  let temp := StandalonePlacement.temporary c
  { InitialCatalog.tableNamespace temp with
    createSchemas := if temp then ["public","pg_temp"] else ["public"] }

def store (c : CreateTable) : TableStorage.State :=
  { InitialCatalog.storage (StandalonePlacement.temporary c) with
    lz4 := some true, builtinOpclasses := some true, builtinCasts := some true,
    additionalRoutines := some [], protectedHeaps := some InitialCatalog.Administration.heaps }

def profile (c : CreateTable) :=
  Profile.basicV37.withCollations (InitialCatalog.CreateTable.declaredCollations c)

structure Binding where
  field : Name
  domain : Name
  array : Bool
  deriving DecidableEq

private def binding? (col : Column) : Option Binding := do
  let .named schema n := col.type.name.scalarBase | none
  guard ((col.type.name matches .named .. | .array (.named ..)) &&
    schema.all (· == "public") && col.type.modifiers.isEmpty &&
    (serialType col.type).isNone && !InitialCatalog.catalogNames.contains n &&
    TableNamespace.idOK n && !n.startsWith "_" && n.utf8ByteSize < 63)
  return ⟨col.name,n,col.type.name.isArray⟩

def bindings (c : CreateTable) := c.columns.filterMap binding?

private def baseColumn (col : Column) : Column :=
  match binding? col with
  | none => col
  | some b => { col with type := ⟨if b.array then .array .int else .int,[]⟩ }

def base (c : CreateTable) : CreateTable :=
  { c with
    columns := c.columns.map baseColumn
    options := { c.options with declarations := c.options.declarations.map fun
      | .column col rs => .column (baseColumn col) rs
      | other => other } }

/-- Only representation-independent constraints are allowed on a
domain projection. In particular the projection cannot resolve a call,
cast, expression key, default or generated expression as an integer. -/
def simple (c : CreateTable) : Bool :=
  c.schema.all (· == "public") && c.options.partitionBy.isNone &&
    c.columns.all (·.defaultValue.isNone) && c.options.declarations.all (fun
      | .column _ rs => rs.all (fun r => r.clause matches .nullable _ | .key ..)
      | .key _ => true
      | .rule r => (r.clause matches .key ..)
      | _ => false)

def domains (c : CreateTable) := ((bindings c).map (·.domain)).eraseDups

def extended (c : CreateTable) : TableNamespace.State :=
  let s := names c
  { s with types := s.types ++ (domains c).flatMap (fun n => [("public",n),("public","_" ++ n)]) }

def Binding.physical (b : Binding) := if b.array then "_" ++ b.domain else b.domain

structure DomainRegistration (c : CreateTable) where
  present : (bindings c).isEmpty = false
  safe : simple c = true
  wellFormed : TableNamespace.wellFormed (extended c) = true
  vacant : ((extended c).types.contains ("public",c.name) ||
    (extended c).types.contains ("public","_" ++ c.name)) = false
  resolved : ∀ b ∈ bindings c, refId (extended c).types (extended c).searchPath
      ⟨none,b.physical⟩ = some ("public",b.physical)
  step : StandalonePlacement.Certificate (base c)

/-- Column positions cannot change when an unconstrained domain is
represented by its base type. Nominal identities remain in bindings. -/
theorem fieldNames (c : CreateTable) :
    (base c).columns.map (·.name) = c.columns.map (·.name) := by
  simp only [base,List.map_map]
  apply List.map_congr_left
  intro col _
  simp only [Function.comp_apply,baseColumn]
  split <;> rfl

private def domainRegistration? (c : CreateTable) : Option (DomainRegistration c) := do
  if present : (bindings c).isEmpty = false then
    if safe : simple c then
      let s := extended c
      if good : TableNamespace.wellFormed s then
        if vacant : (s.types.contains ("public",c.name) || s.types.contains ("public","_" ++ c.name)) = false then
          if found : (bindings c).all (fun b =>
              refId s.types s.searchPath ⟨none,b.physical⟩ == some ("public",b.physical)) then
            let step ← StandalonePlacement.certify? (base c)
            return ⟨present,safe,good,vacant,fun b mem => eq_of_beq (List.all_eq_true.mp found b mem),step⟩
          else none
        else none
      else none
    else none
  else none

structure Installed (c : CreateTable) where
  step : TableStorage.Certificate (profile c) [] [] (names c) (store c) c
  table : CatalogTable
  row : Stored
  allocated : step.result.tables = [table]
  placed : step.result.storage.stored = [row]

inductive Judgment (c : CreateTable) where
  | copy (proof : CopyRequirement.Missing (names c) c)
  | domains (proof : DomainRegistration c)
  | create (proof : Installed c)
  | reject (code : String) (proof : Refuted (profile c) [] [] (names c) (store c) c code)
  | definition (proof : DefinitionRefutation (profile c) [] [] (names c) (store c) c)
  | stock (proof : InitialCatalog.CreateTable.Rejection c)

theorem rejects {c : CreateTable}
    (bad : Refuted (profile c) [] [] (names c) (store c) c code) :
    ¬ Nonempty (Installed c) := by
  rintro ⟨ok⟩
  obtain ⟨_,failed,_⟩ := bad.reason
  rw [ok.step.transition] at failed
  contradiction

theorem absentSource {c : CreateTable} (missing : CopyRequirement.Missing (names c) c) :
    ¬ Nonempty (TableStorage.Certificate p tables ps (names c) st c) := missing.excludes

private def decide? (c : CreateTable) : Option (Judgment c) := do
  let s := names c
  if let some bad := (copyRequests c).attach.findSome? (fun ⟨ref,required⟩ => do
      guard (ref.schema.all s.namespaces.contains)
      match absent : refId s.relations s.searchPath ref with
      | none => some (⟨ref,required,absent⟩ : CopyRequirement.Missing s c)
      | some _ => none) then
    return .copy bad
  guard (!c.name.startsWith "pg_")
  if let some action := domainRegistration? c then return .domains action
  match TableStorage.analyze (profile c) [] [] s (store c) c with
  | .ok (.refuted code proof) => return .reject code proof
  | .ok (.definition proof) => return .definition proof
  | .ok (.certified step) =>
    match allocated : step.result.tables, placed : step.result.storage.stored with
    | [t],[r] => return .create ⟨step,t,r,allocated,placed⟩
    | _,_ => none
  | .error _ => return .stock (← InitialCatalog.CreateTable.refute? c)

/-- A guard is evaluated before source checks. Its target must be free
in this projection, even when no application table was supplied. -/
def slot (c : CreateTable) : Name × Name :=
  (if StandalonePlacement.temporary c then "pg_temp" else c.schema.getD "public",c.name)

/-- Integer-valued PostgreSQL tokens reach the storage hook in decimal
form. The sign is a separate token, so require the magnitude to fit the
scanner's signed 32-bit range. Leave fractional and exponent spellings
alone. Quoted text and identifiers do not pass through this reduction. -/
def integerText (text : String) : String :=
  match text.toInt? with
  | none => text
  | some i =>
    let rendered := toString i
    if i.natAbs ≤ 2147483647 ∧ rendered.toInt? = some i then rendered else text

theorem integerText_preserves (text : String) : (integerText text).toInt? = text.toInt? := by
  unfold integerText
  split
  · rfl
  · rename_i i h
    dsimp only
    split
    · rename_i valid
      exact valid.2.trans h.symm
    · rfl

def scannerOption (opt : RelationOption) : RelationOption :=
  match opt.value with
  | some (.number text) => {opt with value := some (.number (integerText text))}
  | _ => opt

def atStorage (c : CreateTable) : CreateTable :=
  {c with options := {c.options with writtenStorage := c.options.writtenStorage.map scannerOption}}

/-- A registration uses the original options in order with the same
keys. The only change is the representation of integer tokens. -/
theorem optionNames (c : CreateTable) :
    (atStorage c).options.writtenStorage.map (·.name) = c.options.writtenStorage.map (·.name) := by
  simp only [atStorage,List.map_map]
  apply List.map_congr_left
  intro opt _
  simp only [Function.comp_apply,scannerOption]
  split <;> rfl

theorem numericOption (names : List Name) (text : String) :
    ∃ value, scannerOption ⟨names,some (.number text)⟩ = ⟨names,some (.number value)⟩ ∧
      value.toInt? = text.toInt? := ⟨integerText text,rfl,integerText_preserves text⟩

structure Report (source : String) (c : CreateTable) where
  compact : IndexContract.Lookup.compact source = true
  empty : decodeCatalogJson source = .ok []
  vacant : (names c).relations.contains (slot c) = false
  result : Judgment (atStorage c)

/-- PostgreSQL can round long fractions across a floating-point option
boundary. Keep this branch open when no rounding proof is available. -/
private def stableOption (opt : RelationOption) : Bool :=
  match opt.value with
  | some (.number text) | some (.text text) =>
    !(opt.name.getLast?.any (["autovacuum_analyze_scale_factor","autovacuum_vacuum_cost_delay"].contains ·) &&
      text.length > 10 && text.contains '.')
  | _ => true

def check? (source : String) (c : CreateTable) : Option (Report source c) := do
  if compact : IndexContract.Lookup.compact source then
    match decoded : decodeCatalogJson source with
    | .ok [] =>
      let unguarded := {c with ifNotExists := false}
      guard (c.options.writtenStorage.all stableOption &&
        c.options.inherits.isEmpty && !(c.options.origin matches .partition ..) &&
        (CreationPrerequisites.defect unguarded).isNone &&
        (!c.ifNotExists || (!c.columns.isEmpty || (c.options.origin matches .typed _)) &&
          (copyRequests unguarded).isEmpty &&
          c.columns.all (fun col => (serialType col.type).isNone)) &&
        (CreationPrerequisites.missingParent? source c).isNone &&
        (CreationPrerequisites.missingReference? source c).isNone &&
        c.schema.all (fun n => n != "information_schema" && (!n.startsWith "pg_" || n == "pg_temp" ||
          (n == "pg_catalog" && protectedCreate (names c) InitialCatalog.Administration.heaps c))))
      if vacant : (names c).relations.contains (slot c) = false then
        return ⟨compact,decoded,vacant,← decide? (atStorage c)⟩
      else none
    | _ => none
  else none

def Report.issue (r : Report source c) : Option Diagnostic :=
  match r.result with
  | .copy _ => some ⟨"ddl.like_source","A required LIKE relation is absent from the projected namespace."⟩
  | .reject state _ => some ⟨"postgresql." ++ state,"The declaration fails a catalog or storage rule."⟩
  | .definition p => some ⟨"postgresql." ++ p.error.code,p.error.detail⟩
  | .stock p => some ⟨"postgresql." ++ p.error.code,p.error.detail⟩
  | _ => none

private def registration (t : CatalogTable) (r : Stored) (fields : List Binding) : Json :=
  let identity := fields.map fun b => Json.mkObj [("column",toJson b.field),("domain",toJson b.domain),
    ("array",toJson b.array),("schema","public"),("baseOid",toJson 23)]
  Json.mkObj [("name",toJson t.name),("persistence",toJson r.persistence),
    ("columns",toJson (t.columns.map (·.name))),("primaryKey",toJson t.primaryKey),
    ("domains",toJson identity),("onCommit",toJson r.onCommit)]

def Report.json (r : Report source c) : Json :=
  let (rule,reg,missing) := match r.result with
    | .copy p => ("missing-like", Json.null,toJson p.path)
    | .domains p => ("domain-registration",registration p.step.table p.step.row (bindings c),Json.null)
    | .create p => ("storage-registration",registration p.table p.row [],Json.null)
    | .reject _ _ => ("storage-refusal",Json.null,Json.null)
    | .definition _ => ("definition-refusal",Json.null,Json.null)
    | .stock _ => ("stock-refusal",Json.null,Json.null)
  Json.mkObj [("rule",toJson rule),("registration",reg),("missingSource",missing),
    ("table",toJson c.name),("schema",toJson c.schema),("owner","current-user"),
    ("ifNotExists",toJson c.ifNotExists),("vacant",toJson true)]

end SQLean.DDLContract.DeclarationActions
