import SQLean.DestinationPrerequisites
import SQLean.DDLContract.TableStorage
import SQLean.SchemaJson
import SQLean.QueryMaterialization.Checker
import SQLean.ExplainContract.Spec
import SQLean.ViewDefinitionContract.Json

/-! Destination checks that do not depend on physical allocation.
An occupied name short-circuits even the lookup of a prepared statement.
A direct SELECT, in contrast, has already undergone parse analysis. -/
namespace SQLean.DestinationLookup
open Advanced SelectContract DestinationPrerequisites
open Lean (Json)
open QueryMaterialization (Mode)

structure Context where
  ns : TableNamespace.State
  storage : Option DDLContract.TableStorage.State

def context? (source : String) : Option Context := do
  let doc ← (Json.parse source).toOption
  let fields ← doc.getObj?.toOption
  guard (fields.contains "tables" && fields.toList.all (fun (k,v) =>
    ["tables","tableNamespace","tableStorage"].contains k || (k == "rawModeVariables" && v == .arr #[])))
  let some ns ← (DDLContract.SchemaCreate.decode source).toOption | none
  let storage ← (DDLContract.TableStorage.decode source).toOption
  let tables ← (Advanced.decodeCatalogJson source).toOption
  guard (TableNamespace.wellFormed ns && ns.searchPath.contains "pg_catalog" &&
    TableNamespace.compatible ns tables && storage.all (fun st => st.coherent ns tables))
  return ⟨ns,storage⟩

def temporary? (ctx : Context) : Option Name := do
  let store ← ctx.storage
  let ns ← store.tempSchema
  guard (ns.startsWith "pg_temp_" && (ns.drop 8).toString.toNat?.isSome &&
    ctx.ns.namespaces.contains ns)
  return ns

/-- Reuse the SELECT INTO descriptor checker. Its default pg_temp is an
alias. It cannot witness absence from a physical namespace inventory. -/
def selectTemporary? (source : String) : Option ViewDefinitionContract.State := do
  let ctx ← context? source
  let ns ← temporary? ctx
  guard (ctx.storage.any (·.tempPrivilege) && ctx.ns.createSchemas.contains ns)
  return {temporarySchema := ns, canCreateTemporary := true}

inductive Source where
  | select (query : Advanced.Query)
  | execute (name : Name)

structure Header where
  dest : IntoDestination
  input : Source

def header? : Request → Option Header
  | .materialization (.create _ g ns n cols q _) =>
    some ⟨⟨⟨n,ns,none⟩,.permanent,g,cols,none,[],false,none,none⟩,.select q⟩
  | .query c => do
    guard (c.innerInto.isNone && (!c.materialized || c.destination.persistence == .permanent))
    return ⟨c.destination,.select c.query⟩
  | .execute c => some ⟨c.destination,.execute c.prepared⟩
  | .into t q => some ⟨t.destination,.select q⟩
  | _ => none

inductive Analyzed : Source → Prop where
  | prepared (ok : TableNamespace.idOK n = true) : Analyzed (.execute n)
  | standalone (shape : QueryMaterialization.standaloneSource q = true)
      (typed : SelectValid .basicV37 [] [] q out) : Analyzed (.select q)

private def analysis? (input : Source) : Option (PLift (Analyzed input)) := do
  match eqn : input with
  | .execute n =>
    if nm : TableNamespace.idOK n then return eqn ▸ ⟨.prepared nm⟩
    return ← none
  | .select q =>
    if shape : QueryMaterialization.standaloneSource q then
      let c ← (SelectContract.checkQuery .basicV37 [] [] q 1024).toOption
      return eqn ▸ ⟨.standalone shape c.valid⟩
    return ← none

def destination? (ctx : Context) (d : IntoDestination) : Option TableNamespace.ObjectName := do
  guard (d.target.database.isNone && TableNamespace.idOK d.target.name)
  let ns ← if d.target.schema == some "pg_temp" ||
      (d.target.schema.isNone && d.persistence == .temporary) then temporary? ctx
    else do
      let s := d.target.schema.getD ctx.ns.creationSchema
      guard (TableNamespace.idOK s && !s.startsWith "pg_" && s != "information_schema")
      pure s
  return (ns,d.target.name)

inductive Verdict where
  | skip | planned | collision | noCreate | absentSchema | absentRelation
  | sourceMissing | columnMissing | aliasCount | permanentCommit | missingSpace | withoutType
  deriving BEq, DecidableEq

def Verdict.error : Verdict → Option String
  | .skip | .planned => none
  | .collision => some "42P07"
  | .noCreate => some "42501"
  | .absentSchema => some "3F000"
  | .absentRelation => some "42P01"
  | .sourceMissing => some "42P01"
  | .columnMissing => some "42703"
  | .aliasCount => some "42601"
  | .permanentCommit => some "42P16"
  | .missingSpace => some "42704"
  | .withoutType => some "42809"

def Verdict.label : Verdict → String
  | .skip => "if-not-exists"
  | .planned => "plan-only"
  | .collision => "duplicate-target"
  | .noCreate => "schema-create"
  | .absentSchema => "missing-schema"
  | .absentRelation => "missing-relation"
  | .sourceMissing => "missing-source"
  | .columnMissing => "missing-column"
  | .aliasCount => "too-many-aliases"
  | .permanentCommit => "permanent-on-commit"
  | .missingSpace => "missing-tablespace"
  | .withoutType => "no-relation-type"

/-- A matching pg_class name is sufficient. Neither a table descriptor
nor a row-type name is needed to make this decision. -/
inductive Lookup (s : TableNamespace.State) (destId : TableNamespace.ObjectName) (guarded : Bool) :
    Verdict → Prop where
  | skip (hit : s.relations.contains destId = true) (guard : guarded = true) : Lookup s destId guarded .skip
  | collision (hit : s.relations.contains destId = true) (strict : guarded = false) : Lookup s destId guarded .collision

theorem Lookup.unique (x : Lookup s destId g i) (y : Lookup s destId g j) : i = j := by
  cases x <;> cases y <;> simp_all

/-- All larger physical catalogs agreeing on the queried name have the
same skip or duplicate outcome. In the prepared case the registry, plan
mode and storage defaults remain universally quantified. -/
def Agrees (s : TableNamespace.State) (destId : MaterializationContract.Id)
    (full : MaterializationContract.State) :=
  MaterializationContract.occupied full destId = s.relations.contains (destId.schema,destId.name)

theorem skip_prepared {c : ExecuteInto} (same : Agrees ns destId full)
    (h : Lookup ns (destId.schema,destId.name) c.guarded .skip) :
    Nonempty (PreparedMaterialization.Valid p full x reg c destId explained run
      (if run then some full else none) none) := by
  cases h with
  | skip hit g => exact ⟨.skipped (same.trans hit) g⟩

theorem duplicate_prepared {c : ExecuteInto} (same : Agrees ns destId full)
    (h : Lookup ns (destId.schema,destId.name) c.guarded .collision) :
    ¬ Nonempty (PreparedMaterialization.Valid p full x reg c destId explained run after placement) := by
  cases h with
  | collision hit g =>
    have occupied := same.trans hit
    rintro ⟨step⟩
    cases step <;> simp_all

theorem skip_query {c : QueryInto} (same : Agrees ns destId full)
    (h : Lookup ns (destId.schema,destId.name) c.destination.guarded .skip) :
    QueryMaterialization.Transition full x c destId bound cols src mode
      (if mode == .plan then none else some full) none := by
  cases h with
  | skip hit g => exact .skipped (same.trans hit) g

theorem duplicate_query {c : QueryInto} (same : Agrees ns destId full)
    (h : Lookup ns (destId.schema,destId.name) c.destination.guarded .collision) :
    ¬ QueryMaterialization.Transition full x c destId bound cols src mode after placement := by
  cases h with
  | collision hit g =>
    have occupied := same.trans hit
    intro step
    cases step <;> simp_all

theorem skip_ordinary (same : Agrees ns destId full)
    (h : Lookup ns (destId.schema,destId.name) g .skip)
    (addr : MaterializationContract.target full schema name = some destId)
    (typed : SelectValid p (MaterializationContract.catalog full) [] q out) :
    MaterializationContract.Valid p full (.create mv g schema name aliases q data) full := by
  cases h with
  | skip hit g => rw [g]; exact .present addr (same.trans hit) typed

theorem duplicate_ordinary (same : Agrees ns destId full)
    (h : Lookup ns (destId.schema,destId.name) g .collision)
    (addr : MaterializationContract.target full schema name = some destId) :
    ¬ MaterializationContract.Valid p full (.create mv g schema name aliases q data) after := by
  cases h with
  | collision hit strict =>
    rw [strict]
    intro step
    cases step with
    | create found available =>
      have eq := Option.some.inj (found.symm.trans addr)
      rw [eq] at available
      simp [MaterializationContract.newNameAllowed, same.trans hit] at available

def explainOptions : Advanced.Statement → List ExplainOption
  | .explainCommand opts _ => opts
  | _ => []

def clear (ctx : Context) (schema : Option Name) (name : Name) : Bool :=
  let path := (schema.map List.singleton).getD ctx.ns.searchPath
  schema != some "pg_temp" && TableNamespace.idOK name && path.all fun ns =>
    ctx.ns.searchPath.contains ns && !ctx.ns.relations.contains (ns,name)

/-- No complete catalog with this path and these relation names can
supply the existing store required by REFRESH. -/
theorem absent_refresh {ctx : Context} {full : MaterializationContract.State}
    (missing : clear ctx schema name = true)
    (path : full.searchPath = ctx.ns.searchPath)
    (same : ∀ ns ∈ ctx.ns.searchPath, Agrees ctx.ns ⟨ns,name⟩ full) :
    ¬ MaterializationContract.Valid p full (.refresh concurrent schema name data) after := by
  intro valid
  cases valid with
  | refresh _ found =>
    have absent := List.all_eq_true.mp (Bool.and_eq_true_iff.mp missing).2
    cases schema with
    | some ns =>
      have atName := Bool.and_eq_true_iff.mp (absent ns (by simp [List.singleton]))
      have eq := same ns (List.contains_iff_mem.mp atName.1)
      simp [MaterializationContract.existing] at found
      simp [Agrees, MaterializationContract.occupied, found] at eq
      simp [eq] at atName
    | none =>
      simp [MaterializationContract.existing] at found
      cases v : MaterializationContract.visible full name with
      | none => simp [v] at found
      | some ns =>
        have member : ns ∈ ctx.ns.searchPath := path ▸ (List.mem_of_find?_eq_some v)
        have hit := List.find?_some v
        have eq := same ns member
        have miss := (Bool.and_eq_true_iff.mp (absent ns member)).2
        have occupied : ctx.ns.relations.contains (ns,name) = true := eq.symm.trans hit
        rw [occupied] at miss
        contradiction

/-- A table or materialized view always has a row type in its own namespace.
An unrelated type with the same name would prevent this negative inference. -/
def refreshSchema (ctx : Context) (schema : Option Name) (n : Name) :=
  schema <|> ctx.ns.searchPath.find? (fun ns => ctx.ns.relations.contains (ns,n))

def withoutType (ctx : Context) (schema : Option Name) (n : Name) : Bool := Id.run do
  let some ns := refreshSchema ctx schema n | return false
  return schema != some "pg_temp" && TableNamespace.idOK n &&
    ctx.ns.searchPath.contains ns && ctx.ns.relations.contains (ns,n) && !ctx.ns.types.contains (ns,n)

private theorem sameId {a b : ViewContract.ViewName} (h : (a == b) = true) : a = b := by
  cases a
  cases b
  change (_ == _ && _ == _) = true at h
  simp_all

theorem withoutType_excludes {ctx : Context} {s : MaterializationContract.State}
    (bad : withoutType ctx schema n = true)
    (resolve : (schema <|> MaterializationContract.visible s n) = refreshSchema ctx schema n)
    (typed : ∀ r ∈ s.stores, ctx.ns.types.contains (r.id.schema,r.id.name) = true) :
    ¬ MaterializationContract.Valid p s (.refresh concurrent schema n data) after := by
  intro valid
  cases valid with
  | refresh _ found =>
    unfold MaterializationContract.existing at found
    rw [resolve] at found
    cases eq : refreshSchema ctx schema n with
    | none => simp [eq] at found
    | some ns =>
      simp [eq,MaterializationContract.lookup] at found
      have hit := List.find?_some found
      have ty := typed _ (List.mem_of_find?_eq_some found)
      rw [sameId hit] at ty
      simp [withoutType,eq] at bad
      exact bad.2 (List.contains_iff_mem.mp ty)

/-- Earlier failures that do not require the active tablespace. Even if
pg_am is closed, an implicit pg_global can fail before a missing method. -/
def placementFailure? (ctx : Context) (ns : Name) (d : IntoDestination)
    (width : Nat) : Option Verdict := do
  if d.aliases.length > width then return .aliasCount
  if d.persistence == .temporary || ns.startsWith "pg_" then return ← none
  if d.onCommit.isSome then return .permanentCommit
  if !ctx.ns.createSchemas.contains ns then return .noCreate
  let storage ← ctx.storage
  let ts ← d.tablespace
  guard (!storage.tablespaces.contains ts)
  return .missingSpace

def placementError? (ctx : Context) (ns : Name) (d : IntoDestination)
    (q : Advanced.Query) : Option Verdict := do
  let .select core := q.body | none
  placementFailure? ctx ns d core.items.length

theorem aliasCount_blocks {c : QueryInto} {cols : List OutputColumn} {id : MaterializationContract.Id} (bad : c.destination.aliases.length > cols.length) :
    QueryMaterialization.createStorage s site c id q cols = .error (.sql "42601") := by
  simp [QueryMaterialization.createStorage, Nat.not_le.mpr bad]
  <;> rfl

/-- Parse analysis precedes any guarded name check. With no CTE or outer
scope, both of these source errors are independent of target storage. -/
inductive InputError (ctx : Context) : Advanced.Query → Verdict → Prop where
  | absent (missing : clear ctx ns n = true) :
    InputError ctx {body := .select {source := some (.table n alias [] ns),items := items}} .sourceMissing
  | column (ok : TableNamespace.idOK name = true) :
    InputError ctx {body := .select {items := [.expression (.column none name none) alias]}} .columnMissing

def ClosedSource (ctx : Context) (cat : Catalog) := ∀ (table : CatalogTable) (ns : Option Name) (n : Name),
  table ∈ cat → table.matchesReference n ns = true → clear ctx ns n = false

theorem InputError.excludes (bad : InputError ctx q why) (closed : ClosedSource ctx cat) :
    ¬ SelectValid p cat args q out := by
  intro ok
  cases bad with
  | absent missing =>
    cases ok with
    | certified _ _ _ valid _ =>
      cases valid with
      | recursiveWith _ _ wrong => contradiction
      | basic _ defs src =>
        cases defs
        cases src with
        | table _ member resolved => exact Bool.noConfusion (missing.symm.trans (closed _ _ _ member resolved))
        | tableRenamed _ member resolved => exact Bool.noConfusion (missing.symm.trans (closed _ _ _ member resolved))
        | cte found => contradiction
  | column =>
    cases ok with
    | certified _ _ _ valid _ =>
      cases valid with
      | recursiveWith _ _ wrong => contradiction
      | basic _ _ src items =>
        cases src
        cases items with
        | expression typed =>
          cases typed with
          | column resolved => contradiction
          | foldedInteger wrong => contradiction
          | wholeRow wrong => contradiction

def inputError? (ctx : Context) (q : Advanced.Query) : Option {v // InputError ctx q v} := do
  match q with
  | ⟨.select core,[],false,[],none,none,[],false⟩ =>
    match core.source with
    | some (.table n alias [] ns) =>
      if miss : clear ctx ns n then
        if shape : q = {body := .select {source := some (.table n alias [] ns),items := core.items}} then
          return ⟨.sourceMissing,shape.symm ▸ .absent miss⟩
    | none =>
      if let [.expression (.column none n none) alias] := core.items then
        if ok : TableNamespace.idOK n then
          if shape : q = {body := .select {items := [.expression (.column none n none) alias]}} then
            return ⟨.columnMissing,shape.symm ▸ .column ok⟩
    | _ => none
  | _ => none
  none

inductive Decision (ctx : Context) (p : Plan) : Verdict → Prop where
  | input (header : header? p.request = some h) (select : h.input = .select q)
      (bad : InputError ctx q why) : Decision ctx p why
  | missing (refresh : p.request = .materialization (.refresh concurrent schema name data))
      (run : p.mode = .create) (absent : clear ctx schema name = true) : Decision ctx p .absentRelation
  | badKind (refresh : p.request = .materialization (.refresh concurrent schema name data))
      (run : p.mode = .create) (bad : withoutType ctx schema name = true) : Decision ctx p .withoutType
  | absent (header : header? p.request = some h) (source : Analyzed h.input)
      (target : destination? ctx h.dest = some destId)
      (absent : ctx.storage.any (fun st => !st.schemas.contains destId.1) = true) : Decision ctx p .absentSchema
  | present (header : header? p.request = some h) (source : Analyzed h.input)
      (target : destination? ctx h.dest = some destId)
      (seen : Lookup ctx.ns destId h.dest.guarded result) : Decision ctx p result
  | planOnly (header : header? p.request = some h) (source : Analyzed h.input)
      (select : h.input = .select query) (target : destination? ctx h.dest = some destId)
      (known : ctx.ns.namespaces.contains destId.1 = true) (free : ctx.ns.relations.contains destId = false)
      (plan : p.mode = .plan) : Decision ctx p .planned
  | placement (header : header? p.request = some h) (source : Analyzed h.input)
      (select : h.input = .select query) (target : destination? ctx h.dest = some destId)
      (known : ctx.ns.namespaces.contains destId.1 = true) (free : ctx.ns.relations.contains destId = false)
      (run : p.mode ≠ .plan)
      (blocked : placementError? ctx destId.1 h.dest query = some result) : Decision ctx p result

structure Checked (source : String) (stmt : Advanced.Statement) where
  ctx : Context
  inventory : context? source = some ctx
  plan : Plan
  identified : identify? stmt = some plan
  options : ExplainContract.OptionsValid (explainOptions stmt)
  verdict : Verdict
  proof : Decision ctx plan verdict

def inspect? (source : String) (stmt : Advanced.Statement) : Option (Checked source stmt) := do
  let ⟨ctx,inventory⟩ ← (context? source).attach
  let ⟨p,identified⟩ ← (identify? stmt).attach
  let .isTrue ok := (inferInstance : Decidable (ExplainContract.OptionsValid (explainOptions stmt))) | none
  let answer := fun v (proof : Decision ctx p v) => some (Checked.mk ctx inventory p identified ok v proof)
  match req : p.request with
  | .materialization (.refresh _ schema name _) =>
    if mode : p.mode = .create then
      if miss : clear ctx schema name then return ← answer _ (.missing req mode miss)
      if bad : withoutType ctx schema name then return ← answer _ (.badKind req mode bad)
    return ← none
  | _ => pure ()
  let ⟨h,header⟩ ← (header? p.request).attach
  if h.input matches .select _ then
    match eq : h.input with
    | .select q =>
      if let some ⟨why,bad⟩ := inputError? ctx q then
        return ← answer why (.input header eq bad)
    | _ => none
  let ⟨typed⟩ ← analysis? h.input
  let ⟨destId,target⟩ ← (destination? ctx h.dest).attach
  if absent : ctx.storage.any (fun st => !st.schemas.contains destId.1) then
    return ← answer _ (.absent header typed target absent)
  if known : ctx.ns.namespaces.contains destId.1 then
    if hit : ctx.ns.relations.contains destId then
      if g : h.dest.guarded then return ← answer _ (.present header typed target (.skip hit g))
      else return ← answer _ (.present header typed target (.collision hit (by simpa using g)))
    else
      have free : ctx.ns.relations.contains destId = false := by simpa using hit
      match sq : h.input with
      | .select query =>
        if plan : p.mode = .plan then
          return ← answer _ (.planOnly header typed sq target known free plan)
        else if let some ⟨verdict,blocked⟩ := (placementError? ctx destId.1 h.dest query).attach then
          return ← answer verdict (.placement header typed sq target known free plan blocked)
      | _ => none
  none

def conditions := [
  "Registered namespaces give complete relation and type names, effective CREATE rights, creation schema and search path. A supplied tableStorage closes schema names and identifies the current session's temporary schema.",
  "PostgreSQL 16.15 stock types and operators, no concurrent DDL, extension membership checks, event triggers or security hooks. A skipped destination allocates no storage."]

end SQLean.DestinationLookup
