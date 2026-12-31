import SQLean.SuppliedCreationCatalog
import SQLean.DDLContract.IsolatedCreate

/-! A fresh private namespace can shadow an ordinary public table.
The pre-creation path resolves LIKE. The post-creation path determines
which relation an unqualified name denotes. Both catalogs are retained. -/
namespace SQLean.SuppliedTempTable
open Advanced DDLContract SelectContract SuppliedCreationCatalog
open Lean (Json toJson)

def profileName := "sqlean-pg16-supplied-temp-table-v0.1"
def conditions := [
  "The supplied ordinary public tables, named indexes, row types and automatic arrays are complete. The current session has an empty temporary namespace, denoted by pg_temp, followed by stock PostgreSQL 16.15 pg_catalog and public.",
  "The role has TEMP, schema and type usage, and owns the ordinary LIKE source. Its live columns have the supplied order, default collations and nullability, without defaults, dropped slots, generation, inheritance or partitioning.",
  "Default heap and tablespace settings apply. The registration precedes ON COMMIT actions. Physical namespace numbers, OIDs, ACLs, hooks and intervening DDL are external."]

def names (s : Snapshot) : TableNamespace.State :=
  let ns := s.names
  let path := ["pg_temp","pg_catalog","public"]
  { ns with
    namespaces := path, searchPath := path, createSchemas := ["pg_temp"]
    relations := ns.relations ++ InitialCatalog.relationNames.map ("pg_catalog",·)
    types := ns.types ++ InitialCatalog.catalogNames.map ("pg_catalog",·) }

def storage (source : Option CatalogTable) : TableStorage.State :=
  { schemas := ["pg_temp","pg_catalog","public"], tempSchema := some "pg_temp", tempPrivilege := true
    builtinNamespace := true, accessMethods := ["heap"], tablespaces := ["pg_default","pg_global"]
    simpleParents := source.toList.map fun t => ("public",t.name)
    partitionTrees := [], compositeTypes := [], stored := [] }

private def plain (col : Column) : Bool :=
  userColumn col.name && col.defaultValue.isNone && !col.primaryKey && !col.unique &&
  col.type.modifiers.isEmpty && (IsolatedCreate.plainType col.type ||
    [TypeName.name,.json,.jsonb].contains col.type.name)

def eligible (c : CreateTable) : Bool :=
  !c.ifNotExists && c.schema.all (· == "pg_temp") && c.constraints.isEmpty &&
    c.options == {persistence := .temporary, likeTable := c.options.likeTable, onCommit := c.options.onCommit} &&
    [c.name,"_" ++ c.name].all (fun n => exactName n && !InitialCatalog.catalogNames.contains n &&
      !InitialCatalog.relationNames.contains n) &&
    match c.options.likeTable with
    | none => !c.columns.isEmpty && c.columns.length ≤ 1600 && c.columns.all plain
    | some (r,flags) => c.columns.isEmpty && flags.isEmpty && r.schema.all (· == "public")

/-- The LIKE reference must be the public relation found before allocating
the target. An absent table entry cannot rule out a view or composite. -/
def source? (s : Snapshot) (c : CreateTable) : Option (Option CatalogTable) := do
  let some (r,_) := c.options.likeTable | return none
  let ns := names s
  guard (TableStorage.refId ns.relations ns.searchPath r == some ("public",r.name))
  let [t] := s.catalog.filter (fun t => t.schema == some "public" && t.name == r.name) | none
  guard (t.columnCollations.isEmpty && t.columns.all (·.defaultValue.isNone))
  return some t

structure Input (schema : String) (c : CreateTable) where
  snap : Snapshot
  decoded : snapshot? schema = some snap
  simple : eligible c = true
  source : Option CatalogTable
  lookedUp : source? snap c = some source
  before : EnvironmentEvidence .basicV37 snap.catalog []
  coherent : (storage source).coherent (names snap) snap.catalog = true
  inventory : TableNamespace.wellFormed (names snap) = true
  compatible : TableNamespace.compatible (names snap) snap.catalog = true

/-- Independently compute the ordered column expectation. Bare LIKE copies
NOT NULL but does not make the target inherit primary or unique keys. -/
def fields? (i : Input schema c) : Option (List IsolatedCreate.Field) :=
  match i.source with
  | some t => some (t.columns.map fun col =>
      ⟨col.name,col.type,some (columnNullable t col),false,false⟩)
  | none => c.columns.mapM fun col => do
      let resolved ← TableStorage.resolveColumn (names i.snap) col
      return ⟨col.name,resolved.type,some (col.nullable.getD true),false,false⟩

def retained (c : CreateTable) (t : CatalogTable) : CatalogTable :=
  {t with exposeUnqualified := t.name != c.name}

def describe (t : CatalogTable) := (t.schema,IsolatedCreate.descriptor t)

def placement (c : CreateTable) : IsolatedCreate.Placement :=
  ⟨("pg_temp",c.name),"t",(IsolatedCreate.heap c).onCommit,none,[]⟩

structure Created (i : Input schema c) where
  step : TableStorage.Certificate .basicV37 i.snap.catalog [] (names i.snap) (storage i.source) c
  added : CatalogTable
  allocated : step.result.tables.drop i.snap.catalog.length = [added]
  destination : added.schema = some "pg_temp" ∧ added.name = c.name ∧ added.exposeUnqualified = true
  preserved : (step.result.tables.take i.snap.catalog.length).map describe =
    (i.snap.catalog.map (retained c)).map describe
  physical : step.result.storage.stored.map IsolatedCreate.attributes = [placement c]
  registered : ("pg_temp",c.name) ∈ step.result.namespaceState.relations ∧
    ("pg_temp",c.name) ∈ step.result.namespaceState.types ∧
    ("pg_temp","_" ++ c.name) ∈ step.result.namespaceState.types
  columns : fields? i = some (IsolatedCreate.descriptor added).columns

theorem Created.successor {i : Input schema c} (ok : Created i) :
    ok.step.result.tables.map describe =
      (i.snap.catalog.map (retained c)).map describe ++ [describe ok.added] := by
  rw [← ok.preserved]
  conv => lhs; rw [← List.take_append_drop i.snap.catalog.length ok.step.result.tables,
    List.map_append,ok.allocated]
  rfl

/-- A conflict is decided only for fully resolved, plain declarations
at a fresh, authorized destination. There is no LIKE expansion here. -/
structure Duplicate (i : Input schema c) : Prop where
  direct : c.options.likeTable = none
  opened : TableStorage.opening i.snap.catalog (names i.snap) c
    ((storage i.source).site (names i.snap) c) = .ok (some "pg_temp")
  resolved : (fields? i).isSome = true
  repeated : ¬ (c.columns.map Column.name).Nodup
  failed : (TableStorage.apply i.snap.catalog (names i.snap) (storage i.source) c
    Profile.basicV37.collations).toOption = none

theorem Duplicate.excludes {i : Input schema c} (dup : Duplicate i) :
    ¬ Nonempty (TableStorage.Certificate .basicV37 i.snap.catalog [] (names i.snap) (storage i.source) c) := by
  rintro ⟨step⟩
  have failed := dup.failed
  rw [step.transition] at failed
  contradiction

inductive Decision (i : Input schema c) where
  | created (ok : Created i)
  | duplicate (conflict : Duplicate i)

private def decide? (i : Input schema c) : Option (Decision i) := do
  if unique : (c.columns.map Column.name).Nodup then
    let .ok (.certified step) := TableStorage.analyze .basicV37 i.snap.catalog []
      (names i.snap) (storage i.source) c false | none
    match allocated : step.result.tables.drop i.snap.catalog.length with
    | [added] =>
      if h : added.schema = some "pg_temp" ∧ added.name = c.name ∧ added.exposeUnqualified = true ∧
          (step.result.tables.take i.snap.catalog.length).map describe =
            (i.snap.catalog.map (retained c)).map describe ∧
          step.result.storage.stored.map IsolatedCreate.attributes = [placement c] ∧
          ("pg_temp",c.name) ∈ step.result.namespaceState.relations ∧
          ("pg_temp",c.name) ∈ step.result.namespaceState.types ∧
          ("pg_temp","_" ++ c.name) ∈ step.result.namespaceState.types ∧
          fields? i = some (IsolatedCreate.descriptor added).columns then
        return .created (by
          obtain ⟨ns,n,exposed,preserved,heap,rel,row,arr,cols⟩ := h
          exact ⟨step,added,allocated,⟨ns,n,exposed⟩,preserved,heap,⟨rel,row,arr⟩,cols⟩)
      none
    | _ => none
  else
    if h : c.options.likeTable = none ∧ (fields? i).isSome = true then
      match opened : TableStorage.opening i.snap.catalog (names i.snap) c
          ((storage i.source).site (names i.snap) c) with
      | .ok (some "pg_temp") =>
        match failed : (TableStorage.apply i.snap.catalog (names i.snap) (storage i.source) c
            Profile.basicV37.collations).toOption with
        | none => return .duplicate ⟨h.1,opened,h.2,unique,failed⟩
        | some _ => none
      | _ => none
    none

def check? (schema : String) (c : CreateTable) :
    Option ((i : Input schema c) × Decision i) := do
  if simple : eligible c = true then
    let ⟨s,decoded⟩ ← (snapshot? schema).attach
    let ⟨src,found⟩ ← (source? s c).attach
    let env ← (checkEnvironment .basicV37 s.catalog []).toOption
    if h : (storage src).coherent (names s) s.catalog = true ∧
        TableNamespace.wellFormed (names s) = true ∧ TableNamespace.compatible (names s) s.catalog = true then
      let i : Input schema c := ⟨s,decoded,simple,src,found,env.down,h.1,h.2.1,h.2.2⟩
      return ⟨i,← decide? i⟩
  none

def Created.report {i : Input schema c} (ok : Created i) (table : CatalogTable → Json) : Json :=
  let hidden := i.snap.catalog.find? (·.name == c.name)
  let src := i.source.map fun t => Json.mkObj [("schema","public"),("name",toJson t.name)]
  Json.mkObj [("relation",table ok.added),("arrayName",toJson ("_" ++ c.name)),
    ("shadowed",toJson (hidden.map fun t => table (retained c t))),("likeSource",toJson src),
    ("persistence","t"),("onCommit",toJson ((placement c).onCommit.getD "preserve"))]

structure Checked (schema source : String) where
  grammar : PostgresGrammar.Parsed source
  actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none
  command : CreateTable
  parsed : Advanced.parse source = .ok (.createTable command)
  input : Input schema command
  decision : Decision input

def parsePostgreSQL? (schema source : String) : Option (Checked schema source) := do
  let grammar ← (PostgresGrammar.parse source 1000000).toOption
  if actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none then
    match parsed : Advanced.parse source with
    | .ok (.createTable cmd) =>
      let some ⟨i,proof⟩ := check? schema cmd | none
      return ⟨grammar,actions,cmd,parsed,i,proof⟩
    | _ => none
  else none

end SQLean.SuppliedTempTable
