import SQLean.DDLContract.TableStorageSpec

/-! PostgreSQL 16.15 CREATE TABLE in a single externally resolved namespace.
The compact snapshot contains standalone tables and all their named key
indexes. The namespace labels below are bound names in the storage model.
They do not identify an actual schema of the caller. -/
namespace SQLean.DDLContract.IsolatedCreate
open Advanced SelectContract

def profileName := "sqlean-pg16-isolated-table-create-v0.1"

def target (c : CreateTable) : Name :=
  if c.options.persistence == .temporary then "pg_temp_1" else "public"

def aliases : List Name := ["int2","int4","int8","bool","float4","float8"]

/-- The temporary schema can precede pg_catalog in type lookup. A row
type in it must not mask an assumed stock type. -/
def stockNames := aliases ++ ["text","varchar","bpchar","date","numeric","uuid","bytea"]

def plainType (t : DataType) : Bool :=
  match t.name with
  | .named ns n => t.modifiers.isEmpty && ns.all (· == "pg_catalog") && aliases.contains n
  | .char | .varchar => t.modifiers.isEmpty || (t.modifiers.length == 1 &&
      t.modifiers.all (fun n => n > 0 && n ≤ 10485760))
  | .numeric => t.modifiers.isEmpty
  | .int | .smallInt | .bigInt | .text | .bool | .date | .real | .doublePrecision
  | .uuid | .bytea => t.modifiers.isEmpty
  | _ => false

/-- Only the compact key notation is admitted. The column flags and table
keys preserve the order of each key. Named or deferred rules, serial
columns, defaults, inheritance and partitioning require richer metadata. -/
def eligible (tables : Catalog) (c : CreateTable) : Bool :=
  let o := c.options
  !c.ifNotExists && c.schema.isNone && exactName c.name &&
    o == {persistence := o.persistence, onCommit := o.onCommit} &&
    (o.onCommit.isNone || o.persistence == .temporary) &&
    (o.persistence != .permanent || !c.constraints.isEmpty ||
      c.columns.any (fun col => col.primaryKey || col.unique)) &&
    c.columns.all (fun col => plainType col.type && col.defaultValue.isNone &&
      col.nullable != some true) &&
    isolatedTables tables && namespaceAvailable tables c.name &&
    tables.all (fun t => t.schema.isNone && t.exposeUnqualified && t.columnCollations.isEmpty &&
      !stockNames.contains t.name)

def qualified (tables : Catalog) (c : CreateTable) : Catalog :=
  tables.map fun t => {t with schema := some (target c)}

def inventory (tables : Catalog) (c : CreateTable) : TableNamespace.State :=
  let ns := target c
  let path := if c.options.persistence == .temporary then [ns,"pg_catalog"] else ["pg_catalog",ns]
  { creationSchema := ns, namespaces := path, searchPath := path, createSchemas := [ns],
    relations := tables.flatMap fun t => (t.name :: t.namedKeys.map Prod.fst).map (ns,·)
    types := aliases.map ("pg_catalog",·) ++ tables.flatMap fun t => [(ns,t.name),(ns,"_" ++ t.name)] }

def storage (c : CreateTable) : TableStorage.State :=
  { schemas := (inventory [] c).namespaces
    tempSchema := if c.options.persistence == .temporary then some (target c) else none
    tempPrivilege := c.options.persistence == .temporary
    builtinNamespace := true, accessMethods := ["heap"], tablespaces := ["pg_default","pg_global"]
    simpleParents := [], partitionTrees := [], compositeTypes := [], stored := [] }

def heap (c : CreateTable) : TableStorage.Stored :=
  { id := (target c,c.name)
    persistence := match c.options.persistence with
      | .temporary => "t" | .permanent => "p" | .unlogged => "u"
    onCommit := match c.options.onCommit with
      | some .deleteRows => some "delete" | some .drop => some "drop" | _ => none
    ofType := none, parents := [] }

/-- Erase only the model's namespace label on the new visible relation.
Existing compact entries are retained verbatim. -/
def project (t : CatalogTable) : CatalogTable := {t with schema := none}

structure Placement where
  id : TableNamespace.ObjectName
  persistence : Name
  onCommit : Option Name
  ofType : Option TableNamespace.ObjectName
  parents : List TableNamespace.ObjectName
  deriving DecidableEq

def attributes (row : TableStorage.Stored) : Placement :=
  ⟨row.id,row.persistence,row.onCommit,row.ofType,row.parents⟩

structure Field where
  name : Name
  type : DataType
  nullable : Option Bool
  primary : Bool
  unique : Bool
  deriving DecidableEq

/-- Ordered columns, visibility, nullability and key names do not depend
on the representative schema label. -/
structure Descriptor where
  name : Name
  exposed : Bool
  columns : List Field
  primaryKey : List Name
  uniqueKeys : List (List Name)
  namedKeys : List (Name × List Name)
  deriving DecidableEq

def descriptor (t : CatalogTable) : Descriptor :=
  ⟨t.name,t.exposeUnqualified,t.columns.map (fun col =>
    ⟨col.name,col.type,col.nullable,col.primaryKey,col.unique⟩),
    t.primaryKey,t.uniqueKeys,t.namedKeys⟩

structure Certificate (tables : Catalog) (c : CreateTable) where
  admitted : eligible tables c = true
  step : TableStorage.Certificate .basicV37 (qualified tables c) [] (inventory tables c) (storage c) c
  added : CatalogTable
  allocation : step.result.tables.drop tables.length = [added]
  destination : added.schema = some (target c) ∧ added.name = c.name ∧ added.exposeUnqualified = true
  indexes : indexesKnown added = true
  inherited : (step.result.tables.take tables.length).map descriptor = tables.map descriptor
  physical : step.result.storage.stored.map attributes = [attributes (heap c)]
  before : WellFormedEnvironment tables [] ∧ CollationEnvironment .basicV37 tables ∧ SupportedEnvironment tables []
  after : WellFormedEnvironment (tables ++ [project added]) [] ∧
    CollationEnvironment .basicV37 (tables ++ [project added]) ∧ SupportedEnvironment (tables ++ [project added]) []

def Certificate.output (cert : Certificate tables c) := tables ++ [project cert.added]

theorem Certificate.projected (cert : Certificate tables c) :
    cert.output.map descriptor = cert.step.result.tables.map descriptor := by
  calc
    _ = (cert.step.result.tables.take tables.length).map descriptor ++ [descriptor cert.added] := by
      rw [cert.inherited,output,List.map_append]
      rfl
    _ = _ := by
      change _ ++ [cert.added].map descriptor = _
      rw [← cert.allocation]
      rw [← List.map_append,List.take_append_drop]

theorem Certificate.unique (a b : Certificate tables c) : a.output = b.output := by
  have eq := a.step.transition.symm.trans b.step.transition
  have same := Except.ok.inj eq
  have fields := a.allocation
  rw [same,b.allocation] at fields
  simp only [List.cons.injEq, and_true] at fields
  exact congrArg (fun t => tables ++ [project t]) fields.symm

theorem Certificate.preserves (cert : Certificate tables c) :
    cert.output.take tables.length = tables ∧
    ∃ row ∈ cert.output, row.schema = none ∧ row.name = c.name ∧
      row.exposeUnqualified = true ∧ indexesKnown row = true := by
  refine ⟨by simp [output],project cert.added,?_,rfl,cert.destination.2.1,cert.destination.2.2,cert.indexes⟩
  simp [output]

end SQLean.DDLContract.IsolatedCreate
