import SQLean.SelectContract.Spec
import SQLean.ConstraintActions

/-! Catalog transitions in a closed snapshot of standalone, independently
droppable base tables. Privileges, concurrent DDL, inheritance, external
dependencies, and unregistered namespace objects are outside this profile. -/
namespace SQLean.DDLContract
open Advanced SelectContract

def profileName := "sqlean-pg16-table-ddl-v0.1"

/-- gram.y parsePartitionStrategy compares identifier bytes case-insensitively. -/
def badPartitionStrategy (c : CreateTable) : Bool :=
  c.options.partitionBy.any (fun (name,_) => !(name.toList.all (·.toNat < 128) && ["hash","list","range"].contains name.toLower))

def actionError : Advanced.Statement → Option String
  | .createTable c => ConstraintActions.table c <|> if badPartitionStrategy c then some "22023" else none
  | _ => none

def exactName (name : Name) : Bool :=
  !name.isEmpty && !name.toList.contains '\u0000' && name.utf8ByteSize ≤ 63

def userColumn (name : Name) : Bool :=
  exactName name && !["ctid", "tableoid", "xmin", "xmax", "cmin", "cmax"].contains name

def literalDefault : Option Advanced.Expr → Bool
  | none | some (.literal _) | some .null => true
  | _ => false

/-- Embedded defaults cannot name other relations or acquire references on a
rename. Existing physical names are retained exactly by PostgreSQL's name type. -/
def isolatedTables (catalog : Catalog) : Bool := catalog.all fun table =>
  exactName table.name && table.schema.all exactName &&
    table.columns.all (fun column => userColumn column.name && literalDefault column.defaultValue)

def exposed (catalog : Catalog) (name : Name) : List CatalogTable :=
  catalog.filter fun table => table.matchesReference name

def eraseTable (catalog : Catalog) (table : CatalogTable) : Catalog :=
  catalog.filter fun other => other.identity != table.identity

def replaceTable (catalog : Catalog) (old changed : CatalogTable) : Catalog :=
  catalog.map fun other => if other.identity == old.identity then changed else other

def renameColumns (table : CatalogTable) (old fresh : Name) : CatalogTable :=
  let rename := fun name => if name == old then fresh else name
  { table with
    columns := table.columns.map fun col => {col with name := rename col.name}
    primaryKey := table.primaryKey.map rename
    uniqueKeys := table.uniqueKeys.map (List.map rename)
    namedKeys := table.namedKeys.map fun (key, cols) => (key, cols.map rename)
    columnCollations := table.columnCollations.map fun (col, id) => (rename col, id) }

/-- Removing the visible name could reveal a previously shadowed table. The
snapshot has resolved visibility bits and cannot recompute a search path. -/
def unshadowed (catalog : Catalog) (table : CatalogTable) : Bool :=
  (catalog.filter (fun other => other.name == table.name)).length == 1

/-- The snapshot records names of key-backed indexes in namedKeys. Require
all keys to be named before certifying a newly allocated relation name. -/
def indexesKnown (table : CatalogTable) : Bool :=
  let registered := table.namedKeys.map Prod.snd
  (table.primaryKey.isEmpty || registered.contains table.primaryKey) &&
    table.uniqueKeys.all registered.contains &&
    table.columns.all (fun col => !(col.primaryKey || col.unique) || registered.contains [col.name])

def indexNameFree (catalog : Catalog) (name : Name) : Bool :=
  catalog.all (fun table => indexesKnown table && !(table.namedKeys.map Prod.fst).contains name)

def namespaceAvailable (catalog : Catalog) (name : Name) : Bool :=
  !catalog.any (fun table => table.name == name) && indexNameFree catalog name

/-- Removing a constraint index could expose a table with that same name.
An incomplete index inventory suffices only when every table is visible. -/
def removedIndexesStable (catalog : Catalog) (table : CatalogTable) (names : List Name) : Bool :=
  catalog.all (fun other => other.exposeUnqualified ||
    (indexesKnown table && !names.contains other.name))

/-- Adding a column to populated tables is data-independent for nullable
columns with no default, or for these representable constant defaults. -/
def addableColumn (column : Column) : Bool :=
  userColumn column.name && !column.primaryKey && !column.unique &&
    match column.defaultValue with
    | none | some .null => column.nullable != some false
    | some (.literal (.bool _)) => column.type.name == .bool
    | some (.literal (.text value)) => column.type.name == .text && !value.toList.contains '\u0000'
    | some (.literal (.int value)) => match column.type.name with
      | .smallInt => value ≤ 32767
      | .int => value ≤ 2147483647
      | .bigInt => value ≤ 9223372036854775807
      | _ => false
    | _ => false

def droppingColumn (table : CatalogTable) (name : Name) : CatalogTable :=
  {table with
    columns := (table.columns.filter (·.name != name)).map fun column =>
      if table.primaryKey.contains name && table.primaryKey.contains column.name then
        {column with nullable := some false} else column
    primaryKey := if table.primaryKey.contains name then [] else table.primaryKey
    uniqueKeys := table.uniqueKeys.filter (fun key => !key.contains name)
    namedKeys := table.namedKeys.filter (fun key => !key.2.contains name)
    columnCollations := table.columnCollations.filter (fun pair => pair.1 != name)}

def plainDefinition (query : CreateTable) : Bool :=
  query.options == {} && query.schema.isNone && exactName query.name && query.columns.length ≤ 1600 &&
    query.constraints.isEmpty && query.columns.all (fun col =>
      userColumn col.name && col.defaultValue.isNone && !col.primaryKey && !col.unique)

def createdTable (query : CreateTable) : CatalogTable :=
  {name := query.name, columns := query.columns}

/-- Rules describe the exact entire successor list, preserving the order and
all metadata of unrelated tables. New tables use the legacy single namespace. -/
inductive Transition (catalog : Catalog) : Advanced.Statement → Catalog → Prop where
  | drop (resolved : exposed catalog name = [table]) (stable : unshadowed catalog table = true)
      (indexes : removedIndexesStable catalog table (table.namedKeys.map Prod.fst) = true) :
      Transition catalog (.dropTable name ifExists false) (eraseTable catalog table)
  | dropMissing (nameValid : exactName name = true) (missing : exposed catalog name = [])
      (noIndex : indexNameFree catalog name = true) :
      Transition catalog (.dropTable name true false) catalog
  | renameTable (resolved : exposed catalog name = [table]) (stable : unshadowed catalog table = true)
      (newName : exactName fresh = true) (free : namespaceAvailable catalog fresh = true) :
      Transition catalog (.alterTable name [.renameTable fresh])
        (replaceTable catalog table {table with name := fresh})
  | renameColumn (resolved : exposed catalog name = [table])
      (present : old ∈ table.columns.map Column.name) (newName : userColumn fresh = true)
      (free : fresh ∉ table.columns.map Column.name) :
      Transition catalog (.alterTable name [.renameColumn old fresh])
        (replaceTable catalog table (renameColumns table old fresh))
  | addColumn (resolved : exposed catalog name = [table]) (plain : addableColumn column = true)
      (free : column.name ∉ table.columns.map Column.name) (room : table.columns.length < 1600) :
      Transition catalog (.alterTable name [.addColumn column ifNotExists order])
        (replaceTable catalog table {table with columns := table.columns ++ [column]})
  | addExisting (resolved : exposed catalog name = [table]) (plain : addableColumn column = true)
      (present : column.name ∈ table.columns.map Column.name) :
      Transition catalog (.alterTable name [.addColumn column true order]) catalog
  | dropColumn (resolved : exposed catalog name = [table]) (present : column ∈ table.columns.map Column.name)
      (nonempty : (droppingColumn table column).columns ≠ [])
      (indexes : removedIndexesStable catalog table
        ((table.namedKeys.filter (fun key => key.2.contains column)).map Prod.fst) = true) :
      Transition catalog (.alterTable name [.dropColumn column ifExists false])
        (replaceTable catalog table (droppingColumn table column))
  | dropColumnMissing (resolved : exposed catalog name = [table]) (user : userColumn column = true)
      (missing : column ∉ table.columns.map Column.name) :
      Transition catalog (.alterTable name [.dropColumn column true false]) catalog
  | create (singleNamespace : catalog.all (fun table => table.schema.isNone && table.exposeUnqualified) = true)
      (plain : plainDefinition query = true) (free : namespaceAvailable catalog query.name = true)
      (shape : TableWellFormed (createdTable query)) :
      Transition catalog (.createTable query) (catalog ++ [createdTable query])
  | createExisting (singleNamespace : catalog.all (fun table => table.schema.isNone && table.exposeUnqualified) = true)
      (plain : plainDefinition query = true) (conditional : query.ifNotExists = true)
      (resolved : exposed catalog query.name = [table]) :
      Transition catalog (.createTable query) catalog

structure Certificate (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (statement : Advanced.Statement) where
  parserRules : actionError statement = none
  outputCatalog : Catalog
  beforeWellFormed : WellFormedEnvironment catalog params
  beforeCollations : CollationEnvironment profile catalog
  beforeSupported : SupportedEnvironment catalog params
  isolated : isolatedTables catalog = true
  transition : Transition catalog statement outputCatalog
  afterWellFormed : WellFormedEnvironment outputCatalog params
  afterCollations : CollationEnvironment profile outputCatalog
  afterSupported : SupportedEnvironment outputCatalog params

theorem not_certified_of_badPartitionStrategy (h : badPartitionStrategy c = true) :
    ¬ Nonempty (Certificate p tables ps (.createTable c)) := by
  rintro ⟨cert⟩
  have := cert.parserRules
  cases e : ConstraintActions.table c <;> simp [actionError,e,h] at this

end SQLean.DDLContract
