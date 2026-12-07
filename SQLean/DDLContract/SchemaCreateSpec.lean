import SQLean.DDLContract.Spec
import SQLean.TableNamespace

namespace SQLean.DDLContract.SchemaCreate
open Advanced SelectContract TableNamespace

def profileName := "sqlean-pg16-schema-table-create-v0.1"

inductive Error where
  | lookup | privilege | duplicate | typeConflict | key | overlap | shape | typeClass | indexName | namespace
  deriving BEq, DecidableEq

def declaredKeys (c : CreateTable) : Except Error (List Name × List (List Name)) := do
  let primary := c.columns.filterMap (fun x => if x.primaryKey then some [x.name] else none) ++
    c.constraints.filterMap (fun | .primaryKey xs => some xs | _ => none)
  if primary.length > 1 then throw .key
  let pk := primary.headD []
  let unique := c.columns.filterMap (fun x => if x.unique then some [x.name] else none) ++
    c.constraints.filterMap (fun | .unique xs => some xs | _ => none)
  let keys := primary ++ unique
  let names := c.columns.map Column.name
  unless keys.all (fun xs => !xs.isEmpty && xs.length ≤ 32 && xs.Nodup && xs.all names.contains) do throw .key
  unless keys.Nodup do throw .overlap
  for x in c.columns do
    if keys.any (·.contains x.name) then
      unless (concreteType x.type).any (·.orderable) do throw .typeClass
  return (pk,unique)

private def indexName (occupied : List ObjectName) (ns stem label : Name) : Except Error Name := do
  let candidates := (List.range (occupied.length+1)).map fun i => stem ++ "_" ++ label ++ if i == 0 then "" else toString i
  let some n := candidates.find? (fun key => !occupied.contains (ns,key)) | throw .indexName
  unless exactName n do throw .indexName
  return n

/-- The raw index key sequence includes INCLUDE columns when forming PostgreSQL's
default UNIQUE name. Repeated attribute names receive numeric suffixes. -/
private def indexColumnLabels (cols : List Name) : List Name := Id.run do
  let mut labels := []
  for col in cols do
    let candidates := col :: (List.range labels.length).map (fun i => col ++ toString (i+1))
    labels := labels ++ [(candidates.find? (!labels.contains ·)).getD col]
  return labels

structure KeyNaming where
  columns : List Name
  label : Option Name
  includes : List Name

private def constraintName (relations : List ObjectName) (ns table : Name) (cols : List Name)
    (primary : Bool) (names : List KeyNaming) : Except Error Name := do
  let entry := names.find? (·.columns == cols)
  if let some name := entry.bind (·.label) then
    unless exactName name do throw .indexName
    if relations.contains (ns,name) then throw .duplicate
    return name
  let labels := indexColumnLabels (cols ++ (entry.map (·.includes)).getD [])
  if primary then indexName relations ns table "pkey"
  else indexName relations ns (String.intercalate "_" (table :: labels)) "key"

def applyCreate (tables : Catalog) (s : TableNamespace.State) (c : CreateTable) (temporarySchema : Option Name := none)
    (keyNames : List KeyNaming := []) :
    Except Error (Catalog × TableNamespace.State) := do
  let some c := c.compactDefinition? | throw .shape
  let ns := c.schema.getD s.creationSchema
  unless s.namespaces.contains ns do throw .lookup
  if (ns.startsWith "pg_" && temporarySchema != some ns) || !exactName c.name then throw .namespace
  unless s.createSchemas.contains ns do throw .privilege
  if s.relations.contains (ns,c.name) then
    if c.ifNotExists then return (tables,s) else throw .duplicate
  let array := "_" ++ c.name
  unless exactName array && !s.types.contains (ns,c.name) && !s.types.contains (ns,array) do throw .typeConflict
  unless c.columns.length ≤ 1600 && (c.columns.map Column.name).Nodup &&
    c.columns.all (fun x => userColumn x.name && x.defaultValue.isNone) do throw .shape
  let (pk,unique) ← declaredKeys c
  let mut relations := s.relations ++ [(ns,c.name)]
  let mut keys := []
  unless pk.isEmpty do
    let n ← constraintName relations ns c.name pk true keyNames
    relations := relations ++ [(ns,n)]
    keys := [(n,pk)]
  for cols in unique do
    let n ← constraintName relations ns c.name cols false keyNames
    relations := relations ++ [(ns,n)]
    keys := keys ++ [(n,cols)]
  let next := {s with relations := relations, types := s.types ++ [(ns,c.name),(ns,array)]}
  let table : CatalogTable := {
    schema := some ns
    name := c.name
    primaryKey := pk
    uniqueKeys := unique
    namedKeys := keys
    columns := c.columns.map fun col =>
      {col with primaryKey := false, unique := false, nullable := some (!pk.contains col.name && col.nullable != some false)} }
  return ((tables ++ [table]).map (withVisibility next), next)

structure Certificate (p : Profile) (tables : Catalog) (params : SelectContract.ParameterEnv)
    (s : TableNamespace.State) (c : CreateTable) where
  outputTables : Catalog
  after : TableNamespace.State
  noParameters : params = []
  input : TableNamespace.wellFormed s = true ∧ compatible s tables = true
  environment : WellFormedEnvironment tables params ∧ CollationEnvironment p tables
  step : applyCreate tables s c = .ok (outputTables,after)
  output : TableNamespace.wellFormed after = true ∧ compatible after outputTables = true
  afterEnvironment : WellFormedEnvironment outputTables params ∧ CollationEnvironment p outputTables
  columnTypes : c.columns.all (fun col => (concreteType col.type).isSome) = true

end SQLean.DDLContract.SchemaCreate
