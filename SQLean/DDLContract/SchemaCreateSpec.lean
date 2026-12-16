import SQLean.DDLContract.Spec
import SQLean.TableNamespace

namespace SQLean.DDLContract.SchemaCreate
open Advanced SelectContract TableNamespace

def profileName := "sqlean-pg16-schema-table-create-v0.1"

inductive Error where
  | missingParent | missingType | tableRowType | permanentCommit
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
      -- Stock btree inet_ops applies after name resolution. This says
      -- nothing about admitting additional expressions in SELECT.
      unless (concreteType x.type).any (·.orderable) ||
        x.type == ⟨.named (some "pg_catalog") "inet",[]⟩ do throw .typeClass
  return (pk,unique)

private def indexName (occupied : List ObjectName) (ns stem label : Name) : Except Error Name := do
  let candidates := (List.range (occupied.length+1)).map fun i => stem ++ "_" ++ label ++ if i == 0 then "" else toString i
  let some n := candidates.find? (fun key => !occupied.contains (ns,key)) | throw .indexName
  unless exactName n do throw .indexName
  return n

/-- The raw index key sequence includes INCLUDE columns when forming PostgreSQL's
default UNIQUE name. Repeated attribute names receive numeric suffixes. -/
def indexColumnLabels (cols : List Name) : List Name := Id.run do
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

/-- Outcomes independent of the heap representation. Only registered schemas
are closed. For an unqualified reference the search path must include the
implicit catalog namespace. In particular an unlisted explicit schema is
not proof that a schema is missing. -/
private def absent (s : TableNamespace.State) (inventory : List ObjectName)
    (ref : TableDefinitionRef) : Bool :=
  let path := (ref.schema.map List.singleton).getD s.searchPath
  exactName ref.name && path.all s.namespaces.contains &&
    (ref.schema.isSome || path.contains "pg_catalog") &&
    !path.any (fun n => inventory.contains (n,ref.name))

/-- IF NOT EXISTS skips transformation. Otherwise PostgreSQL transforms
the OF type and leading LIKE first. ON COMMIT precedes inheritance lookup,
which itself precedes testing the partition bound or creating the heap. -/
private def namespaceStep (tables : Catalog) (s : TableNamespace.State) (c : CreateTable) :
    Except Error (Catalog × TableNamespace.State) := do
  let o := c.options
  let ns := c.schema.getD s.creationSchema
  unless o.persistence != .temporary && o.partitionBy.isNone && !ns.startsWith "pg_" &&
      exactName c.name && s.namespaces.contains ns && s.createSchemas.contains ns &&
      (ConstraintActions.table c).isNone && c.constraints.isEmpty do throw .shape
  let occupied := s.relations.contains (ns,c.name)
  if occupied && c.ifNotExists then return (tables,s)
  match o.origin with
  | .typed r =>
    if tables.any (fun t => t.name == r.name && t.schema.any (fun ns => !s.types.contains (ns,t.name))) then
      throw .shape
    if absent s s.types r then throw .missingType
    let path := (r.schema.map List.singleton).getD s.searchPath
    let some n := path.find? (fun x => s.types.contains (x,r.name)) | throw .shape
    if (r.schema.isSome || path.contains "pg_catalog") && exactName r.name &&
        tables.any (fun t => t.schema == some n && t.name == r.name) then throw .tableRowType
  | .partition r _ =>
    unless c.columns.isEmpty && o.declarations.all (fun d => d matches .overrideColumn _ _ []) do throw .shape
    if o.onCommit.isSome then throw .permanentCommit
    if absent s s.relations r then throw .missingParent
  | .ordinary =>
    if let .like r _ :: _ := o.declarations then
      if absent s s.relations r then throw .missingParent
    unless c.columns.isEmpty && o.declarations.isEmpty do throw .shape
    if let some (r,_) := o.likeTable then
      if absent s s.relations r then throw .missingParent
      throw .shape
    if o.onCommit.isSome then throw .permanentCommit
    if let r :: _ := o.inherits then
      if absent s s.relations r then throw .missingParent
  throw .shape

def applyCreate (tables : Catalog) (s : TableNamespace.State) (c : CreateTable) (temporarySchema : Option Name := none)
    (keyNames : List KeyNaming := []) :
    Except Error (Catalog × TableNamespace.State) := do
  let some c := c.compactDefinition? | namespaceStep tables s c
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

theorem no_certificate_of_error {s : TableNamespace.State} {c : CreateTable}
    (failure : applyCreate tables s c = .error reason) :
    ¬ Nonempty (Certificate p tables ps s c) := by
  rintro ⟨cert⟩
  have step := cert.step
  rw [failure] at step
  contradiction

end SQLean.DDLContract.SchemaCreate
