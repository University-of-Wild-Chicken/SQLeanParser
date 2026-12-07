import SQLean.ViewContract.Spec
import SQLean.SelectContract.Descriptor.Spec
import SQLean.TableNamespace

namespace SQLean.ViewDefinitionContract
open Advanced SelectContract

def profileName := "sqlean-pg16-view-definition-v0.1"

structure Entry where
  schema : Name
  name : Name
  owned : Bool
  columns : List OutputColumn
  deriving Repr, BEq, Inhabited

structure State where
  temporarySchema : Name := "pg_temp"
  canCreateTemporary : Bool := true
  views : List Entry := []
  database : Option Name := none
  deriving Repr, BEq, Inhabited

/-- The legacy profile's closed inventory places unqualified physical tables in public. -/
def defaultNamespace (tables : Catalog) (views : ViewContract.Catalog) (temp : Name) : TableNamespace.State :=
  let names := tables.flatMap (fun t =>
    (t.name :: t.namedKeys.map Prod.fst).map (fun n => (t.schema.getD "public",n))) ++
    views.map (fun v => (v.schema,v.name))
  let schemas := (["public",temp] ++ names.map Prod.fst).eraseDups
  ⟨"public",schemas,[temp,"public"],schemas,names,names⟩

def physical (tables : Catalog) : Catalog := ViewContract.queryCatalog tables

def entryTable (ns : TableNamespace.State) (e : Entry) : CatalogTable :=
  {name := e.name, schema := some e.schema, exposeUnqualified := TableNamespace.visible ns e.schema e.name,
   columns := e.columns.map (fun c => {name := c.name,type := c.type.base.dataType,nullable := some true}),
   columnCollations := e.columns.filterMap (fun c => c.collation.map (fun id => (c.name,id)))}

def queryCatalog (ns : TableNamespace.State) (s : State) (tables : Catalog) :=
  physical tables ++ s.views.map (entryTable ns)

def legal (ns : TableNamespace.State) (s : State) (tables : Catalog) :=
  TableNamespace.wellFormed ns && TableNamespace.compatible ns (physical tables) &&
    TableNamespace.idOK s.temporarySchema && (s.temporarySchema == "pg_temp" || ns.namespaces.contains s.temporarySchema) &&
    (s.views.map (fun e => (e.schema,e.name))).Nodup && s.views.all (fun e =>
      ns.relations.contains (e.schema,e.name) && e.columns.length ≤ 1600 &&
      (e.columns.map (·.name)).Nodup && e.columns.all (fun c => TableNamespace.idOK c.name &&
        c.type.nullable && concreteType c.type.base.dataType == some c.type.base &&
        c.collation.isSome == c.type.base.collatable)) &&
    (physical tables).all (fun t => !s.views.any (fun e => t.schema == some e.schema && t.name == e.name))

/-- gram.y makeRecursiveViewSelect constructs SELECT alias,... FROM view over
one recursive CTE. An explicit alias list is required even without a self reference. -/
def body (d : ViewDefinition) : Advanced.Query :=
  if d.recursive then
    {ctes := [⟨d.name,d.query,d.aliases,{}⟩], recursive := true,
     body := .select {items := d.aliases.map (fun a => .expression (.column none a)),source := some (.table d.name)}}
  else d.query

def requestsCheck (d : ViewDefinition) := d.checkOption.isSome || d.options.any (·.name == "check_option")

/-- Recognize scalar projection expressions for the automatic-updatability rule.
Catalog-sensitive calls outside these constructors require separate evidence. -/
private def simpleScalar : Advanced.Expr → Bool
  | .literal _ | .null | .decimal _ | .contextValue _ | .column .. => true
  | .binary _ a b => simpleScalar a && simpleScalar b
  | .unary _ a | .cast a _ | .collate a _ | .isNull a _ => simpleScalar a
  | _ => false

private def plainItem : Advanced.SelectItem → Bool
  | .all .. => true | .expression e _ => simpleScalar e

private def sourceTable (cat : Catalog) (n : Name) (ns : Option Name) := cat.find? fun t =>
  t.name == n && (ns.map (fun k => t.schema == some k)).getD t.exposeUnqualified

private def updatableItem (base : CatalogTable) (aliases : List Name) : Advanced.SelectItem → Option Bool
  | .all .. => some (!base.columns.isEmpty)
  | .expression (.column ..) _ => some true
  | .expression (.cast (.column _ n _) t) _ => do
    let i ← (base.columns.zipIdx).findSome? (fun (c,i) =>
      if aliases[i]?.getD c.name == n then some i else none)
    let col ← base.columns[i]?
    let src ← concreteType col.type
    let dst ← concreteType t
    if src != dst then return false
    guard ([ScalarType.int32,.int64,.smallInt,.bool,.text,.date,.uuid].contains src)
    return true
  | .expression (.cast ..) _ => none
  | .expression _ _ => some false

def updatable (cat : Catalog) (q : Advanced.Query) : Option Bool := do
  if !q.ctes.isEmpty || q.offset.isSome || q.limit.isSome then return false
  let .select s := q.body | return false
  if s.distinct || !s.distinctOn.isEmpty || !s.groupBy.isEmpty || s.having.isSome then return false
  let some (.table n _ aliases schema) := s.source | return false
  if AggregateContract.handles q || WindowContract.handles q || SetReturningContract.handles q then return false
  guard (s.items.all plainItem && q.orderBy.all (fun o => simpleScalar o.expr))
  let base ← sourceTable cat n schema
  let writable := s.items.map (updatableItem base aliases)
  if writable.contains (some true) then return true
  guard (writable.all Option.isSome)
  return false

/-- When a temporary relation is visible, this additional rule certifies direct
base-relation projections. The relation lookup retains the declared search path. -/
def readsTemporary (cat : Catalog) (s : State) (q : Advanced.Query) : Option Bool := do
  if !cat.any (·.schema == some s.temporarySchema) then return false
  let .select sel := q.body | none
  guard (q.ctes.isEmpty && sel.items.all plainItem && sel.whereClause.all simpleScalar &&
    sel.having.all simpleScalar && sel.groupBy.all simpleScalar && sel.distinctOn.all simpleScalar &&
    q.orderBy.all (fun o => simpleScalar o.expr) && q.limit.all simpleScalar && q.offset.all simpleScalar)
  match sel.source with
  | none => return false
  | some (.table n _ _ schema) =>
    let t ← cat.find? (fun t => t.name == n && (schema.map (fun k => t.schema == some k)).getD t.exposeUnqualified)
    return t.schema == some s.temporarySchema
  | _ => none

inductive Issue where | sql (code : String) | outside deriving Repr, BEq
abbrev Result := Except Issue

private def ensure (ok : Bool) (code : String) : Result Unit := unless ok do throw (.sql code)

def address (ns : TableNamespace.State) (s : State) (cat : Catalog) (d : ViewDefinition) : Result (Name × Name) := do
  let explicitTemp := d.schema == some "pg_temp" || d.schema == some s.temporarySchema
  let temp ← if explicitTemp || d.persistence == .temporary then pure true else
    match readsTemporary cat s (body d) with | some b => pure b | none => throw .outside
  let namespaceName := if explicitTemp then s.temporarySchema else
    d.schema.getD (if temp then s.temporarySchema else ns.creationSchema)
  ensure (namespaceName == s.temporarySchema || ns.namespaces.contains namespaceName) "3F000"
  ensure (!temp || namespaceName == s.temporarySchema) "42P16"
  ensure (if namespaceName == s.temporarySchema then s.canCreateTemporary else ns.createSchemas.contains namespaceName) "42501"
  unless TableNamespace.idOK d.name do throw .outside
  return (namespaceName,d.name)

def viewOptionText : ViewOptionValue → String
  | .identifier n | .string n | .operator n => n
  | .numeric n =>
    let raw := if n.startsWith "+" then (n.drop 1).toString else n
    match raw.toInt? with
    | some i => if -2147483648 ≤ i && i ≤ 2147483647 then toString i else raw
    | none => raw

private def boolRelOption (raw : String) :=
  let v := raw.toLower
  !v.isEmpty && v != "o" && ((["true","false","yes","no","on","off"] : List String).any (·.startsWith v) ||
    v == "1" || v == "0")

def reloptions (d : ViewDefinition) : Result (List (Name × String)) := do
  let mut opts := d.options
  if let some c := d.checkOption then
    opts := opts ++ [⟨none,"check_option",some (.string (if c == .localCheck then "local" else "cascaded"))⟩]
  ensure ((opts.map (·.name)).Nodup && opts.all (·.namespaceName.isNone)) "22023"
  opts.mapM fun o => do
    let text := (o.value.map viewOptionText).getD "true"
    ensure (match o.name with
      | "check_option" => ["local","cascaded"].contains text.toLower
      | "security_invoker" | "security_barrier" => boolRelOption text
      | _ => false) "22023"
    return (o.name,text)

def replacement (ns : TableNamespace.State) (s : State) (id : Name × Name)
    (replace : Bool) (cols : List OutputColumn) : Result Bool := do
  if ns.relations.contains id then
    if !replace then throw (.sql "42P07")
    if let some prior := s.views.find? (fun v => (v.schema,v.name) == id) then
      ensure prior.owned "42501"
      ensure (prior.columns == cols.take prior.columns.length) "42P16"
      return true
    throw .outside
  if ns.types.contains id then throw .outside
  return false

structure Certificate (p : Profile) (tables : Catalog) (ns : TableNamespace.State) (s : State) (d : ViewDefinition) where
  inventory : legal ns s tables = true
  grammar : (d.recursive → !d.aliases.isEmpty && d.checkOption.isNone)
  readOnly : d.into = none
  output : List OutputColumn
  query : Descriptor.Valid p (queryCatalog ns s tables) [] (body d) output
  checkable : requestsCheck d = true → updatable (queryCatalog ns s tables) (body d) = some true
  columns : ViewContract.ColumnsValid d.aliases output
  persistence : d.persistence ≠ .unlogged
  id : Name × Name
  found : address ns s (queryCatalog ns s tables) d = .ok id
  replaced : Bool
  previous : replacement ns s id d.replace (ViewContract.viewColumns d.aliases output) = .ok replaced
  options : List (Name × String)
  settings : reloptions d = .ok options

end SQLean.ViewDefinitionContract
