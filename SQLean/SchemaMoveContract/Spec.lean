import SQLean.CatalogObjectContract.Spec

namespace SQLean.SchemaMoveContract
open Advanced
abbrev Address := SecurityLabelContract.Address
abbrev Object := ObjectOwnerContract.Object
abbrev Result := RenameContract.Result

def profileName := "sqlean-pg16-catalog-schema-moves-v0.1"

/-- The namespace column of a registered physical row, addressed by catalog and OID. -/
structure Location where
  address : Address
  schemaOid : Nat
  deriving Repr, BEq, Inhabited

structure Extension where
  oid : Nat
  relocatable : Bool
  members : List Address
  /-- Dependent extensions whose control files specify no_relocate for this extension. -/
  noRelocate : List Nat
  deriving Repr, BEq, Inhabited

structure State where
  catalog : CatalogObjectContract.State
  locations : List Location
  /-- Ordinary whole-object pg_depend edges pointing to pg_namespace. -/
  dependencies : List Location
  extensions : List Extension
  /-- Conversions with condefault and their encoding pairs. -/
  defaultConversions : List (Nat × Nat × Nat)
  accessMethods : List Name
  deriving Repr, BEq, Inhabited

structure Output where
  locations : List Location
  dependencies : List Location
  deriving Repr, BEq, Inhabited

def project (s : State) : Output := ⟨s.locations,s.dependencies⟩

def schema? (s : State) (oid : Nat) := RenameContract.object? s.catalog.inventory "pg_namespace" oid

def legal (s : State) :=
  s.accessMethods.Nodup && CatalogObjectContract.legal s.catalog && (s.locations.map (·.address)).Nodup &&
  s.locations.all (fun l => l.address.oid > 0 && l.address.subId == 0 && (schema? s l.schemaOid).isSome) &&
  (s.dependencies.map (·.address)).Nodup && s.dependencies.all s.locations.contains &&
  (s.extensions.map (·.oid)).Nodup && s.extensions.all (fun e => e.members.Nodup && e.noRelocate.Nodup &&
    (RenameContract.object? s.catalog.inventory "pg_extension" e.oid).isSome) &&
  (s.defaultConversions.map Prod.fst).Nodup && s.defaultConversions.all (fun c =>
    (RenameContract.object? s.catalog.inventory "pg_conversion" c.1).isSome)

private def known : Option α → Result α
  | some v => pure v | none => throw .outside

private def inside (condition : Bool) : Result Unit := unless condition do throw .outside
private def need (condition : Bool) (error : String) : Result Unit := unless condition do throw (.sql error)

private def byId (s : State) (address : Address) :=
  known (RenameContract.object? s.catalog.inventory address.catalog address.oid)

private def loc (s : State) (addr : Address) := known (s.locations.find? (·.address == addr))

private def ns (s : State) (name : Name) : Result Object := do
  inside (name != "pg_temp" && s.catalog.closedNames.contains ("pg_namespace",name))
  let some row := s.catalog.inventory.owners.objects.find? (fun o => o.catalog == "pg_namespace" && o.name == name)
    | throw (.sql "3F000")
  return row

private def path (s : State) (ids : List Name) : Result Unit := do
  inside (!ids.isEmpty && ids.length ≤ 3)
  if let [db,_,_] := ids then need (db == s.catalog.inventory.owners.database) "0A000"
  if let _ :: name :: _ := ids.reverse then
    let _ ← ns s name
    need (s.catalog.inventory.owners.usableSchemas.contains name) "42501"

private def genericKind : LabelNamedKind → Bool
  | .collation | .conversion | .statistics | .tsParser | .tsTemplate | .tsDictionary | .tsConfig | .extension => true
  | _ => false

private def argumentType (s : State) (t : DataType) : Result Nat := do
  inside t.modifierValues.isEmpty
  let (sc,n) ← match t.name.scalarBase with
    | .text => pure (none,"text") | .json => pure (none,"json") | .name => pure (none,"name")
    | base => known (ConversionContract.typeName base)
  let names := sc.toList ++ [n]
  path s names
  inside (s.catalog.closedNames.contains ("pg_type",n))
  let some o := ObjectOwnerContract.lookup s.catalog.inventory.owners "pg_type" true names (fun _ => true)
    | throw (.sql "42704")
  if t.name.isArray then
    let some oid := o.arrayOid | throw (.sql "42704")
    return oid
  return o.oid

def resolve (s : State) (target : SchemaMoveTarget) : Result CatalogObjectContract.Bound := do
  match target with
  | .typePath domain ids =>
    path s ids
    let n ← known ids.getLast?
    inside (s.catalog.closedNames.contains ("pg_type",n))
    let some o := ObjectOwnerContract.lookup s.catalog.inventory.owners "pg_type" true ids (fun _ => true)
      | throw (.sql "42704")
    need (!domain || o.kind == "d") "42809"
    return ⟨CatalogObjectContract.address o,CatalogObjectContract.owns s.catalog o⟩
  | .catalog ref =>
    -- PostgreSQL includes temporary schemas in type lookup but excludes them for
    -- several other object classes. This snapshot has one shared search path.
    inside (!s.catalog.inventory.owners.searchPath.any (·.startsWith "pg_temp_"))
    match ref with
    | .named k ids =>
      inside (genericKind k)
      if k != .extension then path s ids
      if k == .collation then
        let n ← known ids.getLast?
        inside (s.catalog.closedNames.contains ("pg_collation",n))
        let paths := match ids.reverse with | _ :: sc :: _ => [sc] | _ => s.catalog.inventory.owners.searchPath
        if !s.catalog.inventory.owners.objects.any (fun o => o.catalog == "pg_collation" && o.name == n &&
            o.schema.any paths.contains) then throw (.sql "42704")
    | .routine k ids args ordered =>
      if k == .aggregate then
        if let some e := RenameContract.aggregateArgumentError args ordered then throw (.sql e)
      path s ids
      let n ← known ids.getLast?
      inside (s.catalog.closedNames.contains ("pg_proc",n))
      let direct := args.getD []
      let all := if direct.getLast?.any (·.mode == .variadic) then direct else direct ++ ordered.getD []
      let inputs := all.filter (·.mode != .output)
      need (inputs.length ≤ 100) "54023"
      let types ← inputs.mapM (fun a => argumentType s a.type)
      let o ← RenameContract.resolveRoutineOids s.catalog.inventory k ids types args.isSome
        (!all.isEmpty && all.all (·.mode == .unspecified))
      return ⟨CatalogObjectContract.address o,CatalogObjectContract.owns s.catalog o⟩
    | .operator id =>
      let left ← id.left.mapM (argumentType s)
      let right ← id.right.mapM (argumentType s)
      if let some sc := id.ref.schema then
        inside (sc != "pg_temp" && s.catalog.closedNames.contains ("pg_namespace",sc))
        if !s.catalog.inventory.owners.objects.any (fun o => o.catalog == "pg_namespace" && o.name == sc) then
          throw (.sql "42883")
        path s [sc,id.ref.name]
      inside (s.catalog.closedNames.contains ("pg_operator",id.ref.name))
      let some o := ObjectOwnerContract.lookup s.catalog.inventory.owners "pg_operator" true
          (id.ref.schema.toList ++ [id.ref.name]) (fun x => x.args == [left.getD 0,right.getD 0])
        | throw (.sql "42883")
      return ⟨CatalogObjectContract.address o,CatalogObjectContract.owns s.catalog o⟩
    | .operatorGroup cls r method =>
      need (s.accessMethods.contains method) "42704"
      path s (r.schema.toList ++ [r.name])
      inside (s.catalog.closedNames.contains (if cls then "pg_opclass" else "pg_opfamily",r.name))
      let some o := ObjectOwnerContract.resolve s.catalog.inventory.owners (.operatorGroup cls r method)
        | throw (.sql "42704")
      return ⟨CatalogObjectContract.address o,CatalogObjectContract.owns s.catalog o⟩
    | .shortOperator .. => throw (.sql "42601")
    | _ => throw .outside
    return ← CatalogObjectContract.resolve s.catalog ref

private def genericCatalogs := ["pg_proc","pg_operator","pg_opclass","pg_opfamily","pg_collation",
  "pg_conversion","pg_statistic_ext","pg_ts_parser","pg_ts_template","pg_ts_dict","pg_ts_config"]

private def scopeChange (s : State) (old dst : Nat) : Result Unit := do
  for id in [old,dst] do
    let key ← known (schema? s id)
    need (!key.name.startsWith "pg_temp_" && !key.name.startsWith "pg_toast_temp_" && key.name != "pg_toast") "0A000"
    -- PostgreSQL suppresses normal dependency rows for pinned namespaces.
    inside (id ≥ 16384 || key.name == "public")

private def whereObject (s : State) (o : Object) : Result Location := do
  let l ← loc s (CatalogObjectContract.address o)
  let sc ← known (schema? s l.schemaOid)
  inside (o.schema == some sc.name)
  return l

private def collisions (s : State) (o dst : Object) : Result Unit := do
  inside (s.catalog.closedNames.contains (o.catalog,o.name))
  let others := s.catalog.inventory.owners.objects.filter (fun x =>
    x.catalog == o.catalog && x.oid != o.oid && x.schema == some dst.name)
  let keyMatch := fun (x : Object) => x.name == o.name &&
    (!["pg_operator","pg_proc"].contains o.catalog || x.args == o.args) &&
    (!["pg_opclass","pg_opfamily"].contains o.catalog || x.method == o.method)
  let code := match o.catalog with
    | "pg_proc" => "42723" | "pg_operator" => "23505" | "pg_class" => "42P07" | _ => "42710"
  need (!others.any keyMatch) code
  if o.catalog == "pg_conversion" then
    if let some entry := s.defaultConversions.find? (·.1 == o.oid) then
      -- The backend's con_default index includes OID. CREATE prevents ambiguous defaults,
      -- but SET SCHEMA uses the generic namespace update.
      inside (!others.any fun x => s.defaultConversions.any fun c => c.1 == x.oid && c.2 == entry.2)

private def generic (s : State) (o dst : Object) (auth : Bool) : Result (List Address) := do
  inside (genericCatalogs.contains o.catalog)
  let l ← whereObject s o
  if l.schemaOid == dst.oid then return []
  scopeChange s l.schemaOid dst.oid
  need auth "42501"
  collisions s o dst
  return [l.address]

private def typeObjects (s : State) (o dst : Object) (auth : Bool) : Result (List Address) := do
  need auth "42501"
  need (!o.implicitArray) "42809"
  let l ← whereObject s o
  if l.schemaOid != dst.oid then
    scopeChange s l.schemaOid dst.oid
    collisions s o dst
  need (!o.relationRow) "42809"
  if l.schemaOid == dst.oid then return []
  inside (["b","d","e","c","r","m"].contains o.kind)
  let mut moves := [l.address]
  if o.kind == "c" then
    let rel ← known (s.catalog.inventory.relations.find? (·.rowType == some o.oid))
    let c ← byId s ⟨"pg_class",rel.oid,0⟩
    inside (c.kind == "c" && (← whereObject s c).schemaOid == l.schemaOid)
    collisions s c dst
    moves := CatalogObjectContract.address c :: moves
  if o.kind == "d" then
    for constraint in s.catalog.inventory.members.filter (fun m => m.catalog == "pg_constraint" &&
        m.parentCatalog == "pg_type" && m.parent == o.oid) do
      let addr : Address := ⟨constraint.catalog,constraint.oid,0⟩
      inside ((← loc s addr).schemaOid == l.schemaOid)
      moves := addr :: moves
  if let some id := o.arrayOid then
    let ar ← byId s ⟨"pg_type",id,0⟩
    inside (ar.implicitArray && (← whereObject s ar).schemaOid == l.schemaOid)
    collisions s ar dst
    moves := CatalogObjectContract.address ar :: moves
  return moves

private def extensionObjects (s : State) (o dst : Object) (auth : Bool) : Result (List Address) := do
  need auth "42501"
  let e ← known (s.extensions.find? (·.oid == o.oid))
  need (!e.members.contains (CatalogObjectContract.address dst)) "55000"
  let l ← loc s (CatalogObjectContract.address o)
  if l.schemaOid == dst.oid then return []
  need e.relocatable "0A000"
  -- Dependency scan order affects precedence when different members can fail.
  inside e.noRelocate.isEmpty
  scopeChange s l.schemaOid dst.oid
  let mut moves := [l.address]
  for addr in e.members do
    let row ← byId s addr
    -- A closed extension containing only generic namespace objects has no
    -- recursive dependent relations or types.
    inside (genericCatalogs.contains row.catalog)
    let old ← whereObject s row
    inside (old.schemaOid == l.schemaOid)
    let allowed := if ["pg_ts_parser","pg_ts_template"].contains row.catalog then
      s.catalog.inventory.owners.roles.any (fun r => r.name == s.catalog.inventory.owners.actor && r.superuser)
      else CatalogObjectContract.owns s.catalog row
    moves := moves ++ (← generic s row dst allowed)
  return moves

def plan (s : State) (cmd : SchemaMove) (found : CatalogObjectContract.Bound) : Result (Nat × List Address) := do
  let dst ← ns s cmd.destination
  let role ← known (s.catalog.inventory.owners.roles.find? (·.name == s.catalog.inventory.owners.actor))
  need (role.superuser || role.createSchemas.contains dst.name) "42501"
  let o ← byId s found.address
  let moved ← match o.catalog with
    | "pg_extension" => extensionObjects s o dst found.authorized
    | "pg_type" => typeObjects s o dst found.authorized
    | _ => generic s o dst found.authorized
  return (dst.oid,moved)

def relocate (s : State) (destination : Nat) (moved : List Address) : Output :=
  let update := fun (l : Location) => if moved.contains l.address then {l with schemaOid := destination} else l
  ⟨s.locations.map update,s.dependencies.map update⟩

/-- Reuse the projected rows as an input snapshot. Globally named extensions
retain their global lookup identity while extnamespace changes. -/
def successor (s : State) (out : Output) : State :=
  let owners := s.catalog.inventory.owners
  let objects := owners.objects.map fun o =>
    if o.schema.isNone then o else
      match out.locations.find? (·.address == CatalogObjectContract.address o) with
      | none => o
      | some l => {o with schema := (schema? s l.schemaOid).map (·.name)}
  let inventory := {s.catalog.inventory with owners := {owners with objects}}
  {s with catalog := {s.catalog with inventory}, locations := out.locations, dependencies := out.dependencies}

def actionError (cmd : SchemaMove) : Option String :=
  match cmd.target with
  | .catalog ref => CatalogObjectContract.actionError (.comment ref none)
  | _ => none

structure Certificate (snapshot : Option State) (cmd : SchemaMove) where
  before : State
  grammarAction : actionError cmd = none
  supplied : snapshot = some before
  wellFormed : legal before = true
  target : CatalogObjectContract.Bound
  resolved : resolve before cmd.target = .ok target
  destination : Nat
  moved : List Address
  permitted : plan before cmd target = .ok (destination,moved)
  after : Output
  transition : after = relocate before destination moved
  postcondition : legal (successor before after) = true

theorem not_certified_of_actionError (err : actionError cmd = some code) : ¬ Nonempty (Certificate snapshot cmd) := by
  rintro ⟨c⟩
  simp [c.grammarAction] at err

end SQLean.SchemaMoveContract
