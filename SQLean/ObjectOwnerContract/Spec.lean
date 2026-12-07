import SQLean.SecurityLabelContract.Spec
namespace SQLean.ObjectOwnerContract
open Advanced
def profileName := "sqlean-pg16-object-owner-v0.1"

structure Role where
  name : Name
  superuser : Bool
  inherited : Bool
  settable : Bool
  createDatabaseObjects : Bool
  createSchemas : List Name
  useWrappers : List Name
  deriving Repr, BEq, Inhabited

structure Grant where
  grantor : Name
  grantee : Option Name
  privilege : Name
  grantable : Bool
  deriving Repr, BEq, Inhabited

structure Object where
  catalog : String
  oid : Nat
  schema : Option Name
  name : Name
  owner : Name
  kind : String
  args : List Nat
  method : Option Name
  acl : Option (List Grant)
  arrayOid : Option Nat
  implicitArray : Bool
  /-- True for a type implicitly created for a table, view or relation. -/
  relationRow : Bool
  /-- Foreign-server wrapper name, when applicable. -/
  wrapper : Option Name
  /-- FOR ALL TABLES or publication of all tables in one or more schemas. -/
  superPublication : Bool
  passwordRequired : Bool
  deriving Repr, BEq, Inhabited

structure State where
  database : Name
  actor : Name
  sessionUser : Name
  roles : List Role
  searchPath : List Name
  usableSchemas : List Name
  objects : List Object
  deriving Repr, BEq, Inhabited

def legal (s : State) := !s.database.isEmpty && s.searchPath.Nodup && s.searchPath.all s.usableSchemas.contains &&
  (s.roles.map (·.name)).Nodup && [s.actor,s.sessionUser].all (s.roles.map (·.name)).contains &&
  (s.objects.map fun o => (o.catalog,o.oid)).Nodup &&
  s.objects.all (fun o => o.oid > 0 && (s.roles.map (·.name)).contains o.owner && o.acl.all (fun a =>
    (a.map fun g => (g.grantor,g.grantee,g.privilege)).Nodup &&
    a.all (fun g => (s.roles.map (·.name)).contains g.grantor && g.grantee.all (s.roles.map (·.name)).contains)))

inductive Error where | outside | privilege | role | kind | sql (code : String) deriving Repr

def resolveRole (s : State) (r : SchemaRole) : Except Error Role := do
  let n ← match r with
    | .named n => pure n | .currentRole | .currentUser => pure s.actor | .sessionUser => pure s.sessionUser
    | .publicRole => throw .role
  let some role := s.roles.find? (·.name == n) | throw .role
  return role

def lookup (s : State) (catalog : String) (namespaced : Bool) (path : List Name) (accept : Object → Bool) : Option Object := do
  let (scopes,n) ← match path with
    | [n] => pure (if namespaced then s.searchPath.map some else [none],n)
    | [ns,n] => do guard (namespaced && s.usableSchemas.contains ns); pure ([some ns],n)
    | [db,ns,n] => do guard (db == s.database && namespaced && s.usableSchemas.contains ns); pure ([some ns],n)
    | _ => none
  -- Multiple matches on the same path entry require an object-specific
  -- disambiguation rule (for example, two encodings of the same collation).
  let candidates := scopes.map (fun ns => s.objects.filter fun o => o.catalog == catalog &&
    o.schema == ns && o.name == n && accept o)
  let [o] ← candidates.find? (!·.isEmpty) | none
  return o

def bindType (s : State) (t : DataType) : Option Nat := do
  guard t.modifiers.isEmpty
  let (ns,n) ← ConversionContract.typeName t.name.scalarBase
  let o ← lookup s "pg_type" true (ns.toList ++ [n]) (fun _ => true)
  if t.name.isArray then o.arrayOid else return o.oid

def proc (s : State) (ref : OpMemberRef) (args : Option (List Nat)) : Option Object := do
  if args.isNone && ref.schema.isNone then
    let [o] := s.objects.filter (fun o => o.catalog == "pg_proc" && o.name == ref.name &&
      o.schema.any s.searchPath.contains) | none
    return o
  lookup s "pg_proc" true (ref.schema.toList ++ [ref.name]) (fun o => args.all (· == o.args))

def resolve (s : State) : OwnerTarget → Option Object
  | .named k path => do
    let cl := SecurityLabelContract.catalogOf k
    let scopes := [.collation,.conversion,.tsDictionary,.tsConfig,.statistics].contains k
    guard (scopes || [.database,.schema,.tablespace,.publication,.subscription,.eventTrigger,.language,.fdw,.server].contains k)
    lookup s cl scopes path (fun _ => true)
  | .typeName _ path => lookup s "pg_type" true path (fun _ => true)
  | .routine k id => do
    let args ← id.arguments.mapM (List.mapM (bindType s))
    let o ← proc s ⟨id.schema,id.name⟩ args
    let ok : Bool := match k with | .routine => true | .procedure => o.kind == "p" | .function => o.kind != "p" | .aggregate => o.kind == "a"
    guard ok
    return o
  | .aggregate a => do
    let args ← (a.direct ++ a.ordered.getD []).mapM (bindType s)
    let o ← proc s a.ref (some args)
    guard (o.kind == "a")
    return o
  | .operator id => do
    let left ← id.left.mapM (bindType s)
    let right ← id.right.mapM (bindType s)
    lookup s "pg_operator" true (id.ref.schema.toList ++ [id.ref.name]) (fun o => o.args == [left.getD 0,right.getD 0])
  | .operatorGroup isClass r method =>
    lookup s (if isClass then "pg_opclass" else "pg_opfamily") true (r.schema.toList ++ [r.name]) (fun o => o.method == some method)
  | .writtenLargeObject token => do
    let i ← (largeObjectOidValue token).toOption
    s.objects.find? fun o => o.catalog == "pg_largeobject" && o.oid == i
  | .largeObject i => s.objects.find? fun o => o.catalog == "pg_largeobject" && o.oid == i

def aclOwner (old next : Name) (acl : List Grant) : List Grant := Id.run do
  let replace := fun (n : Name) => if n == old then next else n
  let mut result : List Grant := []
  for g in acl do
    let x := {g with grantor := replace g.grantor, grantee := g.grantee.map replace}
    let key := fun (y : Grant) => y.grantor == x.grantor && y.grantee == x.grantee && y.privilege == x.privilege
    if result.any key then
      result := result.map (fun y => if key y then {y with grantable := x.grantable || y.grantable} else y)
    else result := result ++ [x]
  return result

def applyOwner (s : State) (c : AlterOwner) : Except Error (Object × List Object) := do
  let recipient ← resolveRole s c.recipient
  let actor ← resolveRole s .currentUser
  if let .writtenLargeObject token := c.target then
    let _ ← (largeObjectOidValue token).mapError Error.sql
  let some o := resolve s c.target | throw .outside
  let some old := s.roles.find? (·.name == o.owner) | throw .outside
  if o.catalog == "pg_foreign_data_wrapper" && (!actor.superuser || !recipient.superuser) then throw .privilege
  if let .typeName true _ := c.target then
    unless o.kind == "d" do throw .kind
  if o.catalog == "pg_type" && (o.relationRow || o.implicitArray) then throw .kind
  if o.owner == recipient.name then return (o,s.objects)
  unless actor.superuser || old.inherited do throw .privilege
  unless o.catalog == "pg_event_trigger" || actor.superuser || recipient.settable do throw .privilege
  match o.catalog with
  | "pg_namespace" =>
    if o.name.startsWith "pg_" then throw .outside
    unless actor.superuser || actor.createDatabaseObjects do throw .privilege
  | "pg_foreign_server" =>
    unless actor.superuser || o.wrapper.any recipient.useWrappers.contains do throw .privilege
  | "pg_event_trigger" => unless recipient.superuser do throw .privilege
  | "pg_publication" =>
    unless actor.superuser || ((recipient.superuser || recipient.createDatabaseObjects) && (!o.superPublication || recipient.superuser)) do throw .privilege
  | "pg_subscription" =>
    unless actor.superuser || (o.passwordRequired && actor.createDatabaseObjects) do throw .privilege
  | "pg_database" => throw .outside
  | _ =>
    unless actor.superuser || o.schema.all recipient.createSchemas.contains do throw .privilege
  if o.catalog == "pg_type" then
    -- Composite and range types also own a backing relation or multirange.
    unless ["b","d","e"].contains o.kind do throw .outside
    unless o.arrayOid.all (fun oid => s.objects.any (fun a => a.oid == oid && a.catalog == "pg_type" &&
      a.implicitArray && a.owner == o.owner)) do throw .outside
  let update := fun (x : Object) => if x.catalog == o.catalog && (x.oid == o.oid ||
      (o.catalog == "pg_type" && some x.oid == o.arrayOid)) then
      {x with owner := recipient.name, acl := x.acl.map (aclOwner old.name recipient.name)} else x
  return (o,s.objects.map update)

structure Certificate (state : Option State) (c : AlterOwner) where
  before : State
  address : Object
  after : List Object
  supplied : state = some before
  input : legal before = true
  written : applyOwner before c = .ok (address,after)
  output : legal {before with objects := after} = true
end SQLean.ObjectOwnerContract
