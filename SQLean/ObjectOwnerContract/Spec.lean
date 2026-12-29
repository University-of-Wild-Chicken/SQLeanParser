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
  /-- When present, each catalog/name pair closes that lookup across the
  schemas of this snapshot. Missing pairs supply no negative evidence. -/
  closedNames? : Option (List (String × Name)) := none
  deriving Repr, BEq, Inhabited

def closed (s : State) (catalog : String) (name : Name) : Bool :=
  s.closedNames?.any (·.contains (catalog,name))

def registered (s : State) := s.objects.filter (fun o => closed s o.catalog o.name)

def validKeys (registered : List Object) : Bool :=
  let scopedKinds := ["pg_proc","pg_type","pg_class","pg_operator","pg_opfamily","pg_opclass","pg_collation",
    "pg_conversion","pg_statistic_ext","pg_ts_parser","pg_ts_template","pg_ts_config","pg_ts_dict"]
  -- Only the database-encoding-compatible collation is projected at
  -- each key. Catalogs with overloads include their signature or method.
  registered.all (fun o => o.oid < 4294967296 && o.schema.isSome == scopedKinds.contains o.catalog &&
    o.method.isSome == ["pg_opclass","pg_opfamily"].contains o.catalog &&
    (o.catalog != "pg_largeobject" || o.name == toString o.oid) &&
    (o.catalog != "pg_proc" || ["p","f","a","w"].contains o.kind)) &&
  (registered.map fun o => (o.catalog,o.schema,o.name,
    if ["pg_proc","pg_operator"].contains o.catalog then o.args else [],
    if ["pg_opclass","pg_opfamily"].contains o.catalog then o.method else none)).Nodup

def legal (s : State) := !s.database.isEmpty && s.searchPath.Nodup && s.searchPath.all s.usableSchemas.contains &&
  (s.roles.map (·.name)).Nodup && [s.actor,s.sessionUser].all (s.roles.map (·.name)).contains &&
  (s.objects.map fun o => (o.catalog,o.oid)).Nodup &&
  s.closedNames?.all (fun ns => ns.Nodup && ns.all (fun x => !x.1.isEmpty && !x.2.isEmpty) &&
    validKeys (registered s) && s.usableSchemas.all (fun n => !closed s "pg_namespace" n ||
      s.objects.any (fun o => o.catalog == "pg_namespace" && o.schema.isNone && o.name == n))) &&
  s.objects.all (fun o => o.oid > 0 && (s.roles.map (·.name)).contains o.owner && o.acl.all (fun a =>
    (a.map fun g => (g.grantor,g.grantee,g.privilege)).Nodup &&
    a.all (fun g => (s.roles.map (·.name)).contains g.grantor && g.grantee.all (s.roles.map (·.name)).contains)))

/-- Reassigning schema names changes registered keys but preserves addresses,
owners and ACLs. Namespace objects themselves have no schema column. -/
def relabel (s : State) (f : Object → Option Name) : State :=
  {s with objects := s.objects.map fun o => {o with schema := f o}}

theorem registered_relabel (s : State) (f : Object → Option Name) :
    registered (relabel s f) = (registered s).map (fun o => {o with schema := f o}) := by
  rw [registered,relabel,List.filter_map]
  rfl

theorem legal_relabel {s : State} (valid : legal s = true)
    (f : Object → Option Name) (stable : ∀ o, o.catalog = "pg_namespace" → f o = o.schema)
    (keys : validKeys ((registered s).map (fun o => {o with schema := f o})) = true) :
    legal (relabel s f) = true := by
  have ns (name : Name) :
      (relabel s f).objects.any (fun o => o.catalog == "pg_namespace" && o.schema.isNone && o.name == name) =
      s.objects.any (fun o => o.catalog == "pg_namespace" && o.schema.isNone && o.name == name) := by
    rw [relabel,List.any_map]
    apply congrArg (List.any s.objects)
    funext o
    by_cases h : o.catalog = "pg_namespace"
    · simp [Function.comp_apply,h,stable]
    · have nope : (o.catalog == "pg_namespace") = false := by simpa using h
      simp [Function.comp_apply,nope]
  simp only [legal,registered_relabel,keys,ns,
    Bool.and_eq_true,Option.all_eq_true] at valid ⊢
  simp only [relabel,List.map_map,List.all_map]
  obtain ⟨⟨fixed,closed⟩,grants⟩ := valid
  refine ⟨⟨fixed,?_⟩,grants⟩
  intro l h
  obtain ⟨⟨ok,_⟩,used⟩ := closed l h
  exact ⟨⟨ok,trivial⟩,used⟩

inductive Error where | outside | privilege | role | kind | sql (code : String) deriving Repr

def resolveRole (s : State) (r : SchemaRole) : Except Error Role := do
  let n ← match r with
    | .named n => pure n | .currentRole | .currentUser => pure s.actor | .sessionUser => pure s.sessionUser
    | .publicRole => throw .role
  let some role := s.roles.find? (·.name == n) |
    if s.closedNames?.isSome && !closed s "pg_authid" n then throw .outside else throw .role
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

/-- Explicit qualification checks the database and schema before the
leaf lookup. Omission from usableSchemas alone does not prove absence. -/
def checkedScopes (s : State) (namespaced : Bool) (path : List Name) :
    Except Error (List (Option Name) × Name) := do
  match path.reverse with
  | [name] => return (if namespaced then s.searchPath.map some else [none],name)
  | name :: ns :: rest =>
    unless namespaced && rest.length ≤ 1 do throw .outside
    if let [db] := rest then
      unless db == s.database do throw (.sql "0A000")
    unless s.usableSchemas.contains ns do
      if closed s "pg_namespace" ns && ns != "pg_temp" &&
          !(s.objects.any (fun o => o.catalog == "pg_namespace" && o.name == ns)) then
        throw (.sql "3F000")
      throw .outside
    return ([some ns],name)
  | _ => throw .outside

def closedObject (s : State) (cat : String) (namespaced : Bool) (path : List Name)
    (accept : Object → Bool := fun _ => true) : Except Error Object := do
  -- The temporary namespace participates in relation and type search,
  -- but not in lookup of other schema-qualified objects.
  if namespaced && path.length == 1 && !["pg_class","pg_type"].contains cat &&
      s.searchPath.any (·.startsWith "pg_temp_") then throw .outside
  let (_,name) ← checkedScopes s namespaced path
  unless closed s cat name do throw .outside
  if let some o := lookup s cat namespaced path accept then return o
  throw (.sql (match cat with
    | "pg_namespace" => "3F000" | "pg_class" => "42P01" | _ => "42704"))

/-- The access method is looked up before the operator group namespace.
Only a projected index method supports a positive lookup here. -/
def closedGroup (s : State) (cls : Bool) (r : OpMemberRef) (method : Name) : Except Error Object := do
  let am ← closedObject s "pg_am" false [method]
  if am.kind == "t" then throw (.sql "55000")
  unless am.kind == "i" do throw .outside
  closedObject s (if cls then "pg_opclass" else "pg_opfamily") true
    (r.schema.toList ++ [r.name]) (·.method == some method)

/-- A plain type argument is looked up before the routine. Resolution
of typmods, shell types or a missing array identity requires other facts. -/
def closedType (s : State) (t : DataType) : Except Error Object := do
  unless t.modifierValues.isEmpty do throw .outside
  let spelling := match t.name.scalarBase with
    | .text => some (none,"text") | .json => some (none,"json") | .name => some (none,"name")
    | other => ConversionContract.typeName other
  let some (schema,name) := spelling | throw .outside
  let base ← closedObject s "pg_type" true (schema.toList ++ [name])
  unless t.name.isArray do return base
  let some id := base.arrayOid | throw .outside
  let some arr := s.objects.find? (fun o => o.catalog == "pg_type" && o.oid == id &&
    o.implicitArray && o.schema == base.schema) | throw .outside
  return arr

/-- A supplied argument list selects by input signature first. With
no signature, search-path masking precedes filtering by object kind. -/
private def closedRoutine (s : State) (k : LabelRoutineKind) (path : List Name)
    (args : Option (List Nat)) : Except Error Object := do
  if path.length == 1 && s.searchPath.any (·.startsWith "pg_temp_") then throw .outside
  let (scopes,name) ← checkedScopes s true path
  unless closed s "pg_proc" name do throw .outside
  let rows := scopes.flatMap fun sc => s.objects.filter fun o =>
    o.catalog == "pg_proc" && o.schema == sc && o.name == name
  let accepts := fun (o : Object) => match k with
    | .routine => true | .procedure => o.kind == "p" | _ => o.kind != "p"
  let hit ← if let some signature := args then pure (rows.find? (·.args == signature)) else do
    let visible := rows.foldl (fun (seen : List Object) o =>
      if seen.any (·.args == o.args) then seen else seen ++ [o]) []
    let choices := visible.filter accepts
    if choices.length > 1 then throw (.sql "42725")
    pure choices.head?
  let some o := hit | throw (.sql "42883")
  unless accepts o && (k != .aggregate || o.kind == "a") do throw .kind
  return o

private def legacyLookup (s : State) (t : OwnerTarget) : Except Error Object := do
  let some o := resolve s t | throw .outside
  return o

def resolveOwner (s : State) (t : OwnerTarget) : Except Error Object := do
  if s.closedNames?.isNone then return ← legacyLookup s t
  match t with
  | .named k path =>
    let ns := [.collation,.conversion,.tsDictionary,.tsConfig,.statistics].contains k
    unless ns || [.schema,.publication,.subscription,.eventTrigger,.language,.fdw,.server].contains k do
      return ← legacyLookup s t
    closedObject s (SecurityLabelContract.catalogOf k) ns path
  | .typeName _ path => closedObject s "pg_type" true path
  | .operatorGroup cls r method => closedGroup s cls r method
  | .aggregate a =>
    unless a.ordered.isNone do throw .outside
    let args ← a.direct.mapM fun arg => return (← closedType s arg).oid
    closedRoutine s .aggregate (a.ref.schema.toList ++ [a.ref.name]) (some args)
  | .routine k id =>
    -- A procedure or generic routine with a nonempty argument list
    -- may additionally require proallargtypes, absent from this state.
    unless k == .function || id.arguments.all (·.isEmpty) do throw .outside
    let args ← id.arguments.mapM fun sig => sig.mapM fun arg => return (← closedType s arg).oid
    closedRoutine s k (id.schema.toList ++ [id.name]) args
  | .largeObject _ | .writtenLargeObject _ =>
    let oid ← match t with
      | .largeObject id => pure id
      | .writtenLargeObject n => (largeObjectOidValue n).mapError Error.sql
      | _ => throw .outside
    if let some o := resolve s t then return o
    unless closed s "pg_largeobject" (toString oid) do throw .outside
    throw (.sql "42704")
  | _ => legacyLookup s t

def largeTargetError : OwnerTarget → Option String
  | .largeObject oid => if oid ≥ 4294967296 then some "22003" else none
  | .writtenLargeObject token =>
    match largeObjectOidValue token with | .error code => some code | .ok _ => none
  | _ => none

/-- CURRENT_USER, CURRENT_ROLE and SESSION_USER always resolve. For a
named recipient the role lookup can fail before parsing the large OID. -/
def oidError (c : AlterOwner) : Option String :=
  match c.recipient with
  | .named _ | .publicRole => none
  | _ => largeTargetError c.target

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
  if let some code := largeTargetError c.target then throw (.sql code)
  let o ← resolveOwner s c.target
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

theorem noCertificate {s : State} {c : AlterOwner} {e : Error}
    (failed : applyOwner s c = .error e) : ¬ Nonempty (Certificate (some s) c) := by
  rintro ⟨cert⟩
  have eq : s = cert.before := Option.some.inj cert.supplied
  rw [eq,cert.written] at failed
  contradiction

/-- Even with a named recipient, an invalid large-object identifier
cannot yield an ownership transfer. The recipient lookup can fail first. -/
theorem excludesIdentifier {cmd : AlterOwner} (bad : largeTargetError cmd.target = some code) :
    ¬ Nonempty (Certificate snapshot cmd) := by
  rintro ⟨cert⟩
  have wrote := cert.written
  unfold applyOwner at wrote
  rw [bad] at wrote
  cases recipient : resolveRole cert.before cmd.recipient <;>
    cases actor : resolveRole cert.before .currentUser <;> rw [recipient, actor] at wrote <;> cases wrote

end SQLean.ObjectOwnerContract
