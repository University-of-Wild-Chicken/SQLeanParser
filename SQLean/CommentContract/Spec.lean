import SQLean.DatabaseContract.Spec
namespace SQLean.CommentContract
open Advanced
def profileName := "sqlean-pg16-object-comment-v0.1"

inductive Class where
  | pgClass | pgNamespace | pgDatabase | pgTablespace | pgAuthid
  deriving Repr, BEq, DecidableEq, Inhabited

structure Attribute where
  name : Name
  number : Int
  deriving Repr, BEq, DecidableEq, Inhabited

structure Object where
  catalog : Class
  oid : Nat
  name : Name
  schema : Option Name
  owner : Option Name
  relkind : Option String
  columns : List Attribute
  deriving Repr, BEq, DecidableEq, Inhabited

structure Address where
  catalog : Class
  oid : Nat
  subId : Int
  deriving Repr, BEq, DecidableEq, Inhabited

structure Description where
  address : Address
  text : String
  deriving Repr, BEq, DecidableEq, Inhabited

structure State where
  database : Name
  actor : Name
  searchPath : List Name
  usableSchemas : List Name
  closedNames : List Name
  objects : List Object
  comments : List Description
  deriving Repr, BEq, DecidableEq, Inhabited

def classOf : CommentKind → Class
  | .database => .pgDatabase | .tablespace => .pgTablespace | .role => .pgAuthid | .schema => .pgNamespace
  | _ => .pgClass

def classShared : Class → Bool
  | .pgDatabase | .pgTablespace | .pgAuthid => true | _ => false

def correctKind (k : CommentKind) (obj : Object) := obj.catalog == classOf k &&
  match k with
  | .table => ["r","p"].contains (obj.relkind.getD "") | .index => ["i","I"].contains (obj.relkind.getD "")
  | .view => obj.relkind == some "v" | .materializedView => obj.relkind == some "m"
  | .foreignTable => obj.relkind == some "f" | .sequence => obj.relkind == some "S"
  | .column => ["r","p","v","m","f","c"].contains (obj.relkind.getD "")
  | _ => true

def recordOK (ctx : RoleContract.State) (obj : Object) := Id.run do
  let isRel := obj.catalog == .pgClass
  return 0 < obj.oid && obj.oid < 4294967296 && SchemaContract.catalogName obj.name && obj.schema.isSome == isRel &&
    obj.schema.all (fun ns => ctx.schema.namespaces.any (·.name == ns)) && obj.relkind.isSome == isRel &&
    obj.relkind.all (fun k => ["r","p","v","m","f","c","i","I","S","t"].contains k) &&
    (obj.catalog == .pgAuthid || obj.owner.isSome) && obj.owner.all ctx.schema.roles.contains &&
    (obj.catalog != .pgAuthid || (ctx.schema.roles.contains obj.name && obj.owner.isNone)) &&
    (obj.catalog != .pgNamespace || ctx.schema.namespaces.any (fun n => n.name == obj.name && some n.owner == obj.owner)) &&
    (isRel || obj.columns.isEmpty) && (obj.columns.map (·.name)).Nodup && (obj.columns.map (·.number)).Nodup &&
    obj.columns.all (fun c => SchemaContract.catalogName c.name && c.number != 0 && -6 ≤ c.number && c.number ≤ 1600)

def State.legal (s : State) (roles : RoleContract.State) := Id.run do
  let globals := fun cl n => s.objects.any (fun o => o.catalog == cl && o.name == n)
  return roles.wellFormed && s.actor == roles.schema.currentUser && SchemaContract.catalogName s.database &&
    s.searchPath.Nodup && s.usableSchemas.Nodup && s.searchPath.all s.usableSchemas.contains &&
    s.usableSchemas.all (fun n => roles.schema.namespaces.any (·.name == n)) && s.closedNames.Nodup &&
    s.closedNames.all SchemaContract.catalogName && (s.objects.map (fun o => (o.catalog,o.schema,o.name))).Nodup &&
    (s.objects.map (fun o => (o.catalog,o.oid))).Nodup && s.objects.all (recordOK roles) &&
    roles.schema.roles.all (fun n => !s.closedNames.contains n || globals .pgAuthid n) &&
    roles.schema.namespaces.all (fun ns => !s.closedNames.contains ns.name || globals .pgNamespace ns.name) &&
    roles.roles.settings.all (fun cfg => cfg.databaseInfo.all (·.current == s.database) &&
      cfg.databases.all (fun db => !s.closedNames.contains db || globals .pgDatabase db)) &&
    (s.comments.map (·.address)).Nodup && s.comments.all (fun c =>
      !c.text.isEmpty && !c.text.contains (Char.ofNat 0) && s.objects.any (fun o =>
        o.catalog == c.address.catalog && o.oid == c.address.oid &&
        (c.address.subId == 0 || (correctKind .column o && o.columns.any (·.number == c.address.subId)))))

structure Ref where
  name : Name
  schema : Option Name
  database : Option Name
  column : Option Name
  deriving Repr, BEq, DecidableEq

def split (cmd : CommentOn) : Option Ref := do
  let isCol := cmd.kind == .column
  let col ← if isCol then cmd.path.getLast?.map some else pure none
  let ids := if isCol then cmd.path.dropLast else cmd.path
  match ids with
  | [n] => return ⟨n,none,none,col⟩
  | [ns,n] => guard (classOf cmd.kind == .pgClass); return ⟨n,some ns,none,col⟩
  | [db,ns,n] => guard (classOf cmd.kind == .pgClass); return ⟨n,some ns,some db,col⟩
  | _ => none

def resolved (s : State) (k : CommentKind) (ref : Ref) : Option Object :=
  let cl := classOf k
  let path := if cl != .pgClass then [none] else if ref.schema.isSome then [ref.schema] else s.searchPath.map some
  path.findSome? fun ns => s.objects.find? (fun o => o.name == ref.name && o.catalog == cl && o.schema == ns)

def position (obj : Object) (col : Option Name) : Option Address :=
  match col with
  | none => some ⟨obj.catalog,obj.oid,0⟩
  | some n => (obj.columns.find? (·.name == n)).map (fun a => ⟨obj.catalog,obj.oid,a.number⟩)

def authorized (ctx : RoleContract.State) (actor : RoleContract.Entry) (obj : Object) : Option Bool := do
  if actor.flags.contains .superuser then return true
  if obj.catalog == .pgAuthid then
    let target ← ctx.lookup obj.name
    return !target.flags.contains .superuser && actor.flags.contains .createrole && target.admin
  let owner ← obj.owner
  if actor.name == owner then return true
  let g ← ctx.roles.memberships
  return (g.closure actor.name (·.inheritRole)).contains owner

def replace (s : State) (addr : Address) (value : Option String) : State :=
  let rows := match value.filter (fun (t : String) => !t.isEmpty) with
    | none => s.comments.filter (·.address != addr)
    | some t => if s.comments.any (·.address == addr) then
        s.comments.map (fun row => if row.address == addr then {row with text := t} else row)
      else s.comments ++ [⟨addr,t⟩]
  {s with comments := rows}

inductive Transition (s : State) (ctx : RoleContract.State) (actor : RoleContract.Entry) (cmd : CommentOn) :
    Option Address → State → Prop where
  | write (parsed : split cmd = some ref) (closed : ref.name ∈ s.closedNames)
      (db : ref.database.all (· == s.database) = true) (access : ref.schema.all s.usableSchemas.contains = true)
      (obj : resolved s cmd.kind ref = some target) (kind : correctKind cmd.kind target = true)
      (bound : position target ref.column = some address) (permission : authorized ctx actor target = some true)
      (content : cmd.text.all (fun v => !v.contains (Char.ofNat 0)) = true) :
      Transition s ctx actor cmd (some address) (replace s address cmd.text)
  | missingDatabase (onlyDatabase : cmd.kind = .database) (parsed : split cmd = some ref)
      (closed : ref.name ∈ s.closedNames) (absent : resolved s cmd.kind ref = none) :
      Transition s ctx actor cmd none s

structure Certificate (schema : Option SchemaContract.Context) (roles : Option RoleContract.Catalog) (state : Option State) (cmd : CommentOn) where
  ctx : RoleContract.State
  schemaSupplied : schema = some ctx.schema
  rolesSupplied : roles = some ctx.roles
  before : State
  supplied : state = some before
  input : before.legal ctx = true
  actor : RoleContract.Entry
  bound : ctx.lookup before.actor = some actor
  address : Option Address
  after : State
  transition : Transition before ctx actor cmd address after
  output : after.legal ctx = true

theorem noAddress {cmd : CommentOn} {schema roles inventory} (failed : split cmd = none) :
    ¬ Nonempty (Certificate schema roles inventory cmd) := by
  rintro ⟨⟨_,_,_,_,_,_,_,_,_,_,step,_⟩⟩
  cases step with
  | write parsed _ _ _ _ _ _ _ _ => rw [failed] at parsed; contradiction
  | missingDatabase _ parsed _ _ => rw [failed] at parsed; contradiction

end SQLean.CommentContract
