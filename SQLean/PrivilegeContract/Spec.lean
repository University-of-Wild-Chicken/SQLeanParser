import SQLean.SelectContract.Spec

/-! PostgreSQL object and column ACL transitions for direct owner grants.
The snapshot records effective namespace visibility and every expanded ACL
entry. PostgreSQL treats PUBLIC as the role-independent grantee. -/
namespace SQLean.PrivilegeContract
open Advanced SelectContract

def profileName := "sqlean-pg16-object-privileges-v0.1"

structure ObjectId where
  kind : PrivilegeObjectKind
  name : Name
  schema : Option Name := none
  deriving Repr, BEq, DecidableEq, Inhabited

structure Object where
  id : ObjectId
  owner : Name
  columns : List Name := []
  deriving Repr, BEq, DecidableEq, Inhabited

structure Entry where
  object : ObjectId
  column : Option Name
  privilege : Name
  grantee : Option Name
  grantor : Name
  grantable : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure State where
  database : Name
  currentUser : Name
  sessionUser : Name
  roles : List Name
  namespaces : List Name
  searchPath : List Name
  usableSchemas : List Name
  objects : List Object
  acl : List Entry
  deriving Repr, BEq, Inhabited

def mask : PrivilegeObjectKind → List Name
  | .table => ["select","insert","update","delete","truncate","references","trigger"]
  | .sequence => ["usage","select","update"]
  | .database => ["create","connect","temporary"]
  | .schema => ["usage","create"]
  | .language | .typeName | .domain | .foreignServer | .foreignWrapper => ["usage"]
  | .tablespace => ["create"]

def columnMask : List Name := ["select","insert","update","references"]

def namespaced : PrivilegeObjectKind → Bool
  | .table | .sequence | .typeName | .domain => true
  | _ => false

def nameOK (n : Name) : Bool := !n.isEmpty && !n.toList.contains '\u0000' && n.utf8ByteSize < 64

def sameSlot (a b : Entry) : Bool :=
  a.object == b.object && a.column == b.column && a.privilege == b.privilege && a.grantee == b.grantee && a.grantor == b.grantor

def wellFormed (s : State) : Bool :=
  nameOK s.database && s.roles.Nodup && s.roles.all nameOK && !s.roles.contains "public" &&
    s.roles.contains s.currentUser && s.roles.contains s.sessionUser && s.namespaces.Nodup &&
    s.namespaces.all nameOK && s.searchPath.Nodup && s.searchPath.all s.usableSchemas.contains &&
    s.usableSchemas.all s.namespaces.contains && (s.objects.map Object.id).Nodup &&
    s.objects.all (fun o => nameOK o.id.name && o.id.schema.isSome == namespaced o.id.kind &&
      o.id.schema.all s.namespaces.contains && s.roles.contains o.owner &&
      (o.id.kind == .table || o.columns.isEmpty) && o.columns.Nodup && o.columns.all nameOK) &&
    s.acl.all (fun a => s.roles.contains a.grantor && a.grantee.all s.roles.contains && (!a.grantable || a.grantee.isSome) &&
      s.objects.any (fun o => o.id == a.object && (mask o.id.kind).contains a.privilege &&
        a.column.all (fun n => o.columns.contains n && columnMask.contains a.privilege))) &&
    (s.acl.map fun a => (a.object,a.column,a.privilege,a.grantee,a.grantor)).Nodup

def grantee (s : State) : SchemaRole → Option (Option Name)
  | .publicRole => some none
  | .currentUser | .currentRole => some (some s.currentUser)
  | .sessionUser => some (some s.sessionUser)
  | .named n => if s.roles.contains n then some (some n) else none

/-- Check a relation's identity before its requested kind. A sequence in an
earlier schema can shadow a table of the same name (and conversely). -/
def resolve (s : State) (k : PrivilegeObjectKind) (r : ConstraintRef) : Option Object := do
  guard (r.database.all (· == s.database))
  let sameNamespace := fun (o : Object) => if k == .table || k == .sequence then [PrivilegeObjectKind.table,.sequence].contains o.id.kind
    else if k == .domain || k == .typeName then [PrivilegeObjectKind.typeName,.domain].contains o.id.kind else k == o.id.kind
  let matching := s.objects.filter (fun o => o.id.name == r.name && sameNamespace o)
  let schemas := if !namespaced k then [none] else if r.schema.isSome then [r.schema] else s.searchPath.map some
  guard (r.schema.all s.usableSchemas.contains)
  let ns ← schemas.find? (fun ns => matching.any (fun o => o.id.schema == ns))
  let [o] := matching.filter (fun o => o.id.schema == ns) | none
  guard (k == o.id.kind)
  return o

def targets (s : State) : PrivilegeTargets → Option (List Object)
  | .objects k refs => if refs.isEmpty then none else refs.mapM (resolve s k)
  | .inSchemas sequences schemas => do
    guard (!schemas.isEmpty && schemas.all s.usableSchemas.contains)
    let k := if sequences then PrivilegeObjectKind.sequence else .table
    return s.objects.filter (fun o => o.id.kind == k && o.id.schema.any schemas.contains)

def privileges (o : Object) : PrivilegeSelection → Option (List (Name × Option Name))
  | .all [] => some ((mask o.id.kind).map (fun p => (p,none)))
  | .all cols => do
    guard (o.id.kind == .table && cols.all o.columns.contains)
    return columnMask.flatMap (fun p => cols.map (fun n => (p,some n)))
  | .listed xs => do
    guard (!xs.isEmpty)
    return (← xs.mapM fun x => do
      let p := if x.name == "temp" then "temporary" else x.name
      guard ((mask o.id.kind).contains p)
      if x.columns.isEmpty then return [(p,none)]
      guard (o.id.kind == .table && columnMask.contains p && x.columns.all o.columns.contains)
      return x.columns.map (fun n => (p,some n))).flatten

def edits (s : State) (cmd : ObjectPrivileges) : Option (List Entry) := do
  let selected ← targets s cmd.targets
  if selected.isEmpty then
    -- PostgreSQL validates object-level privilege names even for an empty expansion.
    let k := match cmd.targets with
      | .inSchemas true _ => PrivilegeObjectKind.sequence
      | .inSchemas false _ => .table
      | .objects k _ => k
    let _ ← privileges ⟨⟨k, "", none⟩,"",[]⟩ cmd.privileges
  let recipients ← cmd.grantees.mapM (grantee s)
  guard (!recipients.isEmpty)
  return (← selected.mapM fun o => do
    let requests ← privileges o cmd.privileges
    return requests.flatMap (fun (p,c) => recipients.map (fun r => (⟨o.id,c,p,r,s.currentUser,false⟩ : Entry)))).flatten

/-- Owner-issued grants on the affected objects have no outgoing grant chains
when every stored entry was issued by that owner. REVOKE of a table privilege
also visits grants of that privilege on individual columns. -/
def affected (request stored : Entry) : Bool :=
  sameSlot request stored || (request.object.kind == .table && request.column.isNone &&
    stored.column.isSome && sameSlot {request with column := stored.column} stored)

def applyOne (edit : PrivilegeEdit) (acl : List Entry) (r : Entry) : List Entry :=
  match edit with
  | .grant option =>
    if acl.any (sameSlot r) then acl.map (fun a => if sameSlot r a then {a with grantable := a.grantable || option} else a)
    else acl ++ [{r with grantable := option}]
  | .revoke true _ => acl.map (fun a => if affected r a then {a with grantable := false} else a)
  | .revoke false _ => acl.filter (fun a => !affected r a)

structure Valid (before : State) (cmd : ObjectPrivileges) (after : State) : Prop where
  input : wellFormed before = true
  transition : ∃ objects changes,
    targets before cmd.targets = some objects ∧ edits before cmd = some changes ∧
    cmd.grantor.all (fun g => grantee before g == some (some before.currentUser)) = true ∧
    objects.all (fun o => o.owner == before.currentUser && before.acl.all (fun e => e.object != o.id || e.grantor == o.owner)) = true ∧
    changes.all (fun e => e.grantee != some before.currentUser && (!(cmd.edit == .grant true) || e.grantee.isSome)) = true ∧
    after = {before with acl := changes.foldl (applyOne cmd.edit) before.acl}
  output : wellFormed after = true

structure Certificate (state : Option State) (cmd : ObjectPrivileges) where
  before : State
  supplied : state = some before
  after : State
  valid : Valid before cmd after

end SQLean.PrivilegeContract
