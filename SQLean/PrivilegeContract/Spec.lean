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

def systemAttributes := ["tableoid","cmax","xmax","cmin","xmin","ctid"]
def sequenceAttributes := systemAttributes ++ ["last_value","log_cnt","is_called"]

def wellFormed (s : State) : Bool :=
  nameOK s.database && s.roles.Nodup && s.roles.all nameOK && !s.roles.contains "public" &&
    s.roles.contains s.currentUser && s.roles.contains s.sessionUser && s.namespaces.Nodup &&
    s.namespaces.all nameOK && s.searchPath.Nodup && s.searchPath.all s.usableSchemas.contains &&
    s.usableSchemas.all s.namespaces.contains && (s.objects.map Object.id).Nodup &&
    s.objects.all (fun o => nameOK o.id.name && o.id.schema.isSome == namespaced o.id.kind &&
      o.id.schema.all s.namespaces.contains && s.roles.contains o.owner &&
      (o.id.kind == .table || (o.id.kind == .sequence && o.columns.all sequenceAttributes.contains) ||
        o.columns.isEmpty) && o.columns.Nodup && o.columns.all nameOK) &&
    s.acl.all (fun a => s.roles.contains a.grantor && a.grantee.all s.roles.contains && (!a.grantable || a.grantee.isSome) &&
      s.objects.any (fun o => o.id == a.object && (mask o.id.kind).contains a.privilege &&
        a.column.all (fun n => o.columns.contains n &&
          (if o.id.kind == .sequence then a.privilege == "select" else columnMask.contains a.privilege)))) &&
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

/-- GRANT and REVOKE use the resolved object's ACL mask. TABLE accepts
sequences and TYPE accepts domains. Other callers of resolve (including
policy and statistics checks) still require an exact kind match. -/
def grantTarget (s : State) (k : PrivilegeObjectKind) (r : ConstraintRef) : Option Object :=
  resolve s k r <|> match k with
    | .table => resolve s .sequence r
    | .typeName => resolve s .domain r
    | _ => none

def targets (s : State) : PrivilegeTargets → Option (List Object)
  | .objects k refs => if refs.isEmpty then none else refs.mapM (grantTarget s k)
  | .inSchemas sequences schemas => do
    guard (!schemas.isEmpty && schemas.all s.usableSchemas.contains)
    let k := if sequences then PrivilegeObjectKind.sequence else .table
    return s.objects.filter (fun o => o.id.kind == k && o.id.schema.any schemas.contains)

/-- PostgreSQL accepts column grants on a sequence through the TABLE
spelling. ALL (col) then denotes SELECT alone. Explicit ON SEQUENCE
with a column list is still rejected by the command-level mask. -/
def attributeMask (o : Object) : List Name :=
  match o.id.kind with
  | .table => columnMask
  | .sequence => ["select"]
  | _ => []

def privileges (o : Object) : PrivilegeSelection → Option (List (Name × Option Name))
  | .all [] => some ((mask o.id.kind).map (fun p => (p,none)))
  | .all cols => do
    guard (!(attributeMask o).isEmpty && cols.all o.columns.contains)
    return (attributeMask o).flatMap (fun p => cols.map (fun n => (p,some n)))
  | .listed xs => do
    guard (!xs.isEmpty)
    return (← xs.mapM fun x => do
      let p := if x.name == "temp" then "temporary" else x.name
      guard ((mask o.id.kind).contains p)
      if x.columns.isEmpty then return [(p,none)]
      guard ((attributeMask o).contains p && x.columns.all o.columns.contains)
      return x.columns.map (fun n => (p,some n))).flatten

def targetKind : PrivilegeTargets → PrivilegeObjectKind
  | .objects k _ => k
  | .inSchemas seq _ => if seq then .sequence else .table

/-- PostgreSQL checks the object-level mask after resolving all targets and
grantees. TABLE accepts the sequence mask, and legacy RULE contributes no
rights. Column-specific table privileges are processed per relation and
can be skipped entirely by an empty schema expansion. -/
def maskError (cmd : ObjectPrivileges) : Option String :=
  let k := targetKind cmd.targets
  let columnError := if k == .table then none else some "0LP01"
  match cmd.privileges with
  | .all cols => if cols.isEmpty then none else columnError
  | .listed rights => rights.findSome? fun right =>
    if !right.columns.isEmpty then columnError
    else
      let p := if right.name == "temp" then "temporary" else right.name
      if p == "rule" || (mask k).contains p || (k == .table && (mask .sequence).contains p) then none
      else if ["select","insert","update","delete","truncate","references","trigger","execute",
          "usage","create","temporary","connect","set","alter system"].contains p then some "0LP01"
      else some "42601"

def edits (s : State) (cmd : ObjectPrivileges) : Option (List Entry) := do
  let selected ← targets s cmd.targets
  if selected.isEmpty then
    -- PostgreSQL validates object-level privilege names even for an empty expansion.
    let k := targetKind cmd.targets
    let _ ← privileges ⟨⟨k, "", none⟩,"",[]⟩ cmd.privileges
  let recipients ← cmd.grantees.mapM (grantee s)
  guard (!recipients.isEmpty)
  return (← selected.mapM fun o => do
    let requests ← privileges o cmd.privileges
    return requests.flatMap (fun (p,c) => recipients.map (fun r => (⟨o.id,c,p,r,s.currentUser,false⟩ : Entry)))).flatten

/-- Owner-issued grants on the affected objects have no outgoing grant chains
when every stored entry was issued by that owner. REVOKE of a table or sequence privilege
also visits grants of that privilege on individual columns. -/
def affected (request stored : Entry) : Bool :=
  sameSlot request stored || ((request.object.kind == .table || request.object.kind == .sequence) &&
    request.column.isNone &&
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
  maskOK : maskError cmd = none
  transition : ∃ objects changes,
    targets before cmd.targets = some objects ∧ edits before cmd = some changes ∧
    cmd.grantor.all (fun g => grantee before g == some (some before.currentUser)) = true ∧
    objects.all (fun o => o.owner == before.currentUser && before.acl.all (fun e => e.object != o.id || e.grantor == o.owner)) = true ∧
    changes.all (fun e => !(cmd.edit == .grant true) || e.grantee.isSome) = true ∧
    after = {before with acl := changes.foldl (applyOne cmd.edit) before.acl}
  output : wellFormed after = true

structure Certificate (state : Option State) (cmd : ObjectPrivileges) where
  before : State
  supplied : state = some before
  after : State
  valid : Valid before cmd after

theorem mask_excludes_certificate (bad : maskError cmd = some issue)
    (cert : Certificate before cmd) : False := by
  rw [cert.valid.maskOK] at bad
  contradiction

/-- Both table-like objects share a lookup, as do base types and domains.
A missing entry can witness an error only under a closed name. -/
def catalogOf : PrivilegeObjectKind → String
  | .table | .sequence => "pg_class"
  | .typeName | .domain => "pg_type"
  | .schema => "pg_namespace"
  | .database => "pg_database"
  | .language => "pg_language"
  | .tablespace => "pg_tablespace"
  | .foreignServer => "pg_foreign_server"
  | .foreignWrapper => "pg_foreign_data_wrapper"

abbrev ClosedNames := List (String × Name)

private def missingName (s : State) (closed : ClosedNames) (k : PrivilegeObjectKind)
    (r : ConstraintRef) : Option String := do
  let catalog := catalogOf k
  guard (closed.contains (catalog,r.name) && nameOK r.name)
  guard (r.database.all (· == s.database) &&
    r.schema.all (fun n => namespaced k && n != "pg_temp" && s.usableSchemas.contains n))
  let scopes := match r.schema with
    | some n => [some n]
    | none => if namespaced k then s.searchPath.map some else [none]
  guard (!s.objects.any (fun o => o.id.name == r.name && scopes.contains o.id.schema &&
    (catalogOf o.id.kind == catalog || (catalog == "pg_type" && catalogOf o.id.kind == "pg_class"))))
  match k with
  | .schema =>
    guard (r.name != "pg_temp" && !s.namespaces.contains r.name)
    return "3F000"
  | .database =>
    guard (r.name != s.database)
    return "3D000"
  | .table | .sequence => return "42P01"
  | _ => return "42704"

/-- Resolve targets left to right before checking recipients or privilege
selection. An earlier unregistered name cannot be skipped. A closed name
covers every entry in its namespace, including shadowing objects outside
the direct-owner fragment. -/
def firstMissing (s : State) (closed : ClosedNames) (cmd : ObjectPrivileges) : Option String := do
  guard (targets s cmd.targets).isNone
  guard (wellFormed s && closed.Nodup &&
    closed.all (fun (catalog,n) => !catalog.isEmpty && nameOK n))
  guard (cmd.grantor.all (fun g => grantee s g == some (some s.currentUser)))
  match cmd.targets with
  | .objects k refs =>
    let r ← refs.find? (fun ref => (grantTarget s k ref).isNone)
    if let some ns := r.schema then
      if r.database.all (· == s.database) && !s.namespaces.contains ns then
        return ← missingName s closed .schema {name := ns}
    missingName s closed k r
  | .inSchemas _ schemas =>
    let n ← schemas.find? (fun n => !s.usableSchemas.contains n)
    missingName s closed .schema {name := n}

theorem missing_excludes_certificate (closed : ClosedNames)
    (err : firstMissing s closed cmd = some code) (cert : Certificate (some s) cmd) : False := by
  have eq := Option.some.inj cert.supplied
  rcases cert.valid.transition with ⟨objects,_,resolved,_⟩
  have bound : targets s cmd.targets = some objects := by rw [eq]; exact resolved
  unfold firstMissing at err
  rw [bound] at err
  change (none : Option String) = some code at err
  contradiction

/-- The owner's implicit grant options are not ACL entries. Even a
cascading revocation of the owner's explicit rights preserves every
direct grant to another recipient. Delegated chains are excluded by
the ownership hypothesis of Valid. -/
theorem owner_revoke_preserves (owner : Name) (commands : List Entry) (stored : Entry)
    (other : stored.grantee ≠ some owner) (cascade : Bool)
    (self : ∀ request ∈ commands, request.grantee = some owner)
    (acl : List Entry) (prior : stored ∈ acl) :
    stored ∈ commands.foldl (applyOne (.revoke false cascade)) acl := by
  induction commands generalizing acl with
  | nil => exact prior
  | cons request rest ih =>
    have h := self request (by simp)
    have unrelated : affected request stored = false := by
      simp [affected,sameSlot,h,Ne.symm other]
    apply ih (fun x hx => self x (List.mem_cons_of_mem _ hx))
    simp [applyOne,prior,unrelated]

end SQLean.PrivilegeContract
