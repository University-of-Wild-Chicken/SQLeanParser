import SQLean.PrivilegeContract.Spec

namespace SQLean.OwnershipContract
open Advanced
open PrivilegeContract (Object ObjectId Entry)

def profileName := "sqlean-pg16-bulk-ownership-v0.1"

/-- Current-database ordinary schemas and standalone tables, plus shared databases and
tablespaces. clearRoles attests that the supplied projection covers all relevant
dependencies for those roles, including downstream dependencies of deleted objects.
inherited represents the effective PostgreSQL USAGE membership of currentUser. -/
structure State where
  database : Name
  currentUser : Name
  sessionUser : Name
  roles : List Name
  superuser : Bool
  inherited : List Name
  pinned : List Name
  clearRoles : List Name
  objects : List Object
  acl : List Entry
  deriving Repr, BEq, Inhabited

def registered (s : State) : Bool :=
  let namespaces := s.objects.filterMap fun o => if o.id.kind == .schema then some o.id.name else none
  let p : PrivilegeContract.State := ⟨s.database,s.currentUser,s.sessionUser,s.roles,namespaces,[],[],s.objects,s.acl⟩
  PrivilegeContract.wellFormed p && [s.inherited,s.pinned,s.clearRoles].all (fun ns => ns.Nodup && ns.all s.roles.contains) &&
    s.inherited.contains s.currentUser && s.objects.all (fun o => [.table,.schema,.database,.tablespace].contains o.id.kind)

def role (s : State) : SchemaRole → Option Name
  | .currentRole | .currentUser => some s.currentUser
  | .sessionUser => some s.sessionUser
  | .publicRole => none
  | .named n => if s.roles.contains n then some n else none

def authorized (s : State) (n : Name) := s.superuser || s.inherited.contains n

def shared (o : Object) := o.id.kind == .database || o.id.kind == .tablespace

def direct (owners : List Name) (o : Object) := !shared o && owners.contains o.owner

def contained (s : State) (owners : List Name) (o : Object) :=
  o.id.schema.any fun ns => s.objects.any fun parent =>
    parent.id.kind == .schema && parent.id.name == ns && direct owners parent

def objectFor (s : State) (e : Entry) := s.objects.find? (fun o => o.id == e.object)

/-- REASSIGN substitutes both sides of an ACL only on objects that change owner.
When two grants merge, either preexisting grant option survives. -/
def transferEntry (s : State) (owners : List Name) (recipient : Name) (e : Entry) : Entry := Id.run do
  let some o := objectFor s e | return e
  unless owners.contains o.owner do return e
  return {e with grantor := if e.grantor == o.owner then recipient else e.grantor
                 grantee := if e.grantee == some o.owner then some recipient else e.grantee}

def mergeEntry (prior : List Entry) (grant : Entry) : List Entry :=
  if prior.any (PrivilegeContract.sameSlot grant) then prior.map fun e =>
    if PrivilegeContract.sameSlot grant e then {e with grantable := e.grantable || grant.grantable} else e
  else prior ++ [grant]

def transfer (s : State) (owners : List Name) (recipient : Name) : State :=
  {s with objects := s.objects.map fun o => if owners.contains o.owner then {o with owner := recipient} else o
          acl := (s.acl.map (transferEntry s owners recipient)).foldl mergeEntry []}

def deleted (s : State) (owners : List Name) (cascade : Bool) (o : Object) :=
  direct owners o || (cascade && contained s owners o)

def revoked (owners : List Name) (o : Object) (e : Entry) :=
  e.grantee.any (fun r => r != o.owner && owners.contains r)

def remove (s : State) (owners : List Name) (cascade : Bool) : State :=
  {s with objects := s.objects.filter (fun o => !deleted s owners cascade o)
          acl := s.acl.filter fun e => (objectFor s e).any fun o => !deleted s owners cascade o && !revoked owners o e}

/-- A non-superuser can transfer standalone tables through PostgreSQL's recursive
table-owner path. Other object classes have specific additional authorization rules. -/
def canTransfer (s : State) (owners : List Name) (recipient : Name) :=
  s.superuser || s.objects.all fun o => !owners.contains o.owner || o.owner == recipient || o.id.kind == .table

/-- For retained objects with an affected grant, require owner-authorized revocation
and owner-issued ACLs. A grant chain can lose further grants through cascading revoke. -/
def canRevoke (s : State) (owners : List Name) (cascade : Bool) :=
  s.objects.all fun o => deleted s owners cascade o ||
    !(s.acl.any fun e => e.object == o.id && (revoked owners o e || (owners.contains e.grantor && e.grantor != o.owner))) ||
    (authorized s o.owner && s.acl.all (fun e => e.object != o.id || e.grantor == o.owner))

inductive Transition (s : State) (sources : List Name) : OwnedEdit → State → Prop where
  | reassign (target : role s spec = some fresh) (permission : authorized s fresh = true)
      (classRules : canTransfer s sources fresh = true) :
      Transition s sources (.reassign spec) (transfer s sources fresh)
  | drop (restriction : cascade = true ∨ ∀ o ∈ s.objects, contained s sources o = true → direct sources o = true)
      (aclRules : canRevoke s sources cascade = true) :
      Transition s sources (.drop cascade) (remove s sources cascade)

structure Valid (s : State) (cmd : OwnedCommand) (after : State) : Prop where
  input : registered s = true
  sources : ∃ roles, cmd.sources.mapM (role s) = some roles ∧ roles ≠ [] ∧
    roles.all (authorized s) = true ∧ roles.all (fun n => !s.pinned.contains n) = true ∧
    roles.all s.clearRoles.contains = true ∧ Transition s roles cmd.edit after
  output : registered after = true

structure Certificate (state : Option State) (cmd : OwnedCommand) where
  before : State
  supplied : state = some before
  after : State
  valid : Valid before cmd after

end SQLean.OwnershipContract
