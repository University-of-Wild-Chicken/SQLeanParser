import SQLean.InitialCatalog.Roles
import SQLean.RoleContract.Checker

/-! A conditional GRANT or REVOKE gives a concrete role graph transition.
The start graph is the stock cluster, the required user roles and just the
issuer and grant rows in the contract. Full snapshots still go through
RoleContract.check with the caller's actor and graph. -/
namespace SQLean.RoleContract.MembershipActions
open Advanced
open Lean (Json toJson)

def conditions := [
  "Use the PostgreSQL 16.15 bootstrap session sqlean_test with stock roles, memberships and database privileges. The listed user roles are distinct, created with default attributes and no other privileges.",
  "Require the displayed prior grants in addition to stock memberships. No other membership edges may touch the projected roles. The result updates the indicated pg_auth_members rows.",
  "The command is standalone. Check other sessions, role changes, hooks, execution and commit independently."]

structure Request where
  roles : List Name
  members : List Name
  issuer : Name
  revoke : Bool

def bootstrap := InitialCatalog.roleState.roles.bootstrap

private def explicitName : SchemaRole → Option Name
  | .named n => some n
  | _ => none

private def batch? : RoleDDL → Option (List Name × List SchemaRole × Option SchemaRole × MembershipEdit)
  | ⟨.role,.membership m⟩ => some ([m.role],[m.member],m.grantor,m.edit)
  | ⟨.role,.membershipList m⟩ => do
    guard (m.targets.all (·.columns.isEmpty))
    return (m.targets.map (·.name),m.members,m.grantor,← m.options.resolve)
  | ⟨.group,.groupMembers (.named role) add members⟩ =>
    some ([role],members,none,if add then .grant [] else .revoke none false)
  | _ => none

def request? (cmd : RoleDDL) : Option Request := do
  let (roles,refs,grantor,edit) ← batch? cmd
  let members ← refs.mapM explicitName
  let who ← match grantor with
    | some (.named n) => some n
    | some .publicRole => none
    | _ => some bootstrap
  guard (!roles.isEmpty && !members.isEmpty && roles.length * members.length ≤ 256)
  guard (roles.Nodup && members.Nodup && !members.any roles.contains)
  guard ((roles ++ members).all fun n => n != bootstrap && membershipParticipant n)
  -- An issuer with independent ADMIN can grant itself a non-ADMIN
  -- membership. The concrete checker verifies the chain for each edge.
  -- A revoke seed must be able to grant the original ADMIN edge first.
  let revoke := edit matches .revoke ..
  guard (who == bootstrap || (ordinary who && !roles.contains who && !(revoke && members.contains who)))
  return ⟨roles,members,who,revoke⟩

def Request.required (p : Request) : List Name :=
  ((p.roles ++ p.members ++ [p.issuer]).filter fun n => !InitialCatalog.roleNames.contains n).eraseDups

def Request.grants (p : Request) : List Membership :=
  let authority := if p.issuer == bootstrap then [] else
    p.roles.map fun r => Membership.mk r p.issuer bootstrap true true true
  authority ++ if p.revoke then p.roles.flatMap fun r =>
    p.members.map fun m => Membership.mk r m p.issuer true true true
  else []

def Request.seed (p : Request) : State :=
  let s := p.required.foldl (fun s n => created s (createdEntry .role n [])) InitialCatalog.roleState
  match s.lookup bootstrap, s.roles.memberships with
  | some a,some g => projected s a {g with edges := g.edges ++ p.grants}
  | _,_ => s

/-- Project a larger roster to the actors and edges relevant to the
transaction. A cross-boundary edge is retained so it cannot pass as absent.
Non-membership attributes not inspected by the checker use the seed defaults. -/
def Request.slice (p : Request) (s : State) : Option State := do
  let b := p.seed
  guard (s.schema.currentUser == bootstrap && s.schema.sessionUser == bootstrap &&
    s.roles.bootstrap == bootstrap && s.wellFormed)
  guard (b.roles.entries.all fun e => (s.lookup e.name).isSome)
  let entries := b.roles.entries.map fun e =>
    {e with flags := ((s.lookup e.name).getD e).flags}
  let g ← s.roles.memberships
  let actor ← s.lookup bootstrap
  let names := b.schema.roles
  let edges := g.edges.filter fun e =>
    names.contains e.role || names.contains e.member || p.required.contains e.grantor
  let graph := {g with edges, objectClear := g.objectClear.filter names.contains}
  return projected {b with roles := {b.roles with entries}} actor graph

structure Checked (cmd : RoleDDL) where
  plan : Request
  source : request? cmd = some plan
  concrete : RoleContract.Certificate (some plan.seed.schema) (some plan.seed.roles) cmd
  reachable : plan.slice plan.seed = some plan.seed
  output : MembershipGraph
  graph : concrete.output.roles.memberships = some output

theorem Checked.before (c : Checked cmd) : c.concrete.before = c.plan.seed := by
  have schema := Option.some.inj c.concrete.schemasDeclared
  have roles := Option.some.inj c.concrete.rolesDeclared
  change State.mk c.concrete.before.schema c.concrete.before.roles = _
  rw [← schema,← roles]

/-- The same projected judgment holds in a larger matching roster.
The conclusion concerns the projection, never the unobserved entries. -/
theorem Checked.transfer (c : Checked cmd) (same : c.plan.slice s = some c.plan.seed) :
    ∃ active, c.plan.slice s = some active ∧ active.wellFormed = true ∧
      active.lookup active.schema.currentUser = some c.concrete.actor ∧
      Transition active c.concrete.actor cmd c.concrete.output ∧
      c.concrete.output.wellFormed = true :=
  ⟨c.concrete.before, by rw [c.before]; exact same, c.concrete.validInput,c.concrete.actorBound,
    c.concrete.transition,c.concrete.validOutput⟩

theorem Checked.excludesMissing (c : Checked cmd)
    (used : e ∈ c.plan.seed.roles.entries) (missing : s.lookup e.name = none) :
    c.plan.slice s ≠ some c.plan.seed := by
  have absent : c.plan.seed.roles.entries.all (fun r => (s.lookup r.name).isSome) = false := by
    apply Bool.eq_false_iff.mpr
    intro all
    have found := List.all_eq_true.mp all e used
    simp [missing] at found
  simp [Request.slice,absent,guard]
  split <;> exact nofun

def check? (cmd : RoleDDL) : Option (Checked cmd) := do
  match h : request? cmd with
  | none => none
  | some plan =>
    let c ← (RoleContract.check (some plan.seed.schema) (some plan.seed.roles) cmd).toOption
    if ok : plan.slice plan.seed = some plan.seed then
      match graph : c.output.roles.memberships with
      | some g => return ⟨plan,h,c,ok,g,graph⟩
      | none => none
    else none

/-- The special implicit role cannot be either endpoint of an explicit
membership. This excludes success without claiming the first SQLSTATE. -/
def exclude? : (cmd : RoleDDL) → Option (PLift (∀ s a out, ¬ Transition s a cmd out))
  | ⟨.role,.membership m⟩ =>
    if bad : m.role = "pg_database_owner" then
      some ⟨by
        intro s a out step
        cases step with
        | membership h =>
          have f := h.eligibleTarget
          rw [bad] at f
          exact (by simp [membershipParticipant,ordinary] : membershipParticipant "pg_database_owner" ≠ true) f⟩
    else if bad : m.member = .named "pg_database_owner" then
      some ⟨by
        intro s a out step
        cases step with
        | membership h =>
          have key := h.memberBound
          rw [bad,targetName] at key
          have f := h.eligibleMember
          rw [← Option.some.inj key] at f
          exact (by simp [membershipParticipant,ordinary] : membershipParticipant "pg_database_owner" ≠ true) f⟩
    else none
  | _ => none

private def edgeJson (e : Membership) := Json.mkObj [
  ("role",toJson e.role),("member",toJson e.member),("grantor",toJson e.grantor),
  ("admin",toJson e.admin),("inherit",toJson e.inheritRole),("set",toJson e.setRole)]

def Checked.json (c : Checked cmd) : Json :=
  let before := (c.plan.seed.roles.memberships.map (·.edges)).getD []
  let removed := before.filter fun e => !c.output.edges.contains e
  let added := c.output.edges.filter fun e => !before.contains e
  Json.mkObj [("kind","membership"),("bootstrap",toJson bootstrap),("roles",toJson c.plan.required),
    ("issuer",toJson c.plan.issuer),("requiredGrants",toJson (c.plan.grants.map edgeJson)),
    ("remove",toJson (removed.map edgeJson)),("insert",toJson (added.map edgeJson))]

end SQLean.RoleContract.MembershipActions
