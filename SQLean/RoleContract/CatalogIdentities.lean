import SQLean.RoleContract.SessionAccess
import SQLean.ForeignContract.Checker
import SQLean.OwnershipContract.Json
import SQLean.RelationAlterContract.Json

/-! Three existing catalogs identify the session and current user, the
current user's superuser bit and all role names. They do not identify
other superusers, memberships, or effective CREATE ROLE privileges. -/
namespace SQLean.RoleContract.CatalogIdentities
open Advanced OwnerActions Prerequisites

structure Identities where
  actor : Name
  session : Name
  roles : List Name
  superuser : Bool

/-- Only role names and identities are read by the prerequisite plan.
The other schema fields are arbitrary, as shown by 'refines'. -/
def Identities.names (x : Identities) : SchemaContract.Context :=
  ⟨x.roles,x.session,x.actor,false,[],[]⟩

def Identities.facts (x : Identities) : Session.Facts :=
  ⟨x.actor,x.session,[(x.actor,x.superuser)],false⟩

def inventory? (source : String) : Option Identities := do
  let fields ← ((Lean.Json.parse source).bind Lean.Json.getObj?).toOption
  guard (fields.get? "tables" == some (.arr #[]) &&
    (fields.get? "rawModeVariables").all (· == Lean.Json.arr #[]))
  let [key] := (fields.toList.map Prod.fst).filter fun k => k != "tables" && k != "rawModeVariables"
    | none
  match key with
  | "foreignState" =>
    let some s ← (ForeignContract.decode source).toOption | none
    guard (ForeignContract.wellFormed s)
    return ⟨s.actor,s.sessionUser,s.roles,s.superuser⟩
  | "ownershipState" =>
    let some s ← (OwnershipContract.decode source).toOption | none
    guard (OwnershipContract.registered s)
    return ⟨s.currentUser,s.sessionUser,s.roles,s.superuser⟩
  | "relationAlterState" =>
    let some s ← (RelationAlterContract.decode source).toOption | none
    guard (RelationAlterContract.legal s && SchemaContract.catalogName s.database)
    let env ← (← s.relationships).environment
    return ⟨env.actor,env.sessionRole,env.roles,s.superuser⟩
  | _ => none

theorem refines {x : Identities} (agree : Session.Agrees x.facts s actor)
    (names : s.schema.roles = x.roles) :
    Extends ⟨some x.names,none⟩ ⟨some s.schema,some s.roles⟩ := by
  intro f b known
  have a : s.schema.currentUser = x.actor := agree.current
  have t : s.schema.sessionUser = x.session := agree.session
  cases f with
  | existsRole ref | self ref =>
    cases ref <;> simp [Fact.read,Input.role,Identities.names,a,t,names] at known ⊢ <;> exact known
  | superuser ref => cases ref <;> simp [Fact.read,Input.entry,Input.role] at known
  | canDrop => simp [Fact.read,Input.entry,Input.role] at known

abbrev Checked (x : Identities) (cmd : RoleDDL) :=
  SessionAccess.Checked x.names x.facts none cmd

/-- Empty declarations can succeed without observing the target's flag.
This includes a session user distinct from the current superuser. -/
def lookup? (x : Identities) (alias : RoleAlias) (ref : SchemaRole)
    (raw : roleAction ⟨alias,.declaration false ref []⟩ = none) :
    Option (Checked x ⟨alias,.declaration false ref []⟩) := do
  let ⟨n,target⟩ ← (x.facts.target ref).attach
  if ok : writtenReserved ref = false ∧ n ∈ x.roles ∧ (x.superuser = true ∨ n = x.actor) then
    return ⟨.update .unchanged,rfl,by
      intro s actor _ _ agree _ names populated _ _ _
      have bound : targetName s ref = some n := by
        cases ref <;> simp [targetName,Session.Facts.target,agree.current,agree.session] at target ⊢ <;>
          exact target
      have present : n ∈ s.schema.roles := names.symm ▸ ok.2.1
      obtain ⟨other,found⟩ := populated n present
      have allowed : actor.flags.contains .superuser || !other.flags.contains .superuser := by
        rcases ok.2.2 with high | self
        · obtain ⟨_,e,seen,bit⟩ := agree.known x.actor x.superuser (by simp [Identities.facts])
          have acting : s.lookup x.actor = some actor := agree.acting
          rw [acting] at seen
          cases seen
          rw [bit,high,Bool.true_or]
        · have acting : s.lookup n = some actor := self.symm ▸ agree.acting
          rw [acting] at found
          cases found
          simp
      refine .declaration raw ?_
      simp only [declarationStep,lookupStep,ok.1,bound,List.contains_iff_mem.mpr present,found,allowed,Effect.apply]
      rfl⟩
  none

def action? (x : Identities) : (cmd : RoleDDL) → roleAction cmd = none → Option (Checked x cmd)
  | ⟨alias,.declaration false ref []⟩,raw => lookup? x alias ref raw
  | cmd,raw => do
    if let some r := SessionAccess.check? x.names x.facts none cmd raw then return r
    let a ← SessionActions.check? (some x.names) x.facts cmd raw
    return ⟨a.val,a.property.1,by
      intro s actor cfg g agree wf same _ reg mem _
      exact a.property.2 s actor cfg g agree wf (by simp [same]) reg mem⟩

def named : SchemaRole → List Name
  | .named n => [n]
  | _ => []

def needed (role : Name) (member : SchemaRole) (grantor : Option SchemaRole) : List Name :=
  role :: (named member ++ grantor.toList.flatMap named)

theorem membership_requires (ok : MembershipValid s actor cmd g target member grantor)
    (key : n ∈ needed cmd.role cmd.member cmd.grantor)
    (absent : n ∉ s.schema.roles) (missing : s.lookup n = none) : False := by
  simp only [needed,List.mem_cons,List.mem_append] at key
  rcases key with same | recipient | written
  · have found := ok.targetBound
    grind
  · have known := ok.memberKnown
    have bound := ok.memberBound
    cases h : cmd.member <;> simp [named,h,targetName] at recipient bound
    grind
  · have known := ok.issuerExists
    have bound := ok.issuerBound
    cases h : cmd.grantor with
    | none => simp [h] at written
    | some ref =>
      cases ref <;> simp [named,h,issuer,targetName] at written bound
      grind

/-- Derive a necessary set without assuming successful lookup rules out
other errors. For lists only the first grant needs to be inspected. -/
def required : RoleEdit → List Name
  | .declaration false (.named n) [] | .alter (.named n) _
  | .groupMembers (.named n) .. => [n]
  | .membership m => needed m.role m.member m.grantor
  | .membershipList m =>
    match m.targets,m.members with
    | t :: _, r :: _ => needed t.name r m.grantor
    | _,_ => []
  | _ => []

theorem impossible {cmd : RoleDDL} (key : n ∈ required cmd.edit)
    (absent : n ∉ s.schema.roles) (missing : s.lookup n = none) :
    ¬ Transition s actor cmd out := by
  intro step
  cases step with
  | @declaration _ create ref attrs _ _ ok =>
    cases create <;> cases ref <;> cases attrs <;> simp [required] at key
    subst n
    simp [declarationStep,lookupStep,targetName,absent] at ok
    split at ok <;> contradiction
  | @alter _ ref _ _ _ _ bound known _ _ _ _ _ _ =>
    cases ref <;> simp [required] at key
    simp [targetName] at bound
    grind
  | @groupMembers ref _ _ _ _ _ _ bound members steps =>
    cases ref <;> simp [required] at key
    simp [targetName] at bound
    cases steps with
    | nil => contradiction
    | cons first _ =>
      have found := first.targetBound
      simp [groupCommand] at found
      grind
  | membership valid => exact membership_requires valid key absent missing
  | @membershipList _ m _ _ members targets steps =>
    generalize eq : m.targets = ts at steps targets
    cases steps with
    | nil => contradiction
    | cons group _ =>
      generalize hs : m.members = refs at group members
      cases group with
      | nil => contradiction
      | cons first _ =>
        simp [required,eq,hs] at key
        exact membership_requires first key absent missing
  | _ => simp [required] at key

/-- A prerequisite failure must be the first resolved failure, even if
a later name in a grant or revocation is also absent. -/
theorem first_refusal {x : Identities} (early : Contract ⟨some x.names,none⟩ cmd)
    (reject : early.residual = .reject code) (agree : Session.Agrees x.facts s actor)
    (names : s.schema.roles = x.roles) :
    (specialize ⟨some s.schema,some s.roles⟩ (plan cmd)).val = .reject code := by
  have result := early.judgment
  rw [reject] at result
  exact deterministic (specialize _ _).property (transfer (refines agree names) result .reject)

def refusal? (x : Identities) (cmd : RoleDDL) (prior : Contract ⟨some x.names,none⟩ cmd) :
    Option (Checked x cmd) := do
  let .reject code := prior.residual | none
  let ⟨n,key⟩ ← (required cmd.edit).attach.find? (fun name => !x.roles.contains name.val)
  if absent : n ∉ x.roles then
    return ⟨.reject code,rfl,by
      intro s actor cfg g agree wf same _ reg mem _ out
      have notIn : n ∉ s.schema.roles := same.symm ▸ absent
      let complete := SessionActions.complete (missing := none) agree wf (by simp) reg mem
      exact impossible key notIn (complete.absentEntry n notIn)⟩
  none

structure Certificate (source : String) (cmd : RoleDDL) where
  input : Identities
  supplied : inventory? source = some input
  prior : Contract ⟨some input.names,none⟩ cmd
  result : Checked input cmd

def check? (source : String) (cmd : RoleDDL) : Option (Certificate source cmd) := do
  let ⟨x,given⟩ ← (inventory? source).attach
  let prior ← Prerequisites.check? ⟨some x.names,none⟩ cmd
  match cmd.edit with
  | .settings _ => none
  | .declaration _ _ attrs => guard (!attrs.any (fun a => match a with | .password .. => true | _ => false))
  | _ => pure ()
  if let some act := action? x cmd prior.raw then return ⟨x,given,prior,act⟩
  return ⟨x,given,prior,← refusal? x cmd prior⟩

def conditions := [
  "The supplied inventory has complete role names and reports current user, session user and current superuser status in a writable standalone session.",
  "Use a consistent full role catalog with one entry per name, membership graph and settings for symbolic changes. Locks, hooks, concurrency and commit are external."]

end SQLean.RoleContract.CatalogIdentities
