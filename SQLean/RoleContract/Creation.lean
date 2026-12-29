import SQLean.RoleContract.Spec

/-! CREATE ROLE, USER and GROUP with Boolean options only. The formula
does not assume role name availability or manufacture a privileged actor.
It gives the entire role successor on each permitted completion. -/
namespace SQLean.RoleContract.Creation
open Advanced FlagCreation

structure Plan where
  alias : RoleAlias
  name : Name
  options : RoleOptions
  deriving Repr

def Plan.command (p : Plan) : RoleDDL := ⟨p.alias,.create p.name p.options⟩
def Plan.entry (p : Plan) := createdEntry p.alias p.name p.options

def Admissible (p : Plan) : Prop :=
  flagsUnique p.options ∧ attributeError (attributes p.options) = none ∧
  roleAction ⟨p.alias,.declaration true (.named p.name) (attributes p.options)⟩ = none

instance (p : Plan) : Decidable (Admissible p) := by
  unfold Admissible flagsUnique
  infer_instance

/-- The legacy transition stores the role flags only. A non-superuser
creator requires the membership graph and effective createrole_self_grant.
Their absence leaves the corresponding projection incomplete. -/
def effect (p : Plan) (s : State) (actor : Entry) : Option State :=
  if tracksRoleAttributes s then
    if authorized actor p.options && ordinary p.name && !s.schema.roles.contains p.name then
      automatic (created s (fresh p.alias p.name p.options)) actor p.name
    else none
  else if actor.flags.contains .superuser && ordinary p.name && !s.schema.roles.contains p.name then
    some (created s p.entry)
  else none

private theorem observed (h : (r : AttrResult State).toOption = some v) : r = .ok v := by
  cases r <;> simp [Except.toOption] at h
  exact congrArg Except.ok h

theorem exact_effect (ok : Admissible p) :
    Transition s actor p.command out ↔ effect p s actor = some out := by
  have reduced := declaration s actor p.alias p.name p.options ok.2.1
  constructor
  · intro derivation
    obtain ⟨alias,name,opts⟩ := p
    change Transition s actor ⟨alias,.create name opts⟩ out at derivation
    cases derivation with
    | create flat super legal absent =>
      simp [effect,flat,super,legal,absent,Plan.entry]
    | createDetailed rich _ step =>
      simp only [effect,rich,ite_true,← reduced]
      change declarationStep s actor alias true (.named name) (attributes opts) = .ok out at step
      rw [step]
      rfl
  · unfold effect
    split
    next rich =>
      rw [← reduced]
      exact fun h => .createDetailed rich ok.2.2 (observed h)
    next flat =>
      split
      next enabled =>
        simp at enabled
        rintro ⟨⟩
        exact .create (by simpa using flat) enabled.1.1 enabled.1.2 enabled.2 ok.1
      next => intro h; contradiction

def Requirements (p : Plan) (s : State) (actor : Entry) : Prop :=
  ordinary p.name = true ∧ p.name ∉ s.schema.roles ∧ authorized actor p.options = true ∧
  (actor.flags.contains .superuser = true ∨
    (s.roles.memberships.isSome = true ∧ s.roles.selfGrant.isSome = true))

private theorem grants (entry : Entry) :
    (automatic (created s entry) actor n).isSome = true ↔
      actor.flags.contains .superuser = true ∨
      (s.roles.memberships.isSome = true ∧ s.roles.selfGrant.isSome = true) := by
  cases g : s.roles.memberships <;> cases grant : s.roles.selfGrant <;>
    cases super : actor.flags.contains .superuser <;> simp [automatic,created,g,grant,super]

theorem conditions (p : Plan) (s : State) (actor : Entry) :
    (effect p s actor).isSome = true ↔ Requirements p s actor := by
  unfold effect Requirements
  split
  next =>
    split
    next legal =>
      rw [grants]
      simp at legal
      exact by simp [legal]
    next denied =>
      simp at denied
      simp; grind
  next legacy =>
    simp [tracksRoleAttributes] at legacy
    cases super : actor.flags.contains .superuser <;>
      simp [super,legacy.1,authorized] <;> grind

theorem possible_iff (ok : Admissible p) :
    (∃ out, Transition s actor p.command out) ↔ Requirements p s actor := by
  simp only [exact_effect ok,← conditions,Option.isSome_iff_exists]

theorem deterministic (ok : Admissible p) (u : Transition s actor p.command x)
    (v : Transition s actor p.command y) : x = y :=
  Option.some.inj (((exact_effect ok).mp u).symm.trans ((exact_effect ok).mp v))

/-- The symbolic effect agrees with the actual new role's flags, even
when membership projection recomputes admin privileges and drop safety. -/
def registration (s : State) := s.roles.entries.map fun e => (e.name,e.flags,e.passwordFree)

private theorem projected_registration (s : State) (actor : Entry) (g : MembershipGraph) :
    registration (projected s actor g) = registration s := by
  simp [registration,projected,Function.comp_def]

private theorem grant_registration (success : automatic s actor n = some out) :
    registration out = registration s := by
  cases ha : actor.flags.contains .superuser <;> cases hg : s.roles.memberships <;>
    cases hr : s.roles.selfGrant <;> simp [automatic,ha,hg,hr] at success <;>
    subst out <;> first | rfl | exact projected_registration ..

theorem registers (ok : Admissible p) (valid : Transition s actor p.command out) :
    registration out = registration s ++ [(p.name,p.entry.flags,true)] := by
  have effectOk := (exact_effect ok).mp valid
  unfold effect at effectOk
  split at effectOk <;> split at effectOk <;> try contradiction
  · rw [grant_registration effectOk]
    simp [registration,created,fresh,Plan.entry,createdEntry]
  · cases effectOk
    simp [registration,created,Plan.entry,createdEntry]

/-- Inhabitation is separate from the caller's unknown role data. -/
private theorem witness (p : Plan) (legal : ordinary p.name = true)
    (bootstrap : Name) (plain : SchemaContract.ordinaryRole bootstrap = true)
    (different : p.name ≠ bootstrap) :
    ∃ (s : State) (actor : Entry), s.wellFormed = true ∧ s.lookup s.schema.currentUser = some actor ∧
      Requirements p s actor := by
  let admin : Entry := ⟨bootstrap,[.superuser],true,false,true,none,none⟩
  let state : State := ⟨⟨[bootstrap],bootstrap,bootstrap,true,[bootstrap],[]⟩,
    ⟨bootstrap,[admin],none,none,none⟩⟩
  refine ⟨state,admin,?_,?_,?_⟩
  · simp [state,admin,State.wellFormed,SchemaContract.Context.wellFormed,plain]
  · simp [state,admin,State.lookup]
  · have super : admin.flags.contains .superuser = true := rfl
    exact ⟨legal,by simpa [state] using different,by simp [authorized,super],Or.inl super⟩

theorem possible (ok : Admissible p) (legal : ordinary p.name = true)
    (bootstrap : Name) (plain : SchemaContract.ordinaryRole bootstrap = true)
    (different : p.name ≠ bootstrap) :
    ∃ (s : State) (actor : Entry) (out : State), s.wellFormed = true ∧ s.lookup s.schema.currentUser = some actor ∧
      Transition s actor p.command out := by
  obtain ⟨s,actor,wf,current,premises⟩ := witness p legal bootstrap plain different
  obtain ⟨out,step⟩ := (possible_iff ok).mpr premises
  exact ⟨s,actor,out,wf,current,step⟩

theorem reserved (ok : Admissible p) (bad : ordinary p.name = false) :
    ¬ Transition s actor p.command out :=
  fun h => Bool.noConfusion (bad.symm.trans ((possible_iff ok).mp ⟨out,h⟩).1)

theorem duplicate (ok : Admissible p) (existsRole : p.name ∈ s.schema.roles) :
    ¬ Transition s actor p.command out :=
  fun h => ((possible_iff ok).mp ⟨out,h⟩).2.1 existsRole

end SQLean.RoleContract.Creation
