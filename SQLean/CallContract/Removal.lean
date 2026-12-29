import SQLean.CallContract.Spec

/-! Conditional deletion of a single visible routine with a written signature.
The choice of overload is made in the input registry. No verifier can use
the loss of an overload to change how the command originally resolved. -/
namespace SQLean.CallContract.Removal
open Advanced SelectContract

def Typed (cmd : DropRoutine) :=
  cmd.types.all (fun t => RoutineContract.signatureType (dropAlias t)) = true

private def enabled : Option DropConditions → Bool
  | some ⟨true,true⟩ => true
  | _ => false

private theorem enabled_iff (c : Option DropConditions) :
    enabled c = true ↔ c = some ⟨true,true⟩ := by
  cases c with
  | none => simp [enabled]
  | some x => rcases x with ⟨a,b⟩; cases a <;> cases b <;> simp [enabled]

/-- The outer option records whether the transition is possible. The inner
option distinguishes an IF EXISTS skip from removing an actual definition. -/
def choose (reg : Registry) (cmd : DropRoutine) : Option (Option Routine) :=
  match dropMatches reg cmd with
  | [] => if cmd.ifExists then some none else none
  | [r] =>
    if rightKind cmd.kind r = true ∧ enabled reg.dropConditions = true then some (some r)
    else none
  | _ => none

def successor (reg : Registry) : Option Routine → Registry
  | none => reg
  | some r => removeDefinition reg r

theorem characterize (typed : Typed cmd) :
    DropTransition reg cmd hit out [] ↔ choose reg cmd = some hit ∧ out = successor reg hit := by
  constructor
  · intro step
    cases step with
    | skip _ absent guard => simp [choose,absent,guard,successor]
    | drop _ found kind authority => simp [choose,found,kind,authority,enabled,successor]
  · rintro ⟨selected,rfl⟩
    unfold choose at selected
    split at selected
    next absent =>
      split at selected
      next guard => cases selected; exact .skip typed absent guard
      contradiction
    next r found =>
      split at selected
      next ok => cases selected; exact .drop typed found ok.1 ((enabled_iff _).mp ok.2)
      contradiction
    contradiction

/-- Match the closure obligation in DropCertificate. A checked definition
that depends on the deleted routine cannot simply be assumed to survive. -/
def Requirements (p : Profile) (tabs : Catalog) (reg : Registry) (cmd : DropRoutine) :=
  RegistryValid p tabs reg ∧
  ∃ hit, choose reg cmd = some hit ∧ RegistryValid p tabs (successor reg hit)

theorem possible_iff (typed : Typed cmd) :
    Nonempty (DropCertificate p tabs (some reg) cmd) ↔ Requirements p tabs reg cmd := by
  constructor
  · rintro ⟨⟨before,e,hit,out,valid,step,closed⟩⟩
    cases e
    obtain ⟨chosen,rfl⟩ := (characterize typed).mp step
    exact ⟨valid,hit,chosen,closed⟩
  · rintro ⟨valid,hit,chosen,closed⟩
    exact ⟨⟨reg,rfl,hit,_,valid,(characterize typed).mpr ⟨chosen,rfl⟩,closed⟩⟩

theorem deterministic (typed : Typed cmd) (x : DropTransition reg cmd a after [])
    (y : DropTransition reg cmd b other []) : a = b ∧ after = other := by
  obtain ⟨left,rfl⟩ := (characterize typed).mp x
  obtain ⟨right,rfl⟩ := (characterize typed).mp y
  have same := Option.some.inj (left.symm.trans right)
  exact ⟨same,congrArg _ same⟩

def sameIdentity (a b : Routine) :=
  a.schema == b.schema && a.name == b.name && signature a == signature b

theorem survivors (step : DropTransition reg cmd (some r) out []) :
    out.definitions = reg.definitions.filter (fun a => !sameIdentity a r) ∧
    ∀ a, a ∈ out.definitions ↔ a ∈ reg.definitions ∧ sameIdentity a r = false := by
  cases step
  exact ⟨rfl, fun a => by simp only [removeDefinition,List.mem_filter,Bool.not_eq_true',sameIdentity]⟩

theorem skips (step : DropTransition reg cmd none out []) :
    cmd.ifExists = true ∧ dropMatches reg cmd = [] ∧ out = reg := by
  cases step with
  | skip _ absent guard => exact ⟨guard,absent,rfl⟩

theorem no_transition (typed : Typed cmd) (failed : choose reg cmd = none) :
    ¬ Nonempty (DropCertificate p tabs (some reg) cmd) := by
  intro cert
  obtain ⟨_,hit,choice,_⟩ := (possible_iff typed).mp cert
  rw [failed] at choice
  contradiction

structure Plan (p : Profile) (tabs : Catalog) (cmd : DropRoutine) : Type where
  typed : Typed cmd
  possible : ∃ s, ∃ cert : DropCertificate p tabs (some s) cmd, cert.removed.isSome = true
  canFail : ∃ s, RegistryValid p tabs s ∧ ¬ Nonempty (DropCertificate p tabs (some s) cmd)

theorem Plan.exact (plan : Plan p tabs cmd) (s : Registry) :
    Nonempty (DropCertificate p tabs (some s) cmd) ↔ Requirements p tabs s cmd :=
  possible_iff plan.typed

end SQLean.CallContract.Removal
