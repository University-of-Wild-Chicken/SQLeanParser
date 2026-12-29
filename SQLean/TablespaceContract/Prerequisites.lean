import SQLean.TablespaceContract.Spec

/-! Table-only prerequisites for standalone PostgreSQL tablespace DDL.
An unsupported numeric spelling remains open. Reject a numeric option
only if it fails for every admitted I/O concurrency limit. -/
namespace SQLean.TablespaceContract.Prerequisites
open Advanced

inductive Defect where
  | sameName | relative | fields
  deriving DecidableEq, Repr

private def plausible (cap : Nat) (os : List TablespaceOption) (reset : Bool) : Bool :=
  if reset then os.all (·.value.isNone)
  else (os.map (·.name)).Nodup && os.all (fun o => optionOK cap o != some false)

private def fields (os : List TablespaceOption) (reset : Bool) : Option Defect :=
  if plausible 0 os reset || plausible 1000 os reset then none else some .fields

def defect (cmd : TablespaceDDL) : Option Defect :=
  match cmd.edit with
  | .create _ loc os =>
    if !loc.isEmpty && !loc.startsWith "/" then some .relative else fields os false
  | .options reset os => fields os reset
  | .rename name => if name == cmd.name then some .sameName else none
  | _ => none

private theorem environment (wf : legal s ctx = true) :
    (s.maxIoConcurrency = 0 ∨ s.maxIoConcurrency = 1000) ∧
    ∀ loc ∈ s.locations, loc.startsWith "/" = true := by
  simp only [legal,Id.run,pure,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at wf
  constructor
  · exact wf.1.1.1.1.1.1.1.1.2
  intro loc mem
  have ok := List.all_eq_true.mp wf.1.1.1.1.1.1.2 loc mem
  simp only [canonicalLocation,Bool.and_eq_true] at ok
  exact ok.1.1.1.1

private theorem allowed {s : State} (caps : s.maxIoConcurrency = 0 ∨ s.maxIoConcurrency = 1000)
    (ok : optionRules s os reset = true) : fields os reset = none := by
  have possible : plausible s.maxIoConcurrency os reset = true := by
    cases reset with
    | true => exact ok
    | false =>
      simp only [plausible,optionRules,Bool.false_eq_true,ite_false,Bool.and_eq_true,
        List.all_eq_true] at ok ⊢
      exact ⟨ok.1,fun o m => by simp [eq_of_beq (ok.2 o m)]⟩
  rcases caps with h | h <;> rw [h] at possible <;> simp [fields,possible]

theorem excludes (bad : defect cmd = some why)
    (cert : Certificate schema roles state cmd) : False := by
  have fact := environment cert.input
  have h := cert.step
  generalize cert.after = out at h
  cases h with
  | create _ _ _ _ _ location _ valid =>
    simp [defect,fact.2 _ location,allowed fact.1 valid] at bad
  | edit _ _ _ valid => simp [defect,allowed fact.1 valid] at bad
  | rename member _ fresh _ =>
    simp only [defect] at bad
    split at bad
    next eq =>
      exact Bool.false_ne_true (fresh.symm.trans (List.any_eq_true.mpr ⟨_,member,beq_iff_eq.mpr (eq_of_beq eq).symm⟩))
    next => contradiction
  | _ => contradiction

/-- A name absent under a guarded drop can preserve the entire state.
A present object still requires ownership and storage clearance. -/
def Required (s : State) (ctx : RoleContract.State) (actor : RoleContract.Entry)
    (cmd : TablespaceDDL) (out : State) : Prop :=
  let bound := fun e : Row => e ∈ s.entries ∧ e.name = cmd.name
  let owned := fun e : Row => bound e ∧ DatabaseContract.canOwn ctx actor e.owner = true
  match cmd.edit with
  | .create role loc os =>
    actor.flags.contains .superuser = true ∧ s.entries.any (·.name == cmd.name) = false ∧
    optionRules s os false = true ∧ loc ∈ s.locations ∧ s.entries.any (·.location == loc) = false ∧
    ∃ owner, RoleContract.targetName ctx (role.getD .currentUser) = some owner ∧ owner ∈ ctx.schema.roles
  | .options reset os => optionRules s os reset = true ∧ ∃ e, owned e
  | .rename name => s.entries.any (·.name == name) = false ∧ ∃ e, owned e
  | .owner role =>
    ∃ e owner, bound e ∧ RoleContract.targetName ctx role = some owner ∧ owner ∈ ctx.schema.roles ∧
      (owner = e.owner ∨ (DatabaseContract.canOwn ctx actor e.owner = true ∧
        (owner = actor.name ∨ owner ∈ ctx.schema.settableRoles)))
  | .drop guarded =>
    (guarded = true ∧ s.entries.any (·.name == cmd.name) = false ∧ out = s) ∨
    ∃ e, owned e ∧ e.pinned = false ∧ e.occupied = false

theorem required (cert : Certificate schema roles state cmd) :
    Required cert.before cert.ctx cert.actor cmd cert.after := by
  cases cert with
  | mk _ _ _ _ _ _ _ _ _ step _ =>
    cases step with
    | create su owner known fresh _ location unused valid => exact ⟨su,fresh,valid,location,unused,_,owner,known⟩
    | edit member own _ valid => exact ⟨valid,_,⟨member,rfl⟩,own⟩
    | rename member own fresh _ => exact ⟨fresh,_,⟨member,rfl⟩,own⟩
    | owner member target known auth => exact ⟨_,_,⟨member,rfl⟩,target,known,auth⟩
    | drop member own user clear => exact .inr ⟨_,⟨⟨member,rfl⟩,own⟩,user,clear⟩
    | missing absent => exact .inl ⟨rfl,absent,rfl⟩

end SQLean.TablespaceContract.Prerequisites
