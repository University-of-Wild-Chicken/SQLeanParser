import SQLean.OwnershipContract.Spec

namespace SQLean.OwnershipContract.Prerequisites
open Advanced

/-- Keep source order and repetitions when binding roles. Shared objects
participate in transfer, while DROP checks containment and ACL revocation. -/
def Required (s : State) (cmd : OwnedCommand) (after : State) : Prop :=
  ∃ owners, cmd.sources.mapM (role s) = some owners ∧ owners ≠ [] ∧
    (∀ n ∈ owners, authorized s n = true ∧ n ∉ s.pinned ∧ n ∈ s.clearRoles) ∧
    match cmd.edit with
    | .reassign target =>
      ∃ recipient, role s target = some recipient ∧ authorized s recipient = true ∧
        canTransfer s owners recipient = true ∧ after = transfer s owners recipient
    | .drop cascade =>
      (cascade = true ∨ ∀ o ∈ s.objects, contained s owners o = true → direct owners o = true) ∧
      canRevoke s owners cascade = true ∧ after = remove s owners cascade

theorem required (cert : Certificate state cmd) : Required cert.before cmd cert.after := by
  obtain ⟨owners,resolve,nonempty,auth,pins,closed,step⟩ := cert.valid.sources
  refine ⟨owners,resolve,nonempty,?_,?_⟩
  · intro n mem
    refine ⟨List.all_eq_true.mp auth n mem,?_,List.contains_iff_mem.mp (List.all_eq_true.mp closed n mem)⟩
    have p := List.all_eq_true.mp pins n mem
    simpa using p
  · generalize cmd.edit = edit at step ⊢
    generalize cert.after = after at step ⊢
    cases step with
    | reassign bound perm classes => exact ⟨_,bound,perm,classes,rfl⟩
    | drop limits acl => exact ⟨limits,acl,rfl⟩

end SQLean.OwnershipContract.Prerequisites
