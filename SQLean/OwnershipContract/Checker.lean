import SQLean.OwnershipContract.Spec
import SQLean.SelectContract.Checker

namespace SQLean.OwnershipContract
open Advanced SelectContract

private def require (p : Prop) [Decidable p] (err : Failure) : Except Failure (PLift p) :=
  if h : p then pure ⟨h⟩ else throw err

private def extract (value : Option α) (err : Failure) : Except Failure {x // value = some x} :=
  match value with
  | none => throw err
  | some x => pure ⟨x,rfl⟩

def check (state : Option State) (cmd : OwnedCommand) (fuel : Nat) : Except Failure (Certificate state cmd) := do
  if fuel == 0 then throw exhausted
  let ⟨s, supplied⟩ ← extract state (unsupported "ownership.state" "Bulk ownership requires an ownership and ACL inventory")
  let ⟨wf⟩ ← require (registered s = true) (invalid "ownership.state" "Inconsistent ownership inventory")
  let unknown := invalid "postgresql.42704" "Unknown ownership role"
  let denied := invalid "postgresql.42501" "The current role must have the privileges of each ownership role"
  let ⟨owners,bound⟩ ← extract (cmd.sources.mapM (role s)) unknown
  let ⟨nonempty⟩ ← require (owners ≠ []) (invalid "ownership.sources" "At least one source role is required")
  let ⟨auth⟩ ← require (owners.all (authorized s) = true) denied
  let transition : Except Failure {after // Transition s owners cmd.edit after} := do
    match edit : cmd.edit with
    | .reassign spec =>
      let ⟨n,tgt⟩ ← extract (role s spec) unknown
      let ⟨p⟩ ← require (authorized s n = true) denied
      let ⟨cls⟩ ← require (canTransfer s owners n = true)
        (unsupported "ownership.class_authority" "Non-table ownership transfer requires class-specific authority")
      return ⟨transfer s owners n, by rw [edit]; exact .reassign tgt p cls⟩
    | .drop cascade =>
      let ⟨ok⟩ ← require (cascade = true ∨ ∀ o ∈ s.objects, contained s owners o = true → direct owners o = true)
        (invalid "postgresql.2BP01" "A surviving object depends on a schema selected for deletion")
      let ⟨acl⟩ ← require (canRevoke s owners cascade = true)
        (unsupported "ownership.acl_authority" "Checking these ACL removals requires grant-chain or grantor resolution")
      return ⟨remove s owners cascade, by rw [edit]; exact .drop ok acl⟩
  -- PostgreSQL resolves the recipient before checking whether source roles are pinned.
  if let .reassign spec := cmd.edit then
    let ⟨n,_⟩ ← extract (role s spec) unknown
    unless authorized s n do throw denied
  let ⟨unpinned⟩ ← require (owners.all (fun n => !s.pinned.contains n) = true)
    (invalid "postgresql.2BP01" "System objects depend on a pinned source role")
  let ⟨covered⟩ ← require (owners.all s.clearRoles.contains = true)
    (unsupported "ownership.dependencies" "The supplied inventory leaves further affected dependencies unresolved")
  let ⟨after,step⟩ ← transition
  let ⟨post⟩ ← require (registered after = true) (invalid "ownership.output" "Inconsistent successor ownership inventory")
  return ⟨s,supplied,after,⟨wf,⟨owners,bound,nonempty,auth,unpinned,covered,step⟩,post⟩⟩

end SQLean.OwnershipContract
