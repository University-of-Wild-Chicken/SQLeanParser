import SQLean.PrivilegeContract.Spec
import SQLean.SelectContract.Checker

namespace SQLean.PrivilegeContract
open Advanced SelectContract

private def require (p : Prop) [Decidable p] (err : Failure) : Except Failure (PLift p) :=
  if h : p then pure ⟨h⟩ else throw err

private def extract (value : Option α) (err : Failure) : Except Failure {x // value = some x} :=
  match value with
  | none => throw err
  | some x => pure ⟨x,rfl⟩

def check (state : Option State) (cmd : ObjectPrivileges) (fuel : Nat) :
    Except Failure (Certificate state cmd) := do
  if fuel == 0 then throw exhausted
  let ⟨before, bound⟩ ← extract state (unsupported "acl.state" "Object privileges require an expanded ACL snapshot")
  let ⟨wf⟩ ← require (wellFormed before = true) (invalid "acl.state" "Inconsistent object privilege snapshot")
  let ⟨grantor⟩ ← require (cmd.grantor.all (fun g => grantee before g == some (some before.currentUser)) = true)
    (invalid "acl.grantor" "Explicit grantor must resolve to the current user")
  let ⟨objects, resolved⟩ ← extract (targets before cmd.targets)
    (unsupported "acl.targets" "Target kind or namespace lookup is outside the registered objects")
  unless cmd.grantees.all (fun r => (grantee before r).isSome) do
    throw (invalid "postgresql.42704" "Unknown grantee")
  if let .listed rights := cmd.privileges then
    if rights.head?.any (·.name == "alter system") then
      throw (invalid "postgresql.0LP01" "ALTER SYSTEM is a parameter privilege")
  let ⟨changes, expanded⟩ ← extract (edits before cmd)
    (unsupported "acl.selection" "Unregistered privilege or column selection")
  let ⟨owns⟩ ← require (objects.all (fun o => o.owner == before.currentUser &&
      before.acl.all (fun e => e.object != o.id || e.grantor == o.owner)) = true)
    (unsupported "acl.grant_chain" "This transition requires direct owner-issued privileges")
  if cmd.edit == .grant true && changes.any (fun e => e.grantee.isNone) then
    throw (invalid "postgresql.0LP01" "Grant options can only be granted to roles")
  let ⟨admissible⟩ ← require (changes.all (fun e => e.grantee != some before.currentUser &&
      (!(cmd.edit == .grant true) || e.grantee.isSome)) = true)
    (unsupported "acl.owner_grantee" "Owner ACL edits require handling implicit grant options")
  let after := {before with acl := changes.foldl (applyOne cmd.edit) before.acl}
  let ⟨output⟩ ← require (wellFormed after = true) (invalid "acl.output" "Inconsistent ACL successor")
  return ⟨before,bound,after,⟨wf,⟨objects,changes,resolved,expanded,grantor,owns,admissible,rfl⟩,output⟩⟩

end SQLean.PrivilegeContract
