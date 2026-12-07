import SQLean.DefaultPrivilegeContract.Spec
import SQLean.SelectContract.Checker

namespace SQLean.DefaultPrivilegeContract
open Advanced SelectContract
private def need (p : Prop) [Decidable p] (e : Failure) : Except Failure (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error e
private def metadata := unsupported "default_privileges.catalog" "Supply consistent default templates, role memberships and namespace inventories"
private def unknown := invalid "default_privileges.role" "The role does not exist or cannot be a template owner"

def checkSequenceLink (r : Registry) (before after : SequenceContract.State) :
    Except Failure (PLift (SequenceLink r before after)) := do
  let ⟨beforeOK⟩ ← need (legal before.roles r = true) metadata
  let ⟨clear⟩ ← need (coherent r before.roles.schema before.sequences = true) metadata
  let ⟨afterOK⟩ ← need (legal after.roles (afterSequence r before after) = true) metadata
  let ⟨updated⟩ ← need (coherent (afterSequence r before after) after.roles.schema after.sequences = true) metadata
  return ⟨⟨beforeOK,clear,afterOK,updated⟩⟩

def check (schemasInput : Option SchemaContract.Context) (roleInput : Option RoleContract.Catalog)
    (registry : Option Registry) (seqs : Option SequenceContract.Inventory) (cmd : DefaultPrivileges) (fuel : Nat := 1024) :
    Except Failure (Certificate schemasInput roleInput registry seqs cmd) := do
  if fuel == 0 then throw exhausted
  match h : schemasInput, hr : roleInput, ht : registry with
  | some schema,some roles,some r =>
    let s : RoleContract.State := ⟨schema,roles⟩
    let ⟨ok⟩ ← need (legal s r = true) metadata
    let ⟨coherentInput⟩ ← need (seqs.all (coherent r schema) = true) metadata
    match bound : s.lookup s.schema.currentUser with
    | none => throw metadata
    | some actor =>
      let ⟨scopes⟩ ← need (scopesOK cmd = true) (invalid "default_privileges.scope" "Conflicting or empty default privilege option")
      match creators : owners s cmd, privs : requested cmd, grants : beneficiaries s cmd with
      | some target,some names,some grantees =>
        let ⟨existsRoles⟩ ← need (target.all schema.roles.contains = true) unknown
        let ⟨auth⟩ ← need (target.all (DatabaseContract.canOwn s actor) = true)
          (invalid "default_privileges.permission" "Default privilege changes require the target role's inherited rights")
        let ⟨existsSchema⟩ ← need ((schemas cmd).all (fun ns => ns.all (fun n => schema.namespaces.any (·.name == n))) = true)
          (invalid "default_privileges.namespace" "A target namespace is unknown")
        let ⟨global⟩ ← need (cmd.kind ≠ .schemas ∨ schemas cmd = [none])
          (invalid "default_privileges.namespace" "Schema defaults must be database-wide")
        let ⟨notEmpty⟩ ← need (grantees ≠ []) (invalid "default_privileges.grantee" "At least one grantee is required")
        let ⟨known⟩ ← need (grantees.all (Option.all schema.roles.contains) = true) unknown
        let ⟨grantable⟩ ← need (cmd.edit ≠ .grant true ∨ none ∉ grantees)
          (invalid "default_privileges.public" "PUBLIC cannot receive grant options")
        let out := applied r cmd target names grantees
        let ⟨legalOut⟩ ← need (legal (withRoles s out) out = true) metadata
        return ⟨s,h,hr,r,ht,ok,actor,bound,coherentInput,out,
          ⟨scopes,⟨target,names,grantees,creators,existsRoles,auth,existsSchema,global,privs,grants,notEmpty,known,grantable,rfl⟩⟩,legalOut⟩
      | _,none,_ => throw (invalid "default_privileges.privilege" "Unknown, inapplicable or column-specific default privilege")
      | _,_,_ => throw unknown
  | _,_,_ => throw metadata
end SQLean.DefaultPrivilegeContract
