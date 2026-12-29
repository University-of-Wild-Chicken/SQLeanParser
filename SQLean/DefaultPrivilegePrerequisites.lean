import SQLean.DefaultPrivilegeContract.Spec
import SQLean.PrivilegePrerequisites

namespace SQLean.DefaultPrivilegePrerequisites
open Advanced DefaultPrivilegeContract
open Lean (Json toJson)

def conditions := [
  "For a global change limited to the current role, the session binds that actor and includes it in the role inventory.",
  "Actual template contents, role dependency clearance and any linked sequence inventory require a complete consistent snapshot. Concurrent changes and event triggers are external."]

structure Report (source : String) (cmd : DefaultPrivileges) where
  context : ObjectPrerequisites.Compact source
  issue : Option Defect
  inspected : defect? cmd = issue
  own : Bool
  selected : selfTemplate cmd = own

def inspect? (source : String) (cmd : DefaultPrivileges) : Option (Report source cmd) := do
  return ⟨← ObjectPrerequisites.compact? source,_,rfl,_,rfl⟩

theorem Report.excludes (r : Report source cmd) (bad : r.issue = some failureCode) :
    ¬ Nonempty (Certificate contexts roles templates seqs cmd) := by
  rintro ⟨cert⟩
  exact defect_excludes_certificate (r.inspected.trans bad) cert

theorem Report.transition (r : Report source cmd) (own : r.own = true) (s : RoleContract.State)
    (actor : RoleContract.Entry) (registry : Registry) (identity : actor.name = s.schema.currentUser)
    (known : s.schema.roles.contains s.schema.currentUser = true) :
    ∃ after, Valid s actor registry cmd after :=
  selfTemplate_step (r.selected.trans own) s actor registry identity known

def diagnostic : Defect → String × String
  | .scope => ("default_privileges.scope","Conflicting default privilege scope options")
  | .privilege => ("default_privileges.privilege","Inapplicable or column-specific default privilege")
  | .namespace => ("default_privileges.namespace","Schema defaults must be database-wide")

private def scope : DefaultPrivilegeScope → Json
  | .roles names => Json.mkObj [("roles",toJson (names.map ObjectPrerequisites.recipient))]
  | .schemas names => Json.mkObj [("schemas",toJson names)]

def Report.json (r : Report source cmd) : Json :=
  let target := Json.mkObj [("catalog",toJson "pg_default_acl"),("kind",toJson cmd.kind.sql),
    ("scopes",toJson (cmd.scopes.map scope))]
  let inputs := [PrivilegePrerequisites.obligation "schemaState" "SchemaContract.Context",
    PrivilegePrerequisites.obligation "roleCatalog" "RoleContract.Catalog",
    PrivilegePrerequisites.obligation "defaultPrivilegeState" "DefaultPrivilegeContract.Registry"]
  let result := PrivilegePrerequisites.report "default-privilege-prerequisites" inputs conditions
    cmd.edit cmd.privileges none cmd.grantees target
  let result := result.setObjVal! "currentRoleOnly" (toJson r.own)
  if r.issue.isSome then
    (result.setObjVal! "status" (toJson "invalid")).setObjVal! "resolution" (toJson "template-refutation")
  else if r.own then result.setObjVal! "resolution" (toJson "template-successor")
  else result

end SQLean.DefaultPrivilegePrerequisites
