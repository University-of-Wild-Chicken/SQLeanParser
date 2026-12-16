import SQLean.InitialCatalog.Roles
import SQLean.RoleContract.Checker

/-!
Separate role registration from credentials. Under the stock bootstrap
assumptions, a sole bounded ASCII PASSWORD option changes no role attributes
besides credential storage. The successful judgment erases the target row's
passwordFree field and therefore has no reusable role-catalog successor.
ALTER of an absent target fails before any password policy is consulted.
-/
namespace SQLean.InitialCatalog.RoleRegistration
open Advanced

def missing (cmd : RoleDDL) : Bool :=
  match cmd.edit with
  | .declaration false (.named n) [.password style (some _)] =>
    cmd.alias != .group && style != .unencrypted && RoleContract.ordinary n && !roleNames.contains n
  | _ => false

def projection (cmd : RoleDDL) : Option (Name × RoleDDL) := do
  let .declaration create target [.password style (some value)] := cmd.edit | none
  -- ALTER USER and ALTER ROLE select the same AlterRoleStmt path
  -- for an existing user. CREATE USER has a different LOGIN default.
  guard ((cmd.alias == .role || (!create && cmd.alias == .user)) && style != .unencrypted &&
    value.utf8ByteSize ≤ 256 && value.toList.all fun c => ' ' ≤ c && c ≤ '~')
  if create then
    let .named n := target | none
    guard (RoleContract.ordinary n && !roleNames.contains n)
    return (n,⟨.role,.declaration true (.named n) [.password .plain none]⟩)
  -- A single password option on the bootstrap user has no independent
  -- role attribute effects. Exclude empty and encoded credential forms.
  guard (target == .currentRole || target == .currentUser || target == .sessionUser)
  guard (!value.isEmpty && !value.startsWith "md5" &&
    value.toList.all fun c => c.isAlphanum || c == '_')
  return (roleState.schema.currentUser,⟨.role,.declaration false target [.password .plain none]⟩)

/-- Derive the non-credential attributes using the ordinary role checker
under the same session. The erased input is not used to check LOGIN,
rename or any later command. -/
structure Certificate (cmd : RoleDDL) where
  name : Name
  normalized : RoleDDL
  projected : projection cmd = some (name,normalized)
  checked : RoleContract.Certificate (some roleState.schema) (some roleState.roles) normalized

def check (cmd : RoleDDL) : Option (Certificate cmd) := do
  match h : projection cmd with
  | none => none
  | some (name,normalized) =>
    let result ← (RoleContract.check (some roleState.schema) (some roleState.roles) normalized).toOption
    return ⟨name,normalized,h,result⟩

def Certificate.report (cert : Certificate cmd) : Lean.Json := Id.run do
  let output := cert.checked.output
  let catalog := RoleContract.catalogJson output.roles
  let .ok rows := (catalog.getObjVal? "entries").bind Lean.Json.getArr? | return Lean.Json.null
  let entries := rows.map fun row =>
    if (row.getObjValAs? String "name").toOption == some cert.name then
      match row with
      | .obj fields => Lean.Json.obj (fields.erase "passwordFree")
      | _ => row
    else row
  return Lean.Json.mkObj [("tables",.arr #[]),("schemaState",RoleContract.schemaJson output.schema),
    ("roleCatalog",catalog.setObjVal! "entries" (.arr entries))]

def conditions : List String :=
  ["Stock password_encryption and no password hook. The target role projection omits credential state for NOLOGIN registration or a sole password option on the bootstrap user. Authentication, credential storage and subsequent role transitions are outside this judgment."] ++ roleConditions

end SQLean.InitialCatalog.RoleRegistration
