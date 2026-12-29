import SQLean.InitialCatalog.Roles
import SQLean.RoleContract.Checker

/-!
Separate role registration from credentials. Under the stock bootstrap
assumptions, bounded PASSWORD inputs have no effect on other attributes.
A separate LOGIN flag still goes through the ordinary role checker.
The successful judgment erases the target row's passwordFree field and therefore has no reusable role-catalog successor.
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
  let .declaration create target options := cmd.edit | none
  let (style,value,login) ← match options with
    | [.password style (some value)] => some (style,value,false)
    | [.flag .login true,.password style (some value)]
    | [.password style (some value),.flag .login true] => some (style,value,true)
    | _ => none
  guard ((cmd.alias == .role || (!create && cmd.alias == .user)) && style != .unencrypted &&
    value.utf8ByteSize ≤ 256)
  if create then
    let .named n := target | none
    guard (!login && value.toList.all (fun c => ' ' ≤ c && c ≤ '~') &&
      RoleContract.ordinary n && !roleNames.contains n)
    return (n,⟨.role,.declaration true (.named n) [.password .plain none]⟩)
  -- Empty PASSWORD clears the credential. Simple UTF8 literals are
  -- accepted under the stock policy. Encoded and hook-dependent forms
  -- stay outside the projection. No original credential is reported.
  guard (target == .currentRole || target == .currentUser || target == .sessionUser)
  guard (!value.startsWith "md5" && value.toList.all fun c =>
    c.isAlphanum || c == '_' || c == '-' || (0xA0 ≤ c.toNat && c.toNat ≤ 0xFF))
  let attrs := if login then [RoleAttribute.flag .login true,.password .plain none]
    else [.password .plain none]
  return (roleState.schema.currentUser,⟨.role,.declaration false target attrs⟩)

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

/-- Clearing the stock user's absent password leaves credential state
unchanged. Compare the independently checked attributes as well. -/
def Certificate.unchanged (cert : Certificate cmd) : Bool :=
  match cmd.edit with
  | .declaration false _ attrs =>
    attrs.any (fun a => match a with
      | .password _ (some v) => v.isEmpty
      | _ => false) && cert.checked.output == roleState
  | _ => false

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

def conditionsFor (cmd : RoleDDL) : List String :=
  match cmd.edit with
  | .declaration false _ attrs =>
    if attrs.any (fun a => match a with
      | .flag .. => true
      | .password _ (some v) => v.isEmpty || !v.toList.all (fun c => c.isAlphanum || c == '_')
      | _ => false) then
      ["Stock PostgreSQL 16.15 UTF8 backend, no password hook. Empty PASSWORD clears the credential. The registration projects role attributes including LOGIN, omitting credential and authentication state. It is not a reusable successor."] ++ roleConditions
    else conditions
  | _ => conditions

end SQLean.InitialCatalog.RoleRegistration
