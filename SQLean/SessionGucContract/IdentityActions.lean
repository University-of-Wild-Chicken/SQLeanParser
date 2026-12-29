import SQLean.SessionPrerequisites
import SQLean.SessionGucContract.MembershipIdentities

/-! Derive identity actions without assuming a fresh login or inventing
membership edges. A schema snapshot closes role names. SET privileges
belong to the session user, who can differ from the effective user. -/
namespace SQLean.SessionGucContract.Identity
open Lean (Json toJson)
open Advanced

def fromSchema (v : SchemaContract.Context) : Facts where
  present n := some (v.roles.contains n)
  allowed auth n :=
    if auth then none
    else if n == v.sessionUser then some true
    else if v.currentUser == v.sessionUser then some (v.settableRoles.contains n)
    else none

theorem login_unknown (v : SchemaContract.Context) (here : v.roles.contains n = true) :
    (Request.named true n).resolve? (fromSchema v) = none := by
  simp at here
  simp [Request.resolve?,fromSchema,here]

theorem switched (v : SchemaContract.Context) (here : v.roles.contains n = true)
    (changed : v.currentUser ≠ v.sessionUser) (other : n ≠ v.sessionUser) :
    (Request.named false n).resolve? (fromSchema v) = none := by
  simp at here
  simp [Request.resolve?,fromSchema,here,changed,other]

theorem missing (v : SchemaContract.Context) (absent : v.roles.contains n = false) :
    (Request.named auth n).resolve? (fromSchema v) = some (.refuse "22023") := by
  simp at absent
  simp [Request.resolve?,fromSchema,absent]

def facts? (source : String) : Option Facts := do
  if (ObjectPrerequisites.compact? source).isSome then return unknown
  let fields ← ((Json.parse source).bind Json.getObj?).toOption
  if fields.contains "roleCatalog" then return (← Membership.decode? source).facts
  guard (fields.toList.all (fun (n,_) => ["tables","schemaState","rawModeVariables"].contains n))
  guard (fields.get? "tables" == some (.arr #[]) && (fields.get? "rawModeVariables").all (· == .arr #[]))
  let .ok (some v) := SchemaContract.decodeEnvironment source | none
  guard v.wellFormed
  return fromSchema v

structure Report (source : String) (cmd : GucCommand) where
  facts : Facts
  decoded : facts? source = some facts
  result : Checked cmd facts

def report? (source : String) (cmd : GucCommand) : Option (Report source cmd) := do
  let _ ← read? cmd
  match h : facts? source with
  | some f => return ⟨f,h,← inspect? cmd f⟩
  | none => none

def conditions := [
  "PostgreSQL 16.15 live idle session or top-level transaction with valid cached identity bindings and no security-definer or restricted-operation context.",
  "When supplied, schemaState closes role names and records the effective user's complete SET privileges. SET ROLE uses session-user privileges. Session authorization uses the original login.",
  "Restore the cached default role even when it differs from none. Recompute is_superuser from the resulting effective role. LOCAL changes expire on commit, and rollback restores the prior identities."]

def Report.conditions (_ : Report source cmd) :=
  if ((Json.parse source).bind Json.getObj?).toOption.any (·.contains "roleCatalog") then
    Identity.conditions ++ [
      "roleCatalog.memberships closes SET-option paths for the session user. Role identities and flags are stable since login. When supplied, sessionLogin names the authenticated role."]
  else Identity.conditions

def Action.json : Action → Json
  | .restore auth => Json.mkObj [("kind",toJson "restoreIdentity"),("sessionAuthorization",toJson auth)]
  | .selectRole n => Json.mkObj [("kind",toJson "selectRole"),("name",toJson n)]
  | .authorize n => Json.mkObj [("kind",toJson "sessionAuthorization"),("name",toJson n)]
  | .refuse code => Json.mkObj [("kind",toJson "refuse"),("sqlState",toJson code)]

def Report.json (r : Report source cmd) : Json :=
  let plan := SessionPrerequisites.describe cmd
  let scope := match plan.scope with
    | .implicit => "implicit" | .session => "session" | .localScope => "localScope"
  Json.mkObj [("kind",toJson "session-setting-prerequisites"),("stage",toJson "catalog-check"),
    ("resolution",toJson "identity-action"),("obligations",Json.arr #[]),("conditions",toJson r.conditions),
    ("status",toJson (if r.result.action.issue.isSome then "invalid" else "valid")),
    ("operation",toJson plan.operation),("scope",toJson scope),("settings",toJson plan.names),
    ("action",r.result.action.json)]

/-- With no role ledger the caller must discharge both checks in order.
The resulting role can expire at commit, and session authorization also
clears any SET ROLE selection. Do not claim a concrete session image. -/
def Named.conditions (r : Named cmd) := Identity.conditions ++ [
  "The named role exists. An absent role fails with 22023 before the authority check.",
  if r.authorization then
    "The original login is the named role or a superuser. A different ordinary login fails with 42501."
  else
    "The session user is the target, is a superuser, or holds SET rights to the target. Otherwise the command fails with 42501."]

def Named.json (r : Named cmd) (context : SessionPrerequisites.Report source cmd) : Json :=
  let action := Json.mkObj [
    ("kind",toJson "conditionalIdentity"),("name",toJson r.name),
    ("principal",toJson (if r.authorization then "authenticated" else "session")),
    ("allowSetMembership",toJson (!r.authorization)),
    ("absent",toJson "22023"),("denied",toJson "42501"),("onSuccess",r.action.json)]
  let plan := context.json.setObjVal! "resolution" (toJson "conditional-identity")
  let plan := plan.setObjVal! "status" (toJson "valid")
  let plan := plan.setObjVal! "conditions" (toJson r.conditions)
  plan.setObjVal! "action" action

end SQLean.SessionGucContract.Identity

