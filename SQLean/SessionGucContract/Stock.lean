import SQLean.SessionPrerequisites

/-! Project a single stock action or refusal. A successful action leaves the
prior images, phase and search-path quoting symbolic. -/
namespace SQLean.SessionGucContract.Stock
open Advanced
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 stock USERSET entry, valid session roles and values, idle or top-level active transaction, ordinary SQL execution without extra hooks.",
  "Numeric time zones use the built-in offset reader. An identifier uses the session's keyword list and quote_all_identifiers. A reset uses the effective session reset value.",
  "Stock numbers use pg_settings bounds, 8 kB blocks and nearest-even rounding. Toast compression assumes LZ4 support. Partial DateStyle changes inherit the current style or order.",
  "An active transaction exposes the change immediately. SET LOCAL leaves the commit image unchanged and expires in autocommit. Rollback preserves the previous rollback image."]

def Action.issue : Action → Option String
  | .refuse code => some code
  | _ => none

theorem Checked.accepts (r : Checked cmd) (c : Completion s r.assignment)
    (good : r.action.issue = none) : Nonempty (Certificate s cmd) := by
  cases h : r.action with
  | refuse code => simp [h,Action.issue] at good
  | _ => apply r.certificate c; rw [h]; rfl

theorem Checked.iff_success (r : Checked cmd) (c : Completion s r.assignment) :
    Nonempty (Certificate s cmd) ↔ r.action.issue = none := by
  refine ⟨fun ok => ?_,r.accepts c⟩
  cases h : r.action with
  | refuse code => exact False.elim (r.excludes c h ok)
  | _ => rfl

theorem Checked.fresh_iff_success (r : Checked cmd) (f : Fresh s r.assignment) :
    Nonempty (Certificate s cmd) ↔ r.action.issue = none :=
  (r.fresh_certificates f).trans (r.iff_success f.ready)

def Action.json : Action → Json
  | .restore => Json.mkObj [("kind",toJson "restore")]
  | .identifier name => Json.mkObj [("kind",toJson "identifier"),("name",toJson name)]
  | .searchPath names => Json.mkObj [("kind",toJson "searchPath"),("names",toJson names)]
  | .date p => Json.mkObj [("kind",toJson "dateStyle"),("style",toJson p.style),("order",toJson p.order)]
  | .display text => Json.mkObj [("kind",toJson "display"),("value",toJson text)]
  | .refuse code => Json.mkObj [("kind",toJson "refuse"),("sqlState",toJson code)]

private def render (context : SessionPrerequisites.Report source cmd) (key : String)
    (conditions : List String) (action : Action) : Json :=
  let status := if action.issue.isSome then "invalid" else "valid"
  let base := context.json
  let base := base.setObjVal! "resolution" (toJson "stock-setting")
  let base := base.setObjVal! "status" (toJson status)
  let base := base.setObjVal! "conditions" (toJson conditions)
  let base := base.setObjVal! "obligations" (Json.arr #[])
  let base := base.setObjVal! "key" (toJson key)
  base.setObjVal! "action" action.json

/-- The compact contract states the entry kind and permission it relies
on. A supplied session checks those facts and computes a concrete result. -/
def Checked.conditions (r : Checked cmd) : List String :=
  let n := r.assignment.name.toLower
  let context := if custom n then
      "The setting is an unregistered, unreserved custom placeholder, existing or created by this command. Registered extension settings require their own checks."
    else "Stock SUSET entry. The effective role is a superuser or has SET on this parameter."
  let cs := if custom n || privileged n then
      context :: "PostgreSQL 16.15 valid session roles and values, idle or top-level active transaction, ordinary SQL execution without extra hooks." :: Stock.conditions.tail
    else Stock.conditions
  let cs := if n.startsWith "plpgsql." then
      "The stock PostgreSQL 16.15 PL/pgSQL language module has registered its settings in this backend." :: cs
    else cs
  if n == "client_encoding" then ClientEncoding.condition :: cs
  else if n == "timezone" && r.action != .restore then
    match r.action with
    | .display text =>
      if (zone? text).isSome then
        ("The stock time zone files and POSIX rule reader resolve this spelling to " ++ text ++ ".") :: cs
      else TimeZoneOffset.condition :: cs
    | _ => TimeZoneOffset.condition :: cs
  else if identifierList n then
    "Use the actual session keyword list and quote_all_identifiers to quote the library name. This SET does not load a library." :: cs
  else if scalarHook n && r.action != .restore then
    "The built-in table and index access methods and pg_default and pg_global tablespaces retain their PostgreSQL 16 kinds. The C and POSIX locales are available." :: cs
  else cs

def Checked.json (r : Checked cmd) (context : SessionPrerequisites.Report source cmd) : Json :=
  render context r.assignment.name.toLower r.conditions r.action

namespace Fixed

def conditions := [
  "Stock PostgreSQL 16.15 setting with internal, postmaster, sighup, backend or superuser-backend context and standard list and read permissions.",
  "A legal idle or top-level active session executing ordinary SQL without additional hooks."]

def Checked.json (r : Checked cmd) (context : SessionPrerequisites.Report source cmd) : Json :=
  render context r.assignment.name.toLower conditions (.refuse r.code)

end Fixed
end SQLean.SessionGucContract.Stock
