import SQLean.SessionPrerequisites

/-! Render the symbolic transaction-setting transition. The compact
contract carries only writes. A full session also supplies all three images. -/
namespace SQLean.SessionGucContract.ModePlan
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 primary, live idle session or top-level transaction, stock USERSET default and current transaction settings, ordinary execution without extra hooks.",
  "Apply the changes in order. A session default changes the next transaction. In an active transaction it leaves the running mode alone. A transaction-only write expires at the boundary.",
  "LOCAL writes expire at commit and in autocommit. Rollback restores prior values. FROM CURRENT reads the current display and RESET restores the session reset value."]

def Input.json : Input → Json
  | .literal v => Json.mkObj [("kind",toJson "display"),("value",toJson v)]
  | .restore => Json.mkObj [("kind",toJson "restore")]
  | .current => Json.mkObj [("kind",toJson "current")]
  | .reject => Json.mkObj [("kind",toJson "refuse"),("sqlState",toJson "22023")]

def Plan.json (p : Plan) : Json :=
  let writes := p.changes.map fun c => Json.mkObj [
    ("key",toJson (c.key.setting p.defaults)),("input",c.input.json)]
  Json.mkObj [("kind",toJson "transactionModes"),
    ("target",toJson (if p.defaults then "defaults" else "current")),
    ("changes",toJson writes)]

def Checked.json (r : Checked cmd) (context : SessionPrerequisites.Report source cmd) : Json :=
  let base := context.json
  let base := base.setObjVal! "resolution" (toJson "transaction-modes")
  let base := base.setObjVal! "status" (toJson (if r.plan.refused then "invalid" else "valid"))
  let base := base.setObjVal! "conditions" (toJson conditions)
  let base := base.setObjVal! "obligations" (Json.arr #[])
  base.setObjVal! "action" r.plan.json

end SQLean.SessionGucContract.ModePlan
