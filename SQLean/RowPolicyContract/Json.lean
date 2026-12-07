import SQLean.RowPolicyContract.Checker
import SQLean.PrivilegeContract.Json
import SQLean.AdvancedPretty

namespace SQLean.RowPolicyContract
open Advanced Lean

deriving instance FromJson, ToJson for PolicyCommand

private def text (c : Condition) : String := match c with
  | .stored s => s | .expression e => Advanced.exprSql true e

def encode (rs : Registry) : Json := toJson (rs.map fun r => Json.mkObj [
  ("name",toJson r.name),("table",toJson r.table),("permissive",toJson r.permissive),
  ("command",toJson r.command),("roles",toJson r.roles),("using",toJson (r.usingExpr.map text)),
  ("check",toJson (r.checkExpr.map text))])

def decode (source : String) : Except String (Option Registry) := do
  let some j := (← (← Json.parse source).getObj?).get? "policyState" | return none
  let rs ← (← j.getArr?).toList.mapM fun r => do
    return Entry.mk (← r.getObjValAs? PrivilegeContract.ObjectId "table") (← r.getObjValAs? String "name")
      (← r.getObjValAs? Bool "permissive") (← r.getObjValAs? PolicyCommand "command")
      (← r.getObjValAs? (List (Option String)) "roles") ((← r.getObjValAs? (Option String) "using").map Condition.stored)
      ((← r.getObjValAs? (Option String) "check").map Condition.stored)
  unless encode rs == j do throw "Unexpected policyState fields"
  return some rs
end SQLean.RowPolicyContract
