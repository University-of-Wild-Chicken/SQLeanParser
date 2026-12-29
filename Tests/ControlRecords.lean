import SQLean.AdvancedParser
import SQLean.InitialCatalog.ControlRecords

namespace SQLean.Tests.ControlRecords
open InitialCatalog.ControlRecords

private def compact := "{\"tables\":[]}"

private def inspect (sql : String) (reason := "record_comparison") (schema := compact) : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  let some c := check? schema reason stmt | return "outside"
  match c.result with
  | .rejected code => return code
  | .projected [col] => return s!"{c.kind.label}/{col.name}/{col.type.nullable}"
  | _ => return "wrong shape"

private def member := "SELECT ROW(1) IN (ROW(NULL),ROW('1')) AS ok"
private def distinct := "SELECT ROW(1) IS DISTINCT FROM NULL::record"
private def mismatch := "SELECT ROW(1,2) IN (ROW(1))"

#guard inspect member == "membership/ok/true"
#guard inspect "SELECT ROW(NULL,1) NOT IN (ROW(2,3),ROW(NULL,1))" == "membership/?column?/true"
#guard inspect "SELECT ROW(1) NOT BETWEEN ROW(NULL) AND ROW(2::int8)" == "bounds/?column?/true"
#guard inspect "SELECT ROW(1) BETWEEN ROW(1) AND ROW(1,2)" == "42601"
#guard inspect mismatch == "42601"
#guard inspect "SELECT ROW(1,2) IN (ROW(1,true))" == "42883"
#guard inspect "SELECT ROW('oops',1) IN (ROW(1,true),ROW(2,3))" == "22P02"
#guard inspect "SELECT ROW(ROW(1)) IN (ROW('text'))" == "0A000"
#guard inspect distinct "distinct_composite" == "distinct/?column?/false"
#guard inspect "SELECT NULL::record IS NOT DISTINCT FROM ROW(1) AS eq" "distinct_composite" ==
  "distinct/eq/false"
#guard inspect "SELECT ROW(1) IS DISTINCT FROM 1" "distinct_composite" == "42883"
#guard inspect "SELECT ROW(1)::record IS DISTINCT FROM ROW(1,2)::record" "distinct_composite" == "42601"

#guard inspect member "distinct_composite" == "outside"
#guard inspect distinct == "outside"
#guard inspect "SELECT x IN (1,2) FROM t" == "outside"
#guard inspect "SELECT ROW(1)::record IN (SELECT 1)" == "outside"
#guard inspect member "record_comparison" "{\"tables\":[],\"rawModeVariables\":[\"x\"]}" == "outside"
#guard inspect member "record_comparison" "{\"tables\":[{\"name\":\"t\",\"columns\":[]}]}" == "outside"

private def matchesFailure (code : String) (status := "invalid") : Bool := Id.run do
  let .ok stmt := Advanced.parse mismatch | return false
  let some c := check? compact "record_comparison" stmt | return false
  return c.matchesReport <| Lean.Json.mkObj [
    ("profile",Lean.toJson RecordContract.profileName),("assurance","declarative"),
    ("status",Lean.toJson status),("externalConditions",Lean.toJson ["stock record operators"]),
    ("diagnostic",Lean.Json.mkObj [("code",Lean.toJson ("postgresql." ++ code))])]

#guard matchesFailure "42601"
#guard !matchesFailure "42883"
#guard !matchesFailure "42601" "rejected"

end SQLean.Tests.ControlRecords
