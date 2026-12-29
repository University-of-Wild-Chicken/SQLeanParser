import SQLean.InitialCatalog.ControlConversions
import SQLean.AdvancedParser

namespace SQLean.Tests.ControlConversions
open InitialCatalog.ControlConversions

private def outcome (sql : String) (schema := "{\"tables\":[]}") (reason := "conversion.catalog") : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  let some c := check? schema reason stmt | return "outside"
  if let some d := c.issue then return d.code
  match c.proof with
  | .registration yes =>
    if let [tr] := yes.after.transforms then
      if tr.dependencies == [⟨"pg_language",13666⟩] && tr.fromSql == some 3097 && tr.toSql == some 456 then
        return "transform"
    if yes.after.casts.any (fun r => r.source == 1043 && r.target == 23 && r.function == some 1317) then
      return "cast"
    return "other"
  | _ => return if c.unchanged then "skipped" else "other"

private def lengthCast := "CREATE CAST (varchar AS int) WITH FUNCTION pg_catalog.length(text)"
private def both := "CREATE TRANSFORM FOR int LANGUAGE plpgsql (FROM SQL WITH FUNCTION " ++
  "varchar_support(IN arg internal, OUT ignored missing), TO SQL WITH FUNCTION hashvarlena(internal))"
#guard outcome lengthCast == "cast"
#guard outcome (lengthCast.replace "varchar" "name") == "postgresql.42P17"
#guard outcome "CREATE CAST (int AS bigint) WITH FUNCTION pg_catalog.sum(int)" == "postgresql.42P17"
#guard outcome "CREATE CAST (int AS void) WITH INOUT" == "postgresql.42809"
#guard outcome "CREATE CAST (void AS app.missing) WITH INOUT" == "postgresql.3F000"
#guard outcome "CREATE CAST (numeric(5+1) AS uuid) WITH INOUT" == "postgresql.42601"
#guard outcome "CREATE CAST (varchar(0) AS uuid) WITH INOUT" == "postgresql.22023"
#guard outcome "DROP CAST (regclass AS regtype) CASCADE" == "postgresql.42704"
#guard outcome "DROP CAST IF EXISTS (void AS missing)" == "skipped"
#guard outcome both == "transform"
#guard outcome (both.replace "hashvarlena" "varchar_support") == "postgresql.42P17"
#guard outcome (both.replace "varchar_support" "hashvarlena") == "postgresql.42P17"
#guard outcome (both.replace "varchar_support" "absent") == "postgresql.42883"
#guard outcome (both.replace "plpgsql" "unknown_language") == "postgresql.42704"
#guard outcome (both.replace "int LANGUAGE plpgsql" "record[] LANGUAGE missing") == "postgresql.42809"
#guard outcome (both.replace "hashvarlena" "custom_handler") == "outside"
#guard outcome lengthCast "{\"tables\":[],\"conversionState\":{}}" == "outside"
#guard outcome lengthCast "{\"tables\":[]}" "conversion.self_cast" == "outside"

end SQLean.Tests.ControlConversions
