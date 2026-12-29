import SQLean.InitialCatalog.StandaloneOperators
import SQLean.AdvancedParser

namespace SQLean.Tests.StandaloneOperators
open Advanced InitialCatalog.StandaloneOperators

private def compact := "{\"tables\":[]}"

private def outcome (sql : String) (schema := compact) (reason : Option String := none) : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  let lookup := if stmt matches .operatorObject _ then "operator_object.catalog" else "opfamily.catalog"
  let some c := check? schema (reason.getD lookup) stmt | return "outside"
  if let some d := c.issue then return d.code
  return if c.unchanged then "unchanged" else "valid"

#guard outcome "ALTER OPERATOR && (anyarray,anyarray) SET (RESTRICT = eqsel)" == "valid"
#guard outcome "ALTER OPERATOR = (text,text) SET (RESTRICT = eqsel)" == "unchanged"
#guard outcome "ALTER OPERATOR = (int,int) SET (RESTRICT = eqsel)" == "unchanged"
#guard outcome "ALTER OPERATOR && (int[],int[]) SET (RESTRICT = eqsel)" == "outside"
#guard outcome "ALTER OPERATOR public.= (int,int) SET (RESTRICT = eqsel)" == "outside"
#guard outcome "ALTER OPERATOR = (int,int) SET (RESTRICT = missing)" == "outside"
#guard outcome "ALTER OPERATOR = (int,int) SET (JOIN = eqsel)" == "outside"
#guard outcome "DROP OPERATOR IF EXISTS app.=== (int,int), app.%~% (NONE,int)" == "unchanged"
#guard outcome "DROP OPERATOR IF EXISTS = (int,int), app.%~% (NONE,int)" == "outside"
#guard outcome "ALTER OPERATOR FAMILY array_ops USING gin DROP OPERATOR 1 (int,int)" == "postgresql.42704"
#guard outcome "ALTER OPERATOR FAMILY array_ops USING gin DROP OPERATOR 1 (anyarray,anyarray)" == "outside"
#guard outcome "CREATE OPERATOR CLASS t FOR TYPE int USING gin AS OPERATOR 1 < FOR ORDER BY absent" == "postgresql.42704"
#guard outcome "CREATE OPERATOR CLASS t FOR TYPE int USING gin AS OPERATOR 1 < FOR ORDER BY integer_ops" == "outside"
#guard outcome "CREATE OPERATOR CLASS t FOR TYPE int USING gin AS OPERATOR 1 <, FUNCTION 1 abs(int)" == "valid"
#guard outcome "CREATE OPERATOR CLASS t FOR TYPE int USING gin AS OPERATOR 1 <, FUNCTION 1 abs" == "outside"
#guard outcome "CREATE OPERATOR CLASS t FOR TYPE int USING gin AS OPERATOR 1 <, OPERATOR 1 <, FUNCTION 2 missing(int,internal)" == "postgresql.42P17"
#guard outcome "CREATE OPERATOR FAMILY pg_temp.f USING btree" == "valid"
#guard outcome "DROP OPERATOR CLASS IF EXISTS int4_ops USING hash CASCADE" == "postgresql.2BP01"
#guard outcome "DROP OPERATOR FAMILY IF EXISTS int4_ops USING btree" == "unchanged"
#guard outcome "CREATE OPERATOR CLASS t FOR TYPE int USING gin AS OPERATOR 1 <, FUNCTION 1 abs(int)"
  "{\"tables\":[],\"rawModeVariables\":[\"x\"]}" == "outside"
#guard outcome "CREATE OPERATOR FAMILY pg_temp.f USING hash" "{\"tables\":[],\"conversionState\":{}}" == "outside"
#guard outcome "CREATE OPERATOR FAMILY pg_temp.f USING hash" compact (some "operator_object.catalog") == "outside"

end SQLean.Tests.StandaloneOperators
