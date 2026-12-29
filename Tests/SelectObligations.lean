import SQLean.AdvancedParser
import SQLean.SelectContract.JointLookup

namespace SQLean.Tests.SelectObligations
open Advanced SelectContract Obligations

private def request (sql : String) (rangeSite : Bool := false) : Option Request := do
  let .query q ← (Advanced.parse sql).toOption | none
  return (← ObligationLookup.check? q rangeSite).request

private def modes (sql : String) :=
  ((request sql).map alternatives).getD []

#guard modes "SELECT app(1,2)" == [.routine]
#guard modes "SELECT app('s')" == [.routine,.conversion]
#guard modes "SELECT app(ROW(1,2))" == [.routine,.conversion,.projection]
#guard modes "SELECT public.app(ROW(1,2))" == [.routine,.conversion]
#guard modes "SELECT app(a=>1)" == [.routine,.conversion]
#guard ((request "SELECT app(a=>1,b:=2)").map labels) == some ["a","b"]
#guard ((request "SELECT app(1) IS NULL").map (·.site)) == some .operand
#guard ((request "SELECT 1 WHERE app(1)").map (·.path)) == some ["app"]
#guard ((request "SELECT x()::numeric(10)").map (·.path)) == some ["x"]
#guard ((request "SELECT * FROM app(1) AS t(a,b,c)" true).map (minimum ·.site)) == some 3
#guard ((request "SELECT * FROM app(1) WITH ORDINALITY AS t(a,b,c)" true).map (minimum ·.site)) == some 2
#guard ((request "SELECT * FROM app(1) AS t(x int,y text)" true).map (·.site)) == some .member
#guard ((request "SELECT test(1,2147483648,true,NULL,'x',v)").map
  (fun r => r.arguments.map (fun a => input a.expression))) ==
  some [.int4,.int8,.boolean,.nullValue,.string,.pending]

private def columns (sql : String) : Option (List String) := do
  let .query q ← (Advanced.parse sql).toOption | none
  return (← ObligationLookup.project? q).columns.map (·.name)

#guard columns "SELECT '(1,0)'::tid as a, '(-1,1)'::tid as b" == some ["a","b"]
#guard (columns "SELECT '(4294967296,1)'::tid").isNone
#guard (columns "SELECT '(1,65536)'::tid").isNone
#guard (columns "SELECT '(1,0)'::other.tid").isNone
#guard columns "SELECT pg_my_temp_schema()::regnamespace" == some ["pg_my_temp_schema"]
#guard columns "SELECT pg_get_function_arg_default('pg_class'::regclass,0)" == some ["pg_get_function_arg_default"]
#guard (columns "SELECT pg_get_function_arg_default('absent'::regclass,0)").isNone
#guard (columns "SELECT pg_get_function_arg_default('pg_class'::regclass,1.5)").isNone
#guard (columns "SELECT pg_my_temp_schema()::other.regnamespace").isNone

private def joint := "{\"tables\":[],\"routineRegistry\":{\"searchPath\":[\"public\"],\"definitions\":[]},\"typeCatalog\":{\"searchPath\":[\"pg_catalog\",\"public\"],\"closedNamespaces\":[\"pg_catalog\",\"public\"],\"enums\":[],\"relations\":[]}}"

private def decision (schema sql code : String) : Option String := do
  let statement ← (Advanced.parse sql).toOption
  let cert ← JointLookup.check? schema code statement
  match (← JointLookup.summary cert.witness).decision with
  | .valid _ => return "valid"
  | .invalid reason _ => return reason

#guard decision joint "SELECT pg_stat_force_next_flush()" "function_signature" == some "valid"
#guard decision joint "SELECT * FROM f((SELECT a FROM absent))" "table_function_descriptor" ==
  some "select.missing_relation"
#guard decision joint "SELECT nextval('missing'::regclass)" "cast_type" == some "select.missing_regclass"
#guard decision joint "SELECT array_cat(ARRAY[1],ARRAY[2])" "function_signature" == some "valid"
#guard (decision (joint.replace "\"relations\":[]" "\"relations\":[{\"schema\":\"public\",\"name\":\"a\"}]")
  "SELECT pg_stat_force_next_flush()" "function_signature").isNone
#guard (decision (joint.replace "\"definitions\":[]" "\"definitions\":[\"CREATE FUNCTION public.f() RETURNS int LANGUAGE sql AS 'SELECT 1'\"]")
  "SELECT pg_stat_force_next_flush()" "function_signature").isNone
#guard (decision (joint.replace "\"closedNamespaces\":[\"pg_catalog\",\"public\"]" "\"closedNamespaces\":[\"public\"]")
  "SELECT pg_stat_force_next_flush()" "function_signature").isNone

end SQLean.Tests.SelectObligations
