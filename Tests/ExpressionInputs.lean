import SQLean.AdvancedParser
import SQLean.InitialCatalog.QueryAnalysis

namespace SQLean.Tests.ExpressionInputs
open InitialCatalog.QueryAnalysis

private def analyze (reason sql : String) : String × List (String × Nat) := Id.run do
  let .ok (.query q) := Advanced.parse sql | return ("parse",[])
  let some c := check? reason q | return ("outside",[])
  match c.decision with
  | .error state => return (state,[])
  | .ok fields => return ("00000",fields)

private def code (reason sql : String) := (analyze reason sql).1

#guard analyze "function_signature" "SELECT f1(ROW(1,2))" == ("00000",[("f1",23)])
#guard analyze "function_signature" "SELECT f2(ROW(2,TRUE)) AS second" == ("00000",[("second",16)])
#guard analyze "pg_scalar_operands" "SELECT f1(ALL ROW(9,TRUE))" == ("00000",[("f1",23)])
#guard code "function_signature" "SELECT f1(ROW(NULL,2))" == "outside"
#guard code "function_signature" "SELECT f3(ROW(3,4))" == "outside"
#guard code "function_signature" "SELECT pg_catalog.f1(ROW(1,2))" == "outside"
#guard code "column_binding" "SELECT f1(ROW(1,2))" == "outside"
#guard code "namespace_alias" "SELECT 1 FROM pg_temp.not_here" == "42P01"
#guard code "pg_scalar_operands" "VALUES (new.*),(old.*)" == "42P01"
#guard code "pg_scalar_operands" "VALUES (1,old.*)" == "outside"
#guard code "function_signature" "SELECT CASE WHEN false THEN no_func('z') ELSE 'ok' END" == "42883"
#guard code "function_signature" "SELECT cardinality(2)" == "42883"
#guard code "function_signature" "SELECT cardinality(ARRAY[1])" == "outside"
#guard code "function_signature" "SELECT outer_fn(multirange(int4range(1,2),int4range(3,4)))" == "42883"
#guard code "function_signature" "SELECT array_cat(ARRAY[1],ARRAY['a'])" == "42883"
#guard code "function_signature" "SELECT f(array_append(ARRAY[x],y)) FROM (VALUES (1,true)) src(x,y)" == "42883"
#guard code "function_signature" "SELECT f(array_append(ARRAY[y],y)) FROM (VALUES (1,true)) src(x,y)" == "outside"
#guard code "geometric_input" "SELECT metric('(a,b)'::point,'(1,2)'::point)" == "22P02"
#guard code "geometric_input" "SELECT metric('(NaN,1)'::point)" == "outside"

#guard code "named_function_signature" "SELECT other.f(x=>2)" == "3F000"
#guard code "named_function_signature" "SELECT public.f(x=>NULL::absent_type)" == "42704"
#guard code "named_function_signature" "SELECT public.f(x=>NULL::numeric(8,3))" == "42883"
#guard code "named_function_signature" "SELECT f(x=>1,2)" == "42601"
#guard code "named_function_signature" "SELECT f(x=>1,2,NULL::absent_type)" == "42704"
#guard code "literal_input" "SELECT public.bounds('{[2147483640,2147483647)}'::int4multirange)" == "42883"
#guard code "literal_input" "SELECT public.bounds('{[2147483640,2147483648)}'::int4multirange)" == "outside"
#guard code "literal_input" "SELECT public.bounds('{[2147483640,2147483647]}'::int4multirange)" == "outside"
#guard analyze "literal_input" "SELECT array_dims('[-2147483648:-2147483647]={1,2}'::int[]) AS d" ==
  ("00000",[("d",25)])
#guard code "literal_input" "SELECT array_dims('[4:5]={1}'::int[])" == "outside"
#guard code "literal_input" "SELECT array_dims('[2147483647:2147483647]={1}'::int[])" == "outside"
#guard code "literal_input" "SELECT array_dims('[-2147483649:-2147483649]={2}'::int[])" == "outside"
#guard code "collation_environment" "SELECT 'x' = 'y' COLLATE missing_collation WHERE true" == "42704"
#guard code "collation_environment" "SELECT 'x' = 'y' COLLATE \"C\" WHERE true" == "outside"
#guard code "array_element_operator" "SELECT DISTINCT ARRAY['{}'::json] WHERE missing_function()" == "42883"
#guard code "array_element_operator" "SELECT DISTINCT ARRAY['{bad}'::json] WHERE missing_function()" == "outside"
#guard analyze "table_function_descriptor" "SELECT * FROM int4('3') AS t(v)" == ("00000",[("v",23)])
#guard code "table_function_descriptor" "SELECT * FROM int4('3x')" == "22P02"
#guard code "table_function_descriptor" "WITH x AS (SELECT 1) SELECT * FROM pg_partition_tree('x')" == "42P01"
#guard analyze "recursive_dependency" "WITH RECURSIVE t(x) AS (TABLE u),u(y) AS (SELECT 1) TABLE t" ==
  ("00000",[("x",23)])
#guard code "recursive_dependency" "WITH RECURSIVE a(v) AS (TABLE b), b(v) AS (VALUES(a())) TABLE a" == "42883"
#guard code "subscript_dimensions" "SELECT ('[]'::jsonb)[1][2][3][4][5][6][bad()]" == "42883"
#guard code "subscript_dimensions" "SELECT ('{bad}'::jsonb)[1][2][3][4][5][6][bad()]" == "22P02"
#guard code "subscript_dimensions" "SELECT (42)[true][1][1][1][1][1][bad()]" == "42804"

end SQLean.Tests.ExpressionInputs
