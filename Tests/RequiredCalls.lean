import SQLean.SelectContract.RequiredCallLookup
import SQLean.AdvancedParser

namespace SQLean.Tests.RequiredCalls
open Advanced SelectContract.RequiredCallLookup

private def empty := "{\"tables\":[]}"
private def reg := "{\"tables\":[],\"routineRegistry\":{\"searchPath\":[\"public\"],\"definitions\":[]}}"
private def visible := "{\"tables\":[],\"routineRegistry\":{\"searchPath\":[\"public\"],\"definitions\":[\"CREATE FUNCTION public.app_demo(a text) RETURNS text LANGUAGE sql AS 'SELECT $1'\"]}}"
private def alternate := "{\"tables\":[],\"routineRegistry\":{\"searchPath\":[\"app\",\"public\"],\"definitions\":[]}}"

private def recursiveStatus (schema sql : String) : Option (List Name) := do
  let .query q ← (Advanced.parse sql).toOption | none
  let c ← recursive? schema q
  match c.result with
  | .cycle a b _ => return ["cycle",a,b]
  | .count a _ => return ["aggregate",a]
  | .forward a b output _ => return ["order",a,b] ++ output.map (·.name)

private def missing (schema sql : String) : Option Name := do
  let .query q ← (Advanced.parse sql).toOption | none
  let r ← check? schema q
  match r.miss.reason with
  | .routine n => return n
  | .relation _ n _ => return n

#guard recursiveStatus empty
  "WITH RECURSIVE x(i) AS (SELECT * FROM y UNION ALL SELECT i+1 FROM x WHERE i<3), y(i) AS (VALUES(1)) TABLE x" ==
    some ["order","y","x","i"]
#guard recursiveStatus empty "WITH RECURSIVE a(v) AS (TABLE b), b(v) AS (TABLE a) TABLE b" ==
  some ["cycle","a","b"]
#guard recursiveStatus empty "WITH RECURSIVE a(v) AS (SELECT 1 UNION ALL SELECT count(*) FROM a) TABLE a" ==
  some ["aggregate","a"]
#guard (recursiveStatus empty "WITH RECURSIVE a(v) AS (SELECT 1 UNION ALL SELECT sum(v) FROM a) TABLE a").isNone
#guard (recursiveStatus empty "WITH RECURSIVE a AS (TABLE public.b), b AS (TABLE a) TABLE b").isNone
#guard (recursiveStatus empty "WITH a AS (TABLE b), b AS (TABLE a) TABLE b").isNone
#guard (recursiveStatus empty "WITH RECURSIVE a AS (TABLE b), b AS (VALUES(f())) TABLE a").isNone
#guard (recursiveStatus empty "WITH RECURSIVE a AS (TABLE b), b AS (VALUES(1)) SELECT absent FROM a").isNone
#guard (recursiveStatus empty "WITH RECURSIVE a AS (WITH b AS (VALUES(1)) TABLE b), b AS (TABLE a) TABLE a").isNone

#guard missing reg "SELECT lower(app_demo('hello'))" == some "app_demo"
#guard missing reg "SELECT CASE WHEN false THEN app_demo('x') END" == some "app_demo"
#guard missing reg "SELECT coalesce(app_demo('x'),'y')" == some "app_demo"
#guard missing reg "SELECT app_demo(a=>'x') IN ('test')" == some "app_demo"
#guard missing reg "SELECT * FROM demo(int4range(1,2))" == some "demo"
#guard missing reg "SELECT * FROM ROWS FROM(generate_series(1,2),demo())" == some "demo"
#guard missing reg "WITH a AS (SELECT missing_fn(1,2)) SELECT 1" == some "missing_fn"
#guard missing reg "SELECT nextval('missing')" == some "missing"
#guard missing reg "SELECT pg_relation_size('public.t') > 1" == some "t"
#guard (missing reg "SELECT nextval('pg_class')").isNone
#guard (missing reg "SELECT nextval('pg_temp.t')").isNone
#guard (missing reg "SELECT nextval('1234')").isNone
#guard (missing reg "SELECT app_demo(ROW(1,2))").isNone
#guard (missing reg "SELECT app_demo(ROW(1)::custom)").isNone
#guard (missing reg "SELECT other.app_demo(2)").isNone
#guard (missing reg "SELECT int4('1')").isNone
#guard (missing alternate "SELECT lower(app_demo('x'))").isNone
#guard (missing visible "SELECT lower(app_demo('x'))").isNone
#guard (missing empty "SELECT nextval('missing')").isNone
#guard (missing empty "SELECT lower(app_demo('x'))").isNone

end SQLean.Tests.RequiredCalls
