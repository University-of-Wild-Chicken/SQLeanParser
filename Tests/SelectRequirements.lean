import SQLean.AdvancedParser
import SQLean.SelectContract.RequirementLookup

namespace SQLean.Tests.SelectRequirements
open Advanced SelectContract.RequirementLookup

private def empty := "{\"tables\":[]}"
private def joint := "{\"tables\":[],\"routineRegistry\":{\"searchPath\":[\"public\"],\"definitions\":[]},\"typeCatalog\":{\"searchPath\":[\"pg_catalog\",\"public\"],\"closedNamespaces\":[\"pg_catalog\",\"public\"],\"enums\":[],\"relations\":[]}}"
private def registry := "{\"tables\":[],\"routineRegistry\":{\"searchPath\":[\"public\"],\"definitions\":[]}}"
private def types := "{\"tables\":[],\"typeCatalog\":{\"searchPath\":[\"pg_catalog\",\"public\"],\"closedNamespaces\":[\"pg_catalog\",\"public\"],\"enums\":[],\"relations\":[]}}"
private def openPath := "{\"tables\":[],\"routineRegistry\":{\"searchPath\":[\"public\"],\"definitions\":[]},\"typeCatalog\":{\"searchPath\":[\"pg_catalog\",\"public\"],\"closedNamespaces\":[\"pg_catalog\"],\"enums\":[],\"relations\":[]}}"
private def shadow := "{\"tables\":[],\"routineRegistry\":{\"searchPath\":[\"public\"],\"definitions\":[]},\"typeCatalog\":{\"searchPath\":[\"pg_catalog\",\"public\"],\"closedNamespaces\":[\"pg_catalog\",\"public\"],\"enums\":[],\"relations\":[],\"otherTypes\":[{\"schema\":\"public\",\"name\":\"demo\"}]}}"
private def partialPath := "{\"tables\":[],\"routineRegistry\":{\"searchPath\":[\"other\",\"public\"],\"definitions\":[]},\"typeCatalog\":{\"searchPath\":[\"pg_catalog\",\"public\"],\"closedNamespaces\":[\"pg_catalog\",\"public\"],\"enums\":[],\"relations\":[]}}"
private def defined := "{\"tables\":[],\"routineRegistry\":{\"searchPath\":[\"public\"],\"definitions\":[\"CREATE FUNCTION public.demo(a integer) RETURNS integer LANGUAGE sql AS 'SELECT $1'\"]},\"typeCatalog\":{\"searchPath\":[\"pg_catalog\",\"public\"],\"closedNamespaces\":[\"pg_catalog\",\"public\"],\"enums\":[],\"relations\":[]}}"

private def issue (schema sql : String) : Option String := do
  match ← (Advanced.parse sql).toOption with
  | .query q =>
    if (conflict? schema q).isSome then return "recursive-collation"
    return (← check? schema q).issue.1
  | .mutationTree t =>
    if (mutation? schema t).isSome then return "recursive-write"
    none
  | _ => none

#guard issue empty "WITH RECURSIVE f(x) AS (SELECT v FROM (VALUES('a' COLLATE \"a\"),('b')) t(v)\n UNION ALL SELECT x COLLATE \"b\" FROM f) TABLE f" == some "recursive-collation"
#guard (issue empty "WITH RECURSIVE f(x) AS (SELECT v FROM (VALUES('a' COLLATE \"a\"),('b')) t(v)\n UNION ALL SELECT x COLLATE \"a\" FROM f) TABLE f").isNone
#guard (issue empty "WITH RECURSIVE f(x) AS (SELECT v FROM (VALUES('a' COLLATE \"a\"),('b')) t(v)\n UNION ALL SELECT x COLLATE \"b\" FROM public.f) TABLE f").isNone
#guard (issue empty "WITH f(x) AS (SELECT v FROM (VALUES('a' COLLATE \"a\"),('b')) t(v)\n UNION ALL SELECT x COLLATE \"b\" FROM f) TABLE f").isNone
#guard (issue empty "WITH RECURSIVE f(x) AS (SELECT v FROM (VALUES('a' COLLATE \"a\"),('b')) t(v)\n UNION ALL SELECT x COLLATE public.\"b\" FROM f) TABLE f").isNone
#guard issue empty "WITH RECURSIVE u AS (WITH v AS (TABLE u) DELETE FROM log RETURNING id) TABLE u" == some "recursive-write"
#guard (issue empty "WITH RECURSIVE u AS (WITH v AS (TABLE app.u) DELETE FROM log RETURNING id) TABLE u").isNone
#guard (issue empty "WITH u AS (WITH v AS (TABLE u) DELETE FROM log RETURNING id) TABLE u").isNone
#guard (issue empty "WITH RECURSIVE u AS (WITH RECURSIVE v AS (TABLE u) DELETE FROM log RETURNING id) TABLE u").isNone
#guard issue joint "SELECT demo(DISTINCT 1)" == some "select.required_function"
#guard issue joint "SELECT demo(1 ORDER BY 1)" == some "select.required_function"
#guard issue joint "SELECT demo(1) WITHIN GROUP (ORDER BY 2)" == some "select.required_function"
#guard issue joint "SELECT demo(VARIADIC ARRAY[1])" == some "select.required_function"
#guard issue joint "SELECT demo(1) FILTER (WHERE true)" == some "select.required_function"
#guard issue joint "SELECT demo('x'::bytea)" == some "select.required_function"
#guard issue joint "SELECT demo(ARRAY(SELECT 1))" == some "select.required_function"
#guard issue joint "SELECT demo(v) FROM (VALUES(1),(2)) s(v)" == some "select.required_function"
#guard issue joint "SELECT demo(v) FROM (VALUES(1,2),(3,4)) s(a,v)" == some "select.required_function"
#guard issue joint "SELECT demo(v) FROM (VALUES(ARRAY[1])) s(v)" == some "select.required_function"
#guard issue joint "SELECT 'DeMo'::regproc" == some "select.required_procedure"
#guard issue joint "SELECT 'demo()'::regprocedure::oid" == some "select.required_procedure"
#guard issue joint "SELECT pg_get_functiondef('Demo'::regproc)" == some "select.required_procedure"
#guard issue joint "SELECT lower(demo(1))" == some "select.required_call"
#guard issue joint "SELECT nextval('absent')" == some "select.required_relation"
#guard issue joint "SELECT 1::demo" == some "select.required_type"
#guard (issue joint "SELECT f1(ALL ROW(1,2))").isNone
#guard (issue joint "SELECT app.demo(1 ORDER BY 1)").isNone
#guard (issue joint "SELECT demo(ROW(1,2))").isNone
#guard (issue joint "SELECT demo(v) FROM (VALUES (ROW(1,2))) t(v)").isNone
#guard (issue joint "SELECT pg_get_functiondef('public.demo'::regproc)").isNone
#guard (issue joint "SELECT 'demo(integer)'::regprocedure").isNone
#guard (issue joint "SELECT '1234'::regproc").isNone
#guard (issue joint "SELECT 'pg_class'::regclass").isNone
#guard (issue joint "SELECT 'lower(text)'::regprocedure").isNone
#guard (issue empty "SELECT demo(DISTINCT 1)").isNone
#guard (issue types "SELECT demo(DISTINCT 1)").isNone
#guard (issue registry "SELECT demo(DISTINCT 1)").isNone
#guard (issue shadow "SELECT demo(DISTINCT 1)").isNone
#guard (issue openPath "SELECT demo(DISTINCT 1)").isNone
#guard (issue partialPath "SELECT demo(DISTINCT 1)").isNone
#guard (issue defined "SELECT demo(DISTINCT 1)").isNone
#guard (issue shadow "SELECT 1::demo").isNone
#guard (issue defined "SELECT 'demo'::regproc").isNone

end SQLean.Tests.SelectRequirements
