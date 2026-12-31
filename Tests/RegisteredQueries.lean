import SQLean.RoutineContract.RegisteredOverload
import SQLean.RoutineContract.RegisteredRange
import SQLean.RoutineContract.RegisteredValues
import SQLean.RoutineContract.RegisteredExplain

namespace SQLean.Tests.RegisteredQueries
open Advanced RoutineContract
open Lean (Json toJson)

private def catalog (programs : List String) :=
  let registry := Json.mkObj [("searchPath",toJson ["public"]),("definitions",toJson programs)]
  (Json.mkObj [("tables",.arr #[]),("routineRegistry",registry)]).compress

private def echoing := "CREATE FUNCTION public.echoing(x anyelement) RETURNS anyelement " ++
  "STRICT LANGUAGE SQL AS 'SELECT x'"
private def sum3 := "CREATE FUNCTION public.sum3(anyelement,anyelement,anyelement) " ++
  "RETURNS anyelement STRICT LANGUAGE SQL AS 'SELECT $1 + $2 + $3'"

private def runValues (sql : String) (defs := [echoing]) : Option (String × List String) := do
  let .ok (.query q) := Advanced.parse sql | none
  let ⟨_,req,result⟩ ← RegisteredValues.check? (catalog defs) sql q
  let rows := req.batch.entries.map fun e => e.action.map NamedArguments.MixedValues.actionName |>.getD "-"
  if let some issue := result.issue then return (issue.code,rows)
  let [c] := result.columns | none
  return (c.name ++ "/" ++ UnknownArguments.label c.type.base,rows)

private def mixed := "SELECT echoing(v.x) AS result FROM (VALUES (NULL),(2),(3::bigint)) AS v(x)"
#guard runValues mixed == some ("result/bigint",["returnNull","enterBody","enterBody"])
#guard runValues (mixed.replace "echoing(v.x)" "public.echoing(x => v.x)") ==
  some ("result/bigint",["returnNull","enterBody","enterBody"])
#guard runValues "SELECT echoing(x) FROM (VALUES (NULL),(NULL)) AS v(x)" ==
  some ("echoing/text",["returnNull","returnNull"])
#guard runValues "SELECT sum3(a,b,a) FROM (VALUES (NULL,true),(false,NULL)) AS v(a,b)" [sum3] ==
  some ("postgresql.42883",["returnNull","returnNull"])
#guard runValues "SELECT sum3(a,b,NULL) FROM (VALUES (NULL,true),(false,NULL)) AS v(a,b)" [sum3] ==
  some ("sum3/boolean",["returnNull","returnNull"])
#guard runValues mixed [echoing,echoing] == none
#guard runValues (mixed.replace "v.x" "bad.x") == none
#guard runValues (mixed ++ " WHERE false") == none
#guard runValues (mixed ++ " LIMIT 0") == none
#guard runValues (mixed.replace "echoing" "other.echoing") == none

example (q : RegisteredValues.Request doc query) (f : RegisteredValues.Frame q)
    (b : RegisteredValues.Body f) (needed : ∃ e ∈ q.batch.entries, e.action = some .enterBody) :
    Certificate .basicV37 [] q.installed.routine (TargetList.caller f.types) := by
  obtain ⟨e,h,runs⟩ := needed
  exact b.reached e h runs

private def emit := "CREATE FUNCTION public.emit(a anyarray) RETURNS SETOF record LANGUAGE SQL " ++
  "IMMUTABLE AS $$ SELECT i AS idx, $1[i] AS val FROM generate_subscripts($1,1) i $$"
private def plan (sql : String) (defs := [emit]) : Option String := do
  let .ok (.explain opts q) := Advanced.parse sql | none
  let ⟨_,d⟩ ← RegisteredExplain.check? (catalog defs) sql opts q
  if let some e := d.checked.result.issue then return d.checked.result.stage ++ "/" ++ e.code
  let some [col] := d.checked.result.output | none
  return col.name ++ "/" ++ col.type.name

private def child := "SELECT * FROM emit(ARRAY['one']) AS t(i int,v text)"
#guard plan ("EXPLAIN " ++ child) == some "QUERY PLAN/text"
#guard plan ("EXPLAIN (FORMAT JSON) " ++ child.replace "emit" "public.emit") == some "QUERY PLAN/json"
#guard plan ("EXPLAIN (WAL) " ++ child) == some "explain-options/postgresql.22023"
#guard plan ("EXPLAIN (WAL) " ++ child.replace "*" "missing") == some "projection/postgresql.42703"
#guard plan ("EXPLAIN " ++ child.replace "i int" "i point") == some "sql-inlining/postgresql.42P13"
#guard plan ("EXPLAIN ANALYZE " ++ child) == none
#guard plan ("EXPLAIN " ++ child) [emit,emit] == none
#guard plan ("EXPLAIN " ++ child.replace "emit" "other.emit") == none
#guard plan ("EXPLAIN " ++ child ++ " WHERE false") == none

private def inspectRange (sql : String) : Option String := do
  let .ok (.query q) := Advanced.parse sql | none
  let ⟨_,_,d⟩ ← RegisteredRange.check? (catalog [emit]) sql q
  return (d.issue.map (·.code)).getD "ok"

#guard inspectRange child == some "ok"
#guard inspectRange (child.replace "i int" "i point") == some "postgresql.42P13"
#guard inspectRange ((child.replace "i int" "i point").replace "*" "missing") == some "postgresql.42703"

private def concatDecl := "CREATE FUNCTION public.concat(text, VARIADIC anyarray) RETURNS text " ++
  "IMMUTABLE STRICT LANGUAGE SQL AS 'SELECT array_to_string($2,$1)'"

private def pick (sql : String) (defs := [concatDecl]) : Option String := do
  let .ok (.query q) := Advanced.parse sql | none
  let ⟨_,_,_,d⟩ ← RegisteredOverload.check? (catalog defs) sql q
  if let some e := d.issue then return e.code
  match d with
  | .builtin .. => return "stock"
  | .user .. => return "public"
  | _ => none

#guard pick "SELECT concat(','::text)" == some "stock"
#guard pick "SELECT concat(','::text,1)" == some "public"
#guard pick "SELECT concat(','::text,1,2::bigint)" == some "stock"
#guard pick "SELECT concat(','::text,NULL)" == some "postgresql.42804"
#guard pick "SELECT concat(','::text,VARIADIC ARRAY[1])" == some "public"
#guard pick "SELECT concat(','::text,VARIADIC 1)" == some "postgresql.42883"
#guard pick "SELECT concat(missing => 1)" == some "postgresql.42883"
#guard pick "SELECT concat(x,VARIADIC a) FROM (VALUES ('a'::text,ARRAY[1]),(NULL,NULL)) v(x,a)" ==
  some "public"
#guard pick "SELECT concat(','::text,1)" [concatDecl,concatDecl] == none
#guard pick "SELECT public.concat(','::text,1)" == none
#guard pick "SELECT concat(','::text,1) WHERE false" == none

end SQLean.Tests.RegisteredQueries
