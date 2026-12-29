import SQLean.RoutineContract.PolymorphicExplain

namespace SQLean.Tests.PolymorphicExplain
open Advanced RoutineContract PolymorphicExplain
open Lean (Json toJson)

private def fn (mode : String) :=
  "CREATE FUNCTION public.emit(a anyarray) RETURNS SETOF record LANGUAGE SQL " ++ mode ++
  " AS $$ SELECT i AS idx, $1[i] AS val FROM generate_subscripts($1,1) i $$"

private def run (sql : String) (mode := "IMMUTABLE") (definition := fn mode) : Option String := do
  let .ok (.routine r) := Advanced.parse definition | none
  let registry := Json.mkObj [("searchPath",toJson ["public"]),("definitions",toJson [definition])]
  let ctx := Json.mkObj [("tables",.arr #[]),("routineRegistry",registry),("routineNamedCall",toJson sql)]
  let c ← PolymorphicExplain.check? r ctx sql
  if let some e := c.result.issue then return c.result.stage ++ "/" ++ e.code
  let some [col] := c.result.output | none
  return col.name ++ "/" ++ col.type.name

private def bad := "SELECT * FROM emit(ARRAY['one']) t(i point,v text)"
private def good := "SELECT * FROM emit(ARRAY['one']) t(i numeric(4,2),v text)"

#guard run ("EXPLAIN (VERBOSE, COSTS OFF) " ++ good) == some "QUERY PLAN/text"
#guard run ("EXPLAIN (FORMAT JSON) " ++ good) "STRICT IMMUTABLE" == some "QUERY PLAN/json"
#guard run ("EXPLAIN " ++ bad) == some "sql-inlining/postgresql.42P13"
#guard run ("EXPLAIN " ++ bad) "STRICT IMMUTABLE" == some "QUERY PLAN/text"
#guard run ("EXPLAIN " ++ bad) "VOLATILE" == some "QUERY PLAN/text"
#guard run ("EXPLAIN " ++ bad) "STABLE" == some "sql-inlining/postgresql.42P13"
#guard run ("EXPLAIN " ++ bad) "IMMUTABLE SECURITY DEFINER" == some "QUERY PLAN/text"
#guard run ("EXPLAIN (WAL) " ++ bad) == some "explain-options/postgresql.22023"
#guard run ("EXPLAIN (unknown_option) " ++ bad) == some "explain-options/postgresql.42601"
#guard run "EXPLAIN (WAL) SELECT * FROM emit(ARRAY[1])" == some "range-binding/postgresql.42601"
#guard run "EXPLAIN (WAL) SELECT * FROM emit(NULL)" == some "argument-resolution/postgresql.42804"
#guard run "EXPLAIN (WAL) SELECT * FROM emit(1)" == some "candidate-lookup/postgresql.42883"
#guard run "EXPLAIN SELECT * FROM emit(ARRAY[1]) t(i int)" == some "sql-inlining/postgresql.42P13"
#guard run "EXPLAIN SELECT * FROM emit(ARRAY[1]) t(i int,i int)" == some "range-binding/postgresql.42701"
#guard run "EXPLAIN SELECT * FROM ROWS FROM (emit(ARRAY[1]) AS (i point,v text)) WITH ORDINALITY"
  == some "QUERY PLAN/text"
#guard run ("EXPLAIN ANALYZE " ++ good) == none
#guard run ("EXPLAIN " ++ good ++ " WHERE false") == none
#guard run ("EXPLAIN " ++ good ++ "; SELECT 1") == none

#guard run "EXPLAIN SELECT v AS item,t.i FROM emit(ARRAY[1]) t(i int,v int)" == some "QUERY PLAN/text"
#guard run "EXPLAIN (WAL) SELECT missing FROM emit(ARRAY[1]) t(i point,v text)"
  == some "projection/postgresql.42703"
#guard run "EXPLAIN SELECT * FROM emit(ARRAY[random()]) t(i int,v int)" == none
#guard run "EXPLAIN SELECT * FROM emit(ARRAY[(SELECT 1)]) t(i int,v int)" == none
#guard run "EXPLAIN SELECT * FROM emit(ARRAY[1])" "IMMUTABLE"
  "CREATE FUNCTION public.emit(a anyarray DEFAULT NULL) RETURNS SETOF anyarray AS 'SELECT a' LANGUAGE SQL"
  == none

end SQLean.Tests.PolymorphicExplain
