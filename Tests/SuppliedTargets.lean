import SQLean.SuppliedTargets
import SQLean.SuppliedStockRemoval

namespace SQLean.Tests.SuppliedTargets

private def outcome (schema sql : String) : Option SQLean.SuppliedTargets.Outcome := do
  let c ← SQLean.SuppliedTargets.parsePostgreSQL? schema sql
  return c.outcome

private def tables :=
  r#"[{"name":"onek","columns":[{"name":"unique1","type":"int"}]},
      {"name":"int4_tbl","schema":"public","exposeUnqualified":true,"columns":[{"name":"f1","type":"int"}]}]"#
private def registry := r#","routineRegistry":{"searchPath":["public"],"definitions":[]}"#
private def snapshot (rows : String) (extra := "") := "{\"tables\":" ++ rows ++ registry ++ extra ++ "}"
private def closed := snapshot tables
private def bare := "{\"tables\":" ++ tables ++ "}"

-- The regression names the argument. Its type is the implicit public row type.
private def rowDrop := "drop function f_field_select(t onek);"
#guard outcome closed rowDrop == some .missingRoutine
#guard outcome closed "DROP FUNCTION IF EXISTS f_field_select(t onek)" == some .skippedRoutine
#guard outcome closed "DROP FUNCTION public.f_field_select(t public.onek)" == some .missingRoutine
#guard outcome closed "DROP ROUTINE IF EXISTS f_field_select(int4_tbl)" == some .skippedRoutine
#guard outcome closed "DROP PROCEDURE missing_proc(IN t onek, IN n int, IN msg text)" == some .missingRoutine
#guard outcome closed "DROP FUNCTION f_field_select(onek), other_fn(text)" == some .missingRoutine
#guard outcome closed "DROP FUNCTION IF EXISTS other_fn(int), public.f_field_select(public.onek)" ==
  some .skippedRoutine

private def large (n : Nat) := "large_fn(" ++ String.intercalate "," (List.replicate n "onek") ++ ")"
#guard outcome closed ("DROP FUNCTION " ++ large 100) == some .missingRoutine
#guard outcome closed ("DROP FUNCTION " ++ large 101) == some .tooManyArguments
#guard outcome closed ("DROP FUNCTION first_fn(onek), " ++ large 101) == some .missingRoutine
#guard outcome closed ("DROP FUNCTION IF EXISTS first_fn(onek), " ++ large 101) == some .tooManyArguments

-- A closed routine registry does not close the type namespace. Require a known
-- signature at every target, including those after a guarded miss.
#guard outcome closed "DROP FUNCTION f_field_select" == none
#guard outcome closed "DROP FUNCTION f_field_select()" == none
#guard outcome closed "DROP FUNCTION f_field_select(int, text)" == none
#guard outcome closed "DROP FUNCTION f_field_select(t unknown_row)" == none
#guard outcome closed "DROP FUNCTION f_field_select(onek, unknown_type)" == none
#guard outcome closed "DROP FUNCTION IF EXISTS f_field_select(onek), other_fn(unknown_type)" == none
#guard outcome closed "DROP FUNCTION IF EXISTS f_field_select(onek), other_fn" == none
#guard outcome closed "DROP FUNCTION f_field_select(other.onek)" == none
#guard outcome closed "DROP FUNCTION other.f_field_select(onek)" == none
#guard outcome closed "DROP FUNCTION abs(onek)" == none
#guard outcome closed "DROP PROCEDURE missing_proc(INOUT t onek)" == none

-- The missing event relation is checked before the rule action.
private def rule := "CREATE RULE r7 AS ON DELETE TO rules_src DO INSTEAD INSERT INTO int4_tbl VALUES (0)"
private def policy := "CREATE POLICY visible ON public.rules_src USING (true)"
#guard outcome closed rule == some .missingRule
#guard outcome closed policy == some .missingPolicy
#guard outcome closed "ALTER POLICY visible ON rules_src USING (true)" == some .missingPolicy
#guard outcome closed "CREATE RULE r7 AS ON DELETE TO onek DO INSTEAD NOTHING" == none
#guard outcome closed "CREATE POLICY visible ON public.int4_tbl USING (true)" == none
#guard outcome closed "CREATE RULE r7 AS ON DELETE TO pg_class DO INSTEAD NOTHING" == none
#guard outcome closed "CREATE POLICY visible ON pg_temp.rules_src USING (true)" == none

-- Other catalog shapes are left to their own checks.
#guard outcome bare rowDrop == none
#guard outcome bare rule == none
#guard outcome (snapshot "[]") policy == none
#guard outcome (snapshot tables r#","unknown":true"#) rowDrop == none
#guard outcome (snapshot tables r#","policyState":[]"#) policy == none
#guard outcome (closed.replace "[\"public\"]" "[\"other\"]") rowDrop == none
#guard outcome (closed.replace "[]" r#"["CREATE FUNCTION public.extra_fn() RETURNS int LANGUAGE sql AS 'SELECT 1'"]"#)
  rowDrop == none
#guard outcome (closed.replace "[]" r#"[],"dropConditions":{"mayDropAll":true,"noDependents":true}"#) rule == none
#guard outcome (snapshot (tables.replace "\"exposeUnqualified\":true" "\"exposeUnqualified\":false")) rule == none
#guard outcome (snapshot (tables.replace "\"public\"" "\"other\"")) rowDrop == none
#guard outcome (snapshot (tables.replace "\"unique1\"" "\"ctid\"")) policy == none

private def stock (schema sql : String) : Option (Bool × String × List Nat) := do
  let c ← SuppliedStockRemoval.parsePostgreSQL? schema sql
  match c.evidence with
  | .missing r .. => return (false,r.identity.name,r.identity.inputOids)
  | .skipped r .. => return (true,r.identity.name,r.identity.inputOids)

-- Bind the stored OIDs for both AST representations. Argument names and
-- variadic notation do not turn DROP into a polymorphic expression call.
private def polymorphic := "DROP FUNCTION f1(anyelement)"
#guard stock (snapshot "[]") polymorphic == some (false,"f1",[2283])
#guard stock closed "DROP FUNCTION public.dup(IN p pg_catalog.anycompatiblerange)" ==
  some (false,"dup",[5080])
#guard stock closed "DROP FUNCTION IF EXISTS least_accum(anyelement, VARIADIC anyarray) CASCADE" ==
  some (true,"least_accum",[2283,2277])
#guard stock closed "DROP FUNCTION anyctest(VARIADIC anycompatiblearray)" ==
  some (false,"anyctest",[5078])
#guard stock closed "DROP FUNCTION concat(text,anyarray)" == some (false,"concat",[25,2277])
#guard stock closed "DROP FUNCTION IF EXISTS public.concat(text,anyarray)" ==
  some (true,"concat",[25,2277])
#guard stock closed "DROP FUNCTION customcontsel(internal,oid,internal,int)" ==
  some (false,"customcontsel",[2281,26,2281,23])
#guard stock closed "DROP FUNCTION dummy_hashint4(a int4, seed int8)" ==
  some (false,"dummy_hashint4",[23,20])
#guard stock closed "DROP FUNCTION invert(x float8)" == some (false,"invert",[701])
#guard stock closed "DROP FUNCTION z(record,cstring,regclass)" == some (false,"z",[2249,2275,2205])

-- Mode projection uses every input once, regardless of output placement.
#guard stock closed "DROP FUNCTION mix(IN f1 int, INOUT f2 int)" == some (false,"mix",[23,23])
#guard stock closed "DROP FUNCTION expose(IN a int, OUT b int, OUT text)" ==
  some (false,"expose",[23])
#guard stock closed "DROP PROCEDURE IF EXISTS process(OUT int, int, int)" ==
  some (true,"process",[23,23])
#guard stock closed "DROP FUNCTION consume(VARIADIC a int[])" == some (false,"consume",[1007])
#guard stock closed "DROP FUNCTION f1(OUT a app_type, IN b int)" == none
#guard stock closed "DROP FUNCTION f1(VARIADIC int[], int)" == none
#guard stock closed "DROP PROCEDURE f1(OUT int, anyelement)" == none

-- Unknown types, unresolved signatures, and installed or uncertain
-- overloads are outside this exact-miss certificate, even with IF EXISTS.
#guard stock closed "DROP FUNCTION unnest(anyarray)" == none
#guard stock closed "DROP FUNCTION public.unnest(anyarray)" == none
#guard stock closed "DROP FUNCTION pg_catalog.concat(text,anyarray)" == none
#guard stock closed "DROP FUNCTION concat(\"any\")" == none
#guard stock closed "DROP FUNCTION IF EXISTS f1(anyelement,app_type)" == none
#guard stock closed "DROP FUNCTION f1(public.anyarray)" == none
#guard stock closed "DROP FUNCTION f1(anyelement[])" == none
#guard stock closed "DROP FUNCTION f1(OUT p anyelement)" == none
#guard stock closed "DROP FUNCTION f1(INOUT p anyelement)" == none
#guard stock closed "DROP FUNCTION f1(VARIADIC anyarray, text)" == none
#guard stock closed "DROP FUNCTION f1(VARIADIC anyelement)" == none
#guard stock closed "DROP FUNCTION f1(anyelement), f2(anyelement)" == none
#guard stock closed "DROP PROCEDURE f1(anyelement)" == none
#guard stock closed "DROP ROUTINE f1(anyelement)" == none
#guard stock closed "DROP FUNCTION other.f1(anyelement)" == none
#guard stock closed "DROP FUNCTION f1(int,text)" == none
#guard stock closed "DROP FUNCTION f1" == none
#guard stock closed ("DROP FUNCTION f1(" ++ String.intercalate "," (List.replicate 101 "anyarray") ++ ")") == none
#guard stock bare polymorphic == none
#guard stock (snapshot tables r#","rawModeVariables":[]"#) polymorphic == none
#guard stock (closed.replace "[\"public\"]" "[\"other\"]") polymorphic == none
#guard stock (closed.replace "[]" r#"["CREATE FUNCTION public.f1(anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT $1'"]"#)
  polymorphic == none
#guard stock (closed.replace "[]" r#"[],"dropConditions":{"mayDropAll":true,"noDependents":true}"#)
  polymorphic == none

end SQLean.Tests.SuppliedTargets
