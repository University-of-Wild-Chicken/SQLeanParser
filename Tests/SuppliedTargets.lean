import SQLean.SuppliedTargets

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

end SQLean.Tests.SuppliedTargets
