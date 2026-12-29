import SQLean.InitialCatalog.ContextRoutines

namespace SQLean.Tests.ContextRoutines
open InitialCatalog.ContextRoutines

private def decision (reason sql : String) : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  let some c := check? reason stmt | return "outside"
  if let some d := c.issue then return c.outcome.rule ++ " " ++ d.code
  if c.unchanged then return "skipped"
  let some row := c.outcome.row | return "missing row"
  if row.language != 12 || row.args != [2281] || row.result != 269 || row.setResult then
    return "wrong header"
  return row.schema ++ "." ++ row.name ++ " " ++ row.source

#guard decision "routine_property.state" "ALTER PROCEDURE unmade() SECURITY INVOKER" ==
  "procedure-lookup postgresql.42883"
#guard decision "routine_property.state" "ALTER PROCEDURE unmade(text) SECURITY DEFINER" ==
  "procedure-lookup postgresql.42883"
#guard decision "routine_property.state" "ALTER FUNCTION unmade(text) SECURITY DEFINER" == "outside"
#guard decision "language_routine.catalog"
  "CREATE FUNCTION f(int) RETURNS int LANGUAGE no_such_language AS 'arbitrary text'" ==
  "language-lookup postgresql.42704"
#guard decision "language_routine.catalog"
  "CREATE FUNCTION f(int) RETURNS int LANGUAGE plpgsql AS 'BEGIN RETURN 1; END;'" == "outside"

-- An independent integer literal is checkable even though no catalog row can be registered.
#guard decision "routine_signature"
  "CREATE FUNCTION public.hpp(no_row_type, int DEFAULT 7) RETURNS int LANGUAGE sql RETURN 42" ==
  "input-type postgresql.42704"
#guard decision "routine_signature"
  "CREATE FUNCTION hpp(no_row_type, variadic int[]) RETURNS int LANGUAGE sql RETURN 1" ==
  "input-type postgresql.42704"
#guard decision "routine_signature"
  "CREATE FUNCTION hpp(pg_class, variadic int[]) RETURNS int LANGUAGE sql RETURN 1" == "outside"
#guard decision "routine_signature"
  "CREATE FUNCTION hpp(no_row_type, variadic int[]) RETURNS int LANGUAGE sql RETURN $1" == "outside"
#guard decision "routine_signature"
  "CREATE FUNCTION hpp(no_row_type, variadic int[]) RETURNS int LANGUAGE sql RETURN 2147483648" == "outside"

-- A registered internal symbol, matching both input and handler result, is required.
#guard decision "language_routine.catalog"
  "CREATE FUNCTION public.alias_fn(internal) RETURNS table_am_handler LANGUAGE internal AS 'heap_tableam_handler'" ==
  "public.alias_fn heap_tableam_handler"
#guard decision "language_routine.catalog"
  "CREATE FUNCTION alias_fn(int) RETURNS table_am_handler LANGUAGE internal AS 'heap_tableam_handler'" == "outside"
#guard decision "language_routine.catalog"
  "CREATE FUNCTION alias_fn(internal) RETURNS table_am_handler LANGUAGE internal AS 'unregistered'" == "outside"
#guard decision "language_routine.catalog"
  "CREATE FUNCTION alias_fn(internal) RETURNS int LANGUAGE internal AS 'heap_tableam_handler'" == "outside"
#guard decision "language_routine.catalog"
  "CREATE FUNCTION f() RETURNS void LANGUAGE sql AS $$CREATE EXTENSION demo FROM '1'$$" ==
  "sql-utility postgresql.0A000"
#guard decision "language_routine.catalog"
  "CREATE FUNCTION f() RETURNS void LANGUAGE sql AS $$CREATE EXTENSION demo$$" == "outside"

#guard decision "call_environment" "DROP FUNCTION IF EXISTS missing_ns.f(int)" == "skipped"
#guard decision "call_environment" "DROP FUNCTION IF EXISTS f(unknown_type)" == "skipped"
#guard decision "call_environment" "DROP FUNCTION f(unknown_type)" == "outside"
#guard decision "routine_drop.catalog" "DROP FUNCTION left, no_such_fn" ==
  "target-order postgresql.42883"
#guard decision "routine_drop.catalog" "DROP FUNCTION abs, no_such_fn" == "outside"
#guard decision "routine_drop.catalog" "DROP FUNCTION left, right" == "outside"
#guard decision "routine_drop.catalog" "DROP FUNCTION f(no_such_rel.k%TYPE)" ==
  "column-type postgresql.42P01"
#guard decision "routine_drop.catalog" "DROP FUNCTION f(pg_class.oid%TYPE)" == "outside"
#guard decision "call_environment" "DROP FUNCTION f(no_such_rel.k%TYPE)" == "outside"

end SQLean.Tests.ContextRoutines
