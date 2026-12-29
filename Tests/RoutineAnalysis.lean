import SQLean.InitialCatalog.RoutineAnalysis
import SQLean.InitialCatalog.RoutineBindings

namespace SQLean.Tests.RoutineAnalysis
open InitialCatalog.RoutineAnalysis

private def status (code sql : String) : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  let some c := check? code stmt | return "outside"
  return (c.answer.issue.map (·.code)).getD "ok"

#guard status "routine_signature" "CREATE FUNCTION id(oid) RETURNS oid LANGUAGE sql AS 'SELECT $1'" == "ok"
#guard status "routine_signature" "CREATE FUNCTION id(oid) RETURNS oid LANGUAGE sql AS 'SELECT $2'" == "outside"
#guard status "routine_signature" "CREATE FUNCTION id(oid) RETURNS oid LANGUAGE sql AS 'SELECT $1 FROM t'" == "outside"
#guard status "routine_signature" "CREATE FUNCTION id() RETURNS oid LANGUAGE sql AS 'SELECT tableoid FROM app.t'" == "postgresql.42P01"
#guard status "routine_signature" "CREATE FUNCTION id() RETURNS oid LANGUAGE sql AS 'SELECT tableoid FROM pg_catalog.pg_class'" == "outside"
#guard status "function_signature" "CREATE FUNCTION test() RETURNS int RETURN public.nobody()" == "postgresql.42883"
#guard status "function_signature" "CREATE FUNCTION test() RETURNS int RETURN public.test()" == "outside"
#guard status "call_environment" "DO $$BEGIN CALL p(NOT found); END$$" == "postgresql.42883"
#guard status "call_environment" "DO $$BEGIN CALL p(NOT missing); END$$" == "outside"
#guard status "call_environment" "CREATE PROCEDURE a(flag boolean) LANGUAGE sql AS 'CALL p(NOT flag)'" == "postgresql.42883"
#guard status "call_environment" "CREATE PROCEDURE a(flag boolean) LANGUAGE sql AS 'CALL a(NOT flag)'" == "outside"
#guard status "plpgsql_local_type" "DO $$DECLARE x missing; BEGIN NULL; END$$" == "postgresql.42704"
#guard status "plpgsql_row_type" "DO $$DECLARE x missing%ROWTYPE; BEGIN NULL; END$$" == "postgresql.42P01"
#guard status "plpgsql_local_type" "DO $$DECLARE x int; BEGIN NULL; END$$" == "outside"
#guard status "plpgsql_local_type" "DO $$DECLARE x int := 0; y missing; BEGIN NULL; END$$" == "outside"

private def bindings (sql : String) : String := Id.run do
  let .ok (.routine r) := Advanced.parse sql | return "parse"
  let some c := InitialCatalog.RoutineBindings.check? r | return "outside"
  return c.rule

#guard bindings "CREATE FUNCTION f(anyrange) RETURNS anyrange LANGUAGE sql AS 'SELECT lower($1)'" == "range-endpoint"
#guard bindings "CREATE FUNCTION f(anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT $1; SELECT false'" == "final-boolean"
#guard bindings "CREATE FUNCTION f(anyelement) RETURNS record LANGUAGE sql AS 'SELECT $1'" == "record-projection"
#guard bindings "CREATE FUNCTION f(anyelement) RETURNS int LANGUAGE sql AS 'SELECT 1'" == "stock-bindings"
#guard bindings "CREATE FUNCTION f(anyelement) RETURNS record LANGUAGE sql AS 'SELECT $2'" == "outside"
#guard bindings "CREATE FUNCTION f(int) RETURNS int LANGUAGE sql AS 'SELECT $1'" == "outside"

end SQLean.Tests.RoutineAnalysis
