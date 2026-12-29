import SQLean.PLpgSQL.DynamicInvocationContext
import SQLean.PLpgSQL.ZeroReturn

namespace Tests.DynamicInvocationContext
open SQLean SQLean.Advanced SQLean.PLpgSQL.DynamicInvocationContext
open Lean (Json toJson)

private def run (sql : String) (request : Option Json := none) : Bool := Id.run do
  let .ok stmt := Advanced.parse sql | return false
  return (certify? sql stmt request).isSome

private def proc := "CREATE PROCEDURE p(q text) LANGUAGE plpgsql AS $$ BEGIN EXECUTE q; END $$"
private def helper := "CREATE FUNCTION pg_temp.f(q text) RETURNS text LANGUAGE plpgsql AS $$ BEGIN EXECUTE q; RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $$"
private def input (sql : String) : Json :=
  Json.mkObj [("tables",.arr #[]),("plpgsqlCommandText",toJson sql)]
private def family (xs : List Json) :=
  Json.mkObj [("tables",.arr #[]),("plpgsqlCommandBindings",toJson xs)]

#guard run proc
#guard run helper
#guard run proc (some (family [input "SELECT 1",input "SELECT 6"]))
#guard run helper (some (family [input "SELECT 6"]))
#guard !run proc (some (family []))
#guard !run proc (some (family [input "SELECT 7",input "SELECT $1"]))
#guard !run proc (some (family [input "SELECT absent",input "SELECT 6"]))
#guard !run proc (some (family [.null]))
#guard !run proc (some (family [(input "SELECT 2").setObjVal! "plpgsqlInitialCatalog" (.bool true)]))
#guard !run proc (some ((family [input "SELECT 2"]).setObjVal! "routineInvocationArguments" (.arr #[])))
#guard !run helper (some (family [input "SELECT $1",input "SELECT 3"]))
#guard !run "CREATE PROCEDURE p(q text) LANGUAGE plpgsql AS $$ BEGIN EXECUTE unknown_arg; END $$"
#guard !run "CREATE PROCEDURE p(q text) LANGUAGE plpgsql AS $$ BEGIN EXECUTE q USING 1; END $$"
#guard !run "CREATE PROCEDURE p(q text) LANGUAGE plpgsql AS $$ BEGIN q := 'SELECT 1'; EXECUTE q; END $$"
#guard !run "CREATE PROCEDURE p(q text) LANGUAGE plpgsql AS $$ BEGIN EXECUTE q; EXECUTE q; END $$"
#guard !run "CREATE PROCEDURE p(q int) LANGUAGE plpgsql AS $$ BEGIN EXECUTE q; END $$"
#guard !run "CREATE PROCEDURE missing.p(q text) LANGUAGE plpgsql AS $$ BEGIN EXECUTE q; END $$"

private def zero (ty reason : String) (expr := "$0") : Option String := do
  let sql := "CREATE FUNCTION foo(i " ++ ty ++ ") RETURNS " ++ ty ++
    " LANGUAGE plpgsql AS $$BEGIN RETURN " ++ expr ++ "; END$$"
  let .ok (.routine r) := Advanced.parse sql | none
  let c ← PLpgSQL.ZeroReturn.check? sql r reason
  return (c.issue.map (·.code)).getD "null"

#guard zero "int" "plpgsql_expression" == some "postgresql.42P02"
#guard zero "anyelement" "routine_polymorphic_invocation" == some "null"
#guard zero "anycompatible" "routine_polymorphic_invocation" == some "null"
#guard zero "int" "routine_polymorphic_invocation" == none
#guard zero "anyelement" "plpgsql_expression" == none
#guard zero "int" "plpgsql_expression" "$1" == none
#guard zero "text" "plpgsql_expression" == none

end Tests.DynamicInvocationContext
