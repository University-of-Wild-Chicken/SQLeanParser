import SQLean.PLpgSQL.StandaloneEntry

namespace SQLean.Tests.StandaloneEntry
open Advanced PLpgSQL

private def status (sql : String) (reason := "function_signature") : Option String := do
  let .routine r ← (Advanced.parse sql).toOption | none
  let c ← PLpgSQL.StandaloneEntry.check? sql r reason
  return (c.issue.map (·.code)).getD "ok"

private def lock (arg path : String) (name := "acquire") (options := "") :=
  "CREATE FUNCTION " ++ name ++ "(" ++ arg ++ ") RETURNS boolean LANGUAGE plpgsql " ++ options ++
  " AS $$ BEGIN PERFORM " ++ path ++ "pg_advisory_lock_shared($1); RETURN false; END; $$"

#guard status (lock "text" "") = some "postgresql.42883"
#guard status (lock "text" "pg_catalog.") = some "postgresql.42883"
#guard status (lock "bigint" "public.") = some "postgresql.42883"
#guard status (lock "bigint" "") = none
#guard status (lock "bigint" "pg_catalog.") = none
#guard status (lock "int" "") = none
#guard status (lock "text" "" "pg_advisory_lock_shared") = none
#guard status (lock "bigint" "public." "pg_advisory_lock_shared") = none
#guard status (lock "text" "" "acquire" "SET search_path=other") = none

private def recurse (callee handler : String) :=
  "CREATE FUNCTION bounce() RETURNS void LANGUAGE plpgsql AS $$ BEGIN PERFORM " ++ callee ++
  "(); EXCEPTION WHEN " ++ handler ++ " THEN END; $$"

#guard status (recurse "bounce" "undefined_function") = some "postgresql.54001"
#guard status (recurse "bounce" "SQLSTATE '42883'") = some "postgresql.54001"
#guard status (recurse "bounce" "OTHERS") = none
#guard status (recurse "bounce" "statement_too_complex") = none
#guard status (recurse "different" "undefined_function") = none

private def choose (expr : String) :=
  "CREATE FUNCTION choose(x int) RETURNS int LANGUAGE plpgsql AS $$ BEGIN IF " ++ expr ++
  " THEN RETURN 9; END IF; END; $$"

#guard status (choose "x > 0") "routine_plpgsql_fallthrough" = some "postgresql.2F005"
#guard status (choose "x > 0") "routine_signature" = none
#guard status (choose "x = 0") "routine_plpgsql_fallthrough" = none
#guard status "CREATE FUNCTION conflict(\"$1\" int) RETURNS int LANGUAGE plpgsql AS $$BEGIN RETURN 2; END$$"
  "routine_plpgsql_arguments" = some "postgresql.42P13"
#guard status "CREATE FUNCTION ints() RETURNS void[] LANGUAGE plpgsql AS $$BEGIN RETURN NULL; END$$"
  "routine_signature" = some "ok"
#guard status "CREATE FUNCTION ints() RETURNS int[] LANGUAGE plpgsql AS $$BEGIN RETURN NULL; END$$"
  "routine_signature" = none

end SQLean.Tests.StandaloneEntry
