import SQLean.PLpgSQL.IsolationSession

namespace SQLean.Tests.IsolationSession
open Advanced PLpgSQL

private def status (sql : String) : Option String := do
  let .routine r ← (Advanced.parse sql).toOption | none
  let c ← PLpgSQL.IsolationSession.check? sql r
  return (c.issue.map (·.code)).getD "ok"

private def read (key : String) (options := "") :=
  "CREATE FUNCTION report_session(text) RETURNS text LANGUAGE plpgsql " ++ options ++
  " AS $$ BEGIN RAISE NOTICE '%: %', $1, pg_catalog.current_setting('" ++ key ++
  "')::int; RETURN $1; END; $$"

#guard status (read "demo.session") = some "postgresql.42704"
#guard status (read "work_mem") = none
#guard status (read "plpgsql.check_asserts") = none
#guard status (read "demo.session" "SET demo.session = '5'") = none

private def lock (arg function : String) :=
  "CREATE FUNCTION acquire(" ++ arg ++ ") RETURNS boolean LANGUAGE plpgsql AS $$ BEGIN PERFORM " ++
  function ++ "($1); RETURN false; END; $$"

#guard status (lock "bigint" "pg_catalog.pg_advisory_lock_shared") = some "ok"
#guard status (lock "text" "pg_advisory_lock_shared") = none
#guard status (lock "bigint" "public.pg_advisory_lock_shared") = none
#guard status "CREATE FUNCTION release_locks() RETURNS boolean LANGUAGE plpgsql AS $$ BEGIN PERFORM pg_advisory_unlock_all(); RETURN true; END; $$" = some "ok"

private def handled (name handler : String) :=
  "CREATE FUNCTION probe() RETURNS void LANGUAGE plpgsql AS $$ BEGIN PERFORM " ++
  name ++ "(); EXCEPTION WHEN " ++ handler ++ " THEN END; $$"

#guard status (handled "missing_routine" "undefined_function") = some "ok"
#guard status (handled "missing_routine" "undefined_object") = some "postgresql.42883"
#guard status (handled "missing_routine" "SQLSTATE '42883'") = some "ok"
#guard status (handled "probe" "undefined_function") = none
#guard status (handled "pg_backend_pid" "undefined_function") = none

end SQLean.Tests.IsolationSession
