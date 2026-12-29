import SQLean.PLpgSQL.CommandInvocation

namespace SQLean.Tests.CommandInvocation
open PLpgSQL.CommandInvocation

private def procedure := "CREATE PROCEDURE p(q text) LANGUAGE plpgsql AS $$ BEGIN EXECUTE q; END $$"
private def observe := "CREATE FUNCTION pg_temp.f(cmd text) RETURNS text LANGUAGE plpgsql AS " ++
  "$$ BEGIN EXECUTE cmd; RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $$"

private def result (src sql : String) : Option String := do
  let ⟨_,cert⟩ ← check? src (request sql)
  return (cert.issue.map (·.code)).getD "ok"

#guard result procedure "CALL public.p('SELECT 3')" == some "ok"
#guard result procedure "CALL public.p('SELECT 3'::text)" == some "ok"
#guard result procedure "CALL public.p(NULL::text)" == some "postgresql.22004"
#guard result observe "SELECT pg_temp.f('SELECT 3')" == some "ok"
#guard result observe "SELECT pg_temp.f('SELECT ''abc''::text')" == some "ok"
#guard result observe "SELECT pg_temp.f('SELECT 3') WHERE FALSE" == none
#guard result observe "SELECT pg_temp.f('SELECT 3'), 1" == none
#guard result observe "SELECT f('SELECT 3')" == none
#guard result observe "SELECT pg_temp.f('SELECT $1')" == none
#guard result observe "SELECT public.f('SELECT 3')" == none
#guard result observe "SELECT pg_temp.f('SELECT 3');SELECT 2" == none
#guard result procedure "CALL public.p(1::text)" == none
#guard result procedure "CALL public.p('SELECT 1',FALSE)" == none
#guard result procedure "CALL public.p('SELECT 1'::varchar)" == none
#guard result procedure "CALL public.p('SELECT ' || '3')" == none
#guard result procedure "SELECT public.p('SELECT 1')" == none
#guard result procedure "CALL public.p(q=>'SELECT 1')" == none
#guard (check? procedure ((request "CALL public.p('SELECT 3')").setObjVal!
  "plpgsqlCommandText" "SELECT 7")).isNone

end SQLean.Tests.CommandInvocation
