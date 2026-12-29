import SQLean.InitialCatalog.RoutineEntry

namespace SQLean.Tests.RoutineEntry
open InitialCatalog.RoutineEntry

private def status (reason sql : String) : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  if let .procedureCall cmd := stmt then
    let some (d,_) := arrayFailure? cmd | return "outside"
    return d.code
  let .routine r := stmt | return "other"
  let some c := check? sql reason r | return "outside"
  return (c.answer.issue.map (·.code)).getD c.answer.rule

#guard status "routine_signature" "CREATE FUNCTION identity_text(x pg_catalog.text) RETURNS text LANGUAGE plpgsql AS 'BEGIN RETURN x; END'" == "scalar-identity"
#guard status "routine_signature" "CREATE FUNCTION identity_text(x pg_catalog.text) RETURNS int LANGUAGE plpgsql AS 'BEGIN RETURN x; END'" == "outside"
#guard status "routine_signature" "CREATE FUNCTION identity_text(x pg_catalog.text) RETURNS text LANGUAGE plpgsql AS 'BEGIN RETURN y; END'" == "outside"
#guard status "routine_signature" "CREATE FUNCTION bad_name(\"$1\" int, y missing_type) RETURNS int LANGUAGE plpgsql AS 'BEGIN RETURN 1; END'" == "postgresql.42P13"
#guard status "routine_plpgsql_arguments" "CREATE FUNCTION nullable() RETURNS absent LANGUAGE plpgsql AS 'BEGIN RETURN NULL; END'" == "nullable-domain-return"
#guard status "routine_plpgsql_arguments" "CREATE FUNCTION nullable() RETURNS absent LANGUAGE plpgsql AS 'BEGIN RETURN 1; END'" == "outside"
private def helper (call : String) (handler := "others") :=
  "CREATE FUNCTION pg_temp.probe(x text) RETURNS text LANGUAGE plpgsql AS $$ BEGIN PERFORM " ++ call ++
  "; RETURN 'ok'; EXCEPTION WHEN " ++ handler ++ " THEN RETURN SQLSTATE; END $$"

#guard status "function_signature" (helper "pg_temp.helper(x)") == "caught-temporary-call"
#guard status "function_signature" (helper "pg_temp.probe(x)") == "outside"
#guard status "function_signature" (helper "pg_temp.helper(y)") == "outside"
#guard status "function_signature" (helper "pg_temp.helper(x)" "division_by_zero") == "outside"
#guard status "function_signature" (helper "public.helper(x)") == "outside"
private def event (e : String) :=
  "CREATE FUNCTION show_type() RETURNS event_trigger LANGUAGE plpgsql AS $$ DECLARE r record; BEGIN " ++
  "FOR r IN SELECT * FROM pg_event_trigger_ddl_commands() LOOP RAISE NOTICE 'type=%'," ++ e ++
  "; EXIT; END LOOP; END $$"
#guard status "table_function_descriptor" (event "pg_typeof(r.command)") == "first-event-notice"
#guard status "table_function_descriptor" (event "r.command") == "outside"
#guard status "table_function_descriptor" (event "pg_typeof(r.unknown)") == "outside"
#guard status "table_function_descriptor" (event "pg_typeof(x.command)") == "outside"
#guard (dropOutcome "type" [none,some "type"]).isOk
#guard !(dropOutcome "type" [some "type",some "table"]).isOk
#guard status "" "CALL p(1, ARRAY[1,'bad'])" == "postgresql.22P02"
#guard status "" "CALL p(1, ARRAY[1,'2147483648'])" == "postgresql.22003"
#guard status "" "CALL p(1, ARRAY[1,'2'])" == "outside"
#guard status "" "CALL p(1, ARRAY[2147483648,'bad'])" == "outside"
#guard status "" "CALL p(1, ARRAY['1','bad'])" == "outside"

end SQLean.Tests.RoutineEntry
