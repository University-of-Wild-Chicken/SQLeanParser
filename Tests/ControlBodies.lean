import SQLean.InitialCatalog.ControlBodies

namespace SQLean.Tests.ControlBodies
open InitialCatalog.ControlBodies

private def outcome (sql : String) (reason := "routine_polymorphic_invocation") : String := Id.run do
  let .ok (.routine r) := Advanced.parse sql | return "parse"
  let some c := check? sql r reason | return "outside"
  return c.answer.entry.rule ++ "/" ++ c.answer.entry.error.getD "ok"

private def scalar (expr : String) :=
  "CREATE FUNCTION vary(anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT " ++ expr ++ "'"

#guard outcome (scalar "$2") == "scalar-bindings/42P02"
#guard outcome (scalar "false") == "scalar-bindings/ok"
#guard outcome (scalar "absent FROM pg_class") == "scalar-bindings/42703"
#guard outcome (scalar "oid FROM pg_class") == "outside"
#guard outcome (scalar "relname FROM pg_class") == "outside"
#guard outcome (scalar "absent FROM unknown_relation") == "outside"
#guard outcome (scalar "$1" ++ " SET search_path = hidden") == "scalar-bindings/ok"
#guard outcome (scalar "$2" ++ " SET search_path = hidden") == "outside"
#guard outcome (scalar "$2") "routine_utility_execution" == "outside"
#guard outcome "CREATE FUNCTION f(anyelement) RETURNS text LANGUAGE SQL AS 'SELECT pg_catalog.quote_literal($2::pg_catalog.text)'" ==
  "invocation-error/42P02"
#guard outcome "CREATE FUNCTION f() RETURNS void LANGUAGE sql AS $$RESET ALL$$" "routine_utility_execution" ==
  "session-utility/ok"
#guard outcome "CREATE FUNCTION f() RETURNS void LANGUAGE sql AS $$SET NAMES 'latin1'$$" "routine_utility_execution" ==
  "outside"

private def branch (tail : String) :=
  "CREATE FUNCTION public.pick(x int) RETURNS int LANGUAGE plpgsql AS $$BEGIN CASE x WHEN 1,2 THEN RETURN 17; WHEN 4 THEN RETURN 33; " ++
    tail ++ " END CASE; END$$"

#guard outcome (branch "ELSE") "routine_plpgsql_fallthrough" == "case-fallthrough/2F005"
#guard outcome (branch "") "routine_plpgsql_fallthrough" == "outside"
#guard outcome (branch "ELSE RETURN 9;") "routine_plpgsql_fallthrough" == "outside"

end SQLean.Tests.ControlBodies
