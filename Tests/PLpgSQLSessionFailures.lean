import SQLean.PLpgSQL.SessionFailures

namespace SQLean.Tests.PLpgSQLSessionFailures
open Advanced PLpgSQL.SessionFailures

private def plan : Entry := ⟨"prepared-statement", .prepare, "test_plan", .none, .phases⟩
private def view : Entry := ⟨"temporary-view", .view ["r"], "v", .none, .state⟩
private def declarations : Entry := {plan with extra := .declarations "types"}
private def attempt (f : Entry) (s : String) := f.expand? [.str s] >>= stop? f

#guard (arguments? "{\"tables\":[],\"plpgsqlInitialCatalog\":true,\"routineInvocationArguments\":[null]}").isSome
#guard (arguments? "{\"tables\":[],\"plpgsqlCommandText\":\"SELECT (\"}").isNone
#guard (arguments? "{\"tables\":[],\"plpgsqlInitialCatalog\":true,\"plpgsqlCommandText\":null}").isNone
#guard declarations.expand? [.str "SELECT 1",.null] == some none
#guard declarations.expand? [.null,.str "()"] == some none
#guard declarations.expand? [.null] == none
#guard plan.expand? [.null] == some none
#guard stop? plan none == some (.argument,"22004")
#guard attempt plan "SELECT (" == some (.parse,"42601")
#guard attempt view "SELECT '32768'::smallint, (" == some (.parse,"42601")
#guard attempt view "SELECT 1 / 0, 'x'::int" == some (.analysis,"22P02")
#guard attempt view "SELECT '32768'::smallint * 0" == some (.analysis,"22003")
#guard attempt plan "SELECT TRUE OR 3" == some (.analysis,"42804")
#guard attempt plan "SELECT 1 WHERE 1 + 2" == some (.analysis,"42804")
#guard attempt plan "SELECT 1 WHERE false AND 'unknown'" == some (.analysis,"22P02")
#guard attempt plan "SELECT 'x'::text::integer" == none
#guard attempt plan "SELECT 1/0" == none
#guard attempt plan "SELECT $1" == none
#guard attempt view "SELECT 'x'::int FROM other" == none
#guard attempt plan "SELECT ';'::int;" == some (.analysis,"22P02")
#guard attempt plan "SELECT 'bad'::int; SELECT (" == some (.parse,"42601")
#guard attempt plan "SELECT 1; SELECT 'x'::int" == none
#guard attempt plan "VALUES (1), ('oops'::int)" == some (.analysis,"22P02")
#guard attempt plan "SELECT other, 'oops'::int" == some (.analysis,"42703")
#guard attempt plan "SELECT 'oops'::int, other" == some (.analysis,"22P02")
#guard Handler.arrayText.returned "22003" == .str "[\"22003\"]"
#guard Handler.phases.returned "22P02" ==
  Lean.Json.mkObj [("prepare",.str "22P02"),("plan",.null),("execute",.null)]

example (x : Site) (xs : List Site) (bad : x.outcome = some (.failed code)) :
    Raises (.target (.binary .div (.literal (.int 1)) (.literal (.int 0))) ::
      x :: xs) code :=
  planning_delayed (.here bad)

end SQLean.Tests.PLpgSQLSessionFailures
