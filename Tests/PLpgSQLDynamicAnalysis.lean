import SQLean.PLpgSQL.DynamicAnalysis

namespace SQLean.Tests.PLpgSQLDynamicAnalysis
open Advanced PLpgSQL.DynamicAnalysis

private def run (text : String) := command? .capture ⟨"invocation",some text⟩
private def direct (text : String) := command? (.discard (.last [.others] .done) false) ⟨"argument",some text⟩

#guard (binding? "{\"tables\":[],\"routineInvocationArguments\":[null]}").isSome
#guard (binding? "{\"tables\":[]}").isNone
#guard (binding? "{\"tables\":[],\"routineInvocationArguments\":[null],\"routineInvocationNulls\":[false]}").isNone
#guard command? .capture ⟨"invocation",none⟩ == some "22004"
#guard run " ; ; " == some "42P11"
#guard run "SELECT 1/0; SELECT 1" == some "42P11"
#guard direct "SELECT 1/0; SELECT 1" == some "22012"
#guard run "SELECT 1/0; SELECT 'oops'::int" == some "22P02"
#guard direct "SELECT 1/0; SELECT 'oops'::int" == some "22012"
#guard run "SELECT 1/0, 'oops'::int" == some "22P02"
#guard direct "SELECT 1/0, 'oops'::int" == some "22P02"
#guard direct "SELECT 'oops'::int WHERE false" == some "22P02"
#guard direct "SELECT 'oops'::int, $1" == some "22P02"
#guard direct "SELECT $1, 'oops'::int" == some "42P02"
#guard direct "SELECT 'oops'::int; SELECT (" == some "42601"
#guard direct "SELECT '32768'::smallint; SELECT (" == some "42601"
#guard direct "SELECT '32768'::smallint" == some "22003"
#guard direct "SELECT '32767'::smallint" == none
#guard direct "SELECT 'xyz'::text::int" == none
#guard direct "SELECT private_op(2), 'bad'::int" == none

private def dangerous : WithBody :=
  .query {body := .select {items := [.expression (.cast (.literal (.text "bad")) ⟨.int,[]⟩) none]}}

#guard failure? true [dangerous] == some "22P02"
#guard failure? false [dangerous] == some "22P02"

-- Cursor analysis may reach a later failed conversion after an arithmetic
-- error. The same batch run through EXECUTE stops at the first statement.
example (first : member? a = some (.execution earlier))
    (second : member? b = some (.analysis later)) :
    Fails true [a,b] later ∧ Fails false [a,b] earlier := by
  exact ⟨.next first rfl (.failed second rfl), .failed first rfl⟩

private def handlers : PLHandlers :=
  .more [.named "numeric_value_out_of_range"] (.rethrow .done)
    (.last [.named "data_exception"] (.returnValue (.column none "sqlstate" none) .done))

private def routing (state : String) :=
  (route? state (.discard handlers false)).map fun exit =>
    (exit.handler,exit.result.toOption)

#guard routing "22003" == some (some 0,none)
#guard routing "22P02" == some (some 1,some (.str "22P02"))
#guard routing "42703" == some (none,none)

end SQLean.Tests.PLpgSQLDynamicAnalysis
