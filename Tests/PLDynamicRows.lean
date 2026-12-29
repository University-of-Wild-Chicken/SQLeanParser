import SQLean.PLpgSQL.DynamicRows

namespace SQLean.Tests.PLDynamicRows
open PLpgSQL.DynamicRows
open PLpgSQL.DynamicInto (Cell)

private def run (sql : String) :=
  execute? [] (.runtime (.literal (.text sql))) []

#guard decide (run "SELECT 1;SELECT NULL::integer" = some ⟨⟨[some 1,none],true⟩,none⟩)
#guard decide (run "SELECT 1; SELECT 1/0; SELECT 4" = some ⟨⟨[some 1],true⟩,some "22012"⟩)
#guard decide (run "SELECT 1; SELECT (" = some ⟨{},some "42601"⟩)
#guard decide (run "SELECT $1; SELECT (" = some ⟨{},some "42601"⟩)
#guard decide (run "SELECT 2; SELECT TRUE WHERE FALSE" = some ⟨⟨[some 2],true⟩,some "42804"⟩)
#guard decide (run "SELECT NULL" = some ⟨{},some "42804"⟩)
#guard decide (run "SELECT 1; SELECT $1; SELECT 2" = some ⟨⟨[some 1],true⟩,some "42P02"⟩)
#guard decide (run "VALUES (7),(2),(7)" = some ⟨⟨[some 7,some 2,some 7],false⟩,none⟩)
#guard decide (run "VALUES (7),(2),(7) ORDER BY 1" = some ⟨⟨[some 2,some 7,some 7],true⟩,none⟩)
#guard decide (run "VALUES (7),(2),(7) ORDER BY 1 OFFSET 1" = some ⟨⟨[some 7,some 7],true⟩,none⟩)
#guard (run "VALUES (7),(2) LIMIT 1").isNone
#guard decide (run "SELECT 1/0 WHERE false" = some ⟨{},some "22012"⟩)
#guard decide (run "SELECT 2::bigint" = some ⟨{},some "42804"⟩)
#guard decide (run "SELECT 1::text" = some ⟨{},some "42804"⟩)
#guard decide (run "SELECT n" = some ⟨{},some "42703"⟩)
#guard (run "SELECT 1, 1/0").isNone
#guard (run "SELECT id FROM unknown_table").isNone

private def call (sql : String) (action : String := "RETURN NEXT -9;") :
    Option (Option Nat × Option String × List Cell × Nat) := do
  let .ok (.routine r) := Advanced.parse (
    "CREATE FUNCTION f(q text) RETURNS SETOF int LANGUAGE plpgsql AS $$ DECLARE n int; " ++
    "BEGIN RETURN QUERY EXECUTE 'SELECT 4'; RETURN QUERY EXECUTE q USING 5; " ++
    "GET DIAGNOSTICS n = ROW_COUNT; RETURN NEXT n; EXCEPTION " ++
    "WHEN division_by_zero THEN " ++ action ++ " WHEN others THEN RAISE; END $$") | none
  let schema := Lean.Json.mkObj [("tables",.arr #[]),("routineInvocationArguments",Lean.toJson [sql])]
  let c ← certify? r schema.compress
  let done := c.exit.finalStep
  return (c.exit.index,done.problem,done.state.buffer.cells,done.state.rowCount)

#guard decide (call "SELECT $1; SELECT $1+1" = some (none,none,[some 4,some 5,some 6,some 2],2))
#guard decide (call "SELECT $1 WHERE false" = some (none,none,[some 4,some 0],0))
#guard decide (call "SELECT $1; SELECT 1/0" = some (some 0,none,[some 4,some 5,some (-9)],1))
#guard decide (call "SELECT $1; SELECT 1/0" "RAISE;" = some (some 0,some "22012",[some 4,some 5],1))
#guard decide (call "SELECT $1; SELECT 1/0" "RAISE EXCEPTION 'oops';" =
  some (some 0,some "P0001",[some 4,some 5],1))
#guard decide (call "SELECT $1; SELECT (" = some (some 1,some "42601",[some 4],1))
#guard decide (call "SELECT $1; SELECT $2" = some (some 1,some "42P02",[some 4,some 5],1))
#guard (call "SELECT unresolved FROM missing").isNone

private def observer (command : Option String) (handler := "RETURN SQLSTATE;") :
    Option (Option String × Option String) := do
  let .ok (.routine r) := Advanced.parse (
    "CREATE FUNCTION f(q text) RETURNS text LANGUAGE plpgsql AS $$ BEGIN EXECUTE q; " ++
    "RETURN 'ok'; EXCEPTION WHEN OTHERS THEN " ++ handler ++ " END $$") | none
  let schema := Lean.Json.mkObj [("tables",.arr #[]),("routineInvocationArguments",Lean.toJson [command])]
  let c ← Discard.certify? r schema.compress
  return (c.outcome.toOption,c.issue.map (·.code))

#guard decide (observer (some "SELECT $1") = some (some "42P02",none))
#guard decide (observer (some "SELECT $1; SELECT (") = some (some "42601",none))
#guard decide (observer none = some (some "22004",none))
#guard decide (observer (some "SELECT $1") "RAISE;" = some (none,some "postgresql.42P02"))
#guard (observer (some "")).isNone
#guard (observer (some "SELECT 3")).isNone

end SQLean.Tests.PLDynamicRows
