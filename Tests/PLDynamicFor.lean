import SQLean.PLpgSQL.DynamicFor

namespace SQLean.Tests.PLDynamicFor

open PLpgSQL.DynamicFor
open PLpgSQL.DynamicInto (Cell)

private def call (sql : String) (body := "RETURN NEXT v;")
    (head := "") (handler := "RETURN NEXT -1;") :
    Option (Option Nat × Option String × List Cell × Nat × Bool) := do
  let .ok (.routine r) := Advanced.parse (
    "CREATE FUNCTION f(q text) RETURNS SETOF int LANGUAGE plpgsql AS $$ " ++
    "DECLARE v int := 19; n int := 0; BEGIN " ++ head ++
    " FOR v IN EXECUTE q USING 5 LOOP " ++ body ++ " END LOOP; " ++
    "RETURN NEXT v; EXCEPTION WHEN OTHERS THEN " ++ handler ++ " END $$") | none
  let schema := Lean.Json.mkObj [("tables",.arr #[]),("routineInvocationArguments",Lean.toJson [sql])]
  let c ← certify? r schema.compress
  let s := c.exit.finalStep.state
  return (c.exit.index,c.raw.problem,s.buffer.cells,s.rowCount,s.found)

private def prior := "RETURN QUERY EXECUTE 'SELECT 3; SELECT 4';"

#guard decide (call "SELECT $1 + $1 * 3" = some (none,none,[some 20,some 20],0,true))
#guard decide (call "SELECT $1 WHERE false" = some (none,none,[none],0,false))
#guard decide (call "SELECT NULL::int" = some (none,none,[none,none],0,true))
#guard decide (call "SELECT 8 WHERE false" (head := prior) =
  some (none,none,[some 3,some 4,none],2,false))
#guard decide (call "VALUES (4),(2),(3) ORDER BY 1" "RETURN NEXT v; EXIT WHEN v = 3;" =
  some (none,none,[some 2,some 3,some 3],0,true))
#guard decide (call "VALUES (4),(2),(3) ORDER BY 1"
    "IF v = 3 THEN CONTINUE; END IF; n := n + v; RETURN NEXT n;" =
  some (none,none,[some 2,some 6,some 4],0,true))
#guard decide (call "VALUES (-1),(0),(1) ORDER BY 1" "RETURN NEXT 2 / v;"
    (handler := "RETURN NEXT v;") =
  some (some 0,some "22012",[some (-2),some 0],0,false))
#guard decide (call "SELECT 2147483647" "RETURN NEXT v + 1;" prior "RAISE;" =
  some (some 0,some "22003",[some 3,some 4],2,true))
#guard decide (call "SELECT 1/0; SELECT $2" (handler := "RETURN NEXT v;") =
  some (some 0,some "42P02",[some 19],0,false))
#guard decide (call "SELECT 1/0; SELECT 3" = some (some 0,some "42P11",[some (-1)],0,false))
#guard decide (call "SELECT $2; SELECT (" = some (some 0,some "42601",[some (-1)],0,false))
#guard decide (call " ; " = some (some 0,some "42P11",[some (-1)],0,false))
#guard (call "VALUES (1),(3)").isNone
#guard (call "SELECT unknown FROM missing").isNone
#guard (call "SELECT (1/0) + (2147483647 + 1)").isNone

end SQLean.Tests.PLDynamicFor
