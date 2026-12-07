import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import SQLean.RoutineContract.Checker
import Tests.Support

namespace SQLean.Tests
open Advanced PLpgSQL

example (h : DynamicValid profile ctx locals (.runtime expr) args tuples cols) : False := by cases h

example (h : DynamicDestination ctx locals (.into strict targets) false cols after) : False := by cases h

example : FallsThrough (.forExecute none ["x"] (.runtime e) [] (.returnValue .null .done) .done) := .execDone .done

def plDynamicTests : IO Unit := do
  for (body, accepted) in [
      ("DECLARE v int; BEGIN EXECUTE 'SELECT $1 + 2' USING 3 INTO STRICT v; RETURN v; END", true),
      ("DECLARE v int; BEGIN EXECUTE 'SELECT v' INTO v; RETURN v; END", false),
      ("DECLARE v int; BEGIN EXECUTE 'SELECT $2' USING 1 INTO v; RETURN v; END", false),
      ("DECLARE v int; BEGIN FOR v IN EXECUTE 'SELECT 1' LOOP RETURN v; END LOOP; RETURN 0; END", true),
      ("DECLARE v int; BEGIN FOR v IN EXECUTE 'SELECT 1' LOOP RETURN v; END LOOP; END", false),
      ("DECLARE cmd text := 'SELECT 1'; BEGIN EXECUTE cmd; RETURN 0; END", false)] do
    let sql := "CREATE FUNCTION f() RETURNS integer LANGUAGE plpgsql AS $$" ++ body ++ "$$"
    let ast ← expectOk body (Advanced.parse sql)
    SQLean.Tests.assert ((← expectOk body (Advanced.parse (Advanced.renderPostgres ast))) == ast) body
    let .routine r := ast | throw (IO.userError body)
    SQLean.Tests.assert ((RoutineContract.check .basicV37 [] r).isOk == accepted) body

end SQLean.Tests
