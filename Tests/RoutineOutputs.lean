import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import SQLean.CallContract.Checker
import Tests.Support

namespace SQLean.Tests
open Advanced

private def getRoutine (sql : String) : IO Routine := do
  let ast ← expectOk sql (Advanced.parse sql)
  SQLean.Tests.assert ((← expectOk sql (Advanced.parse (Advanced.renderPostgres ast))) == ast) sql
  let .routine r := ast | throw (IO.userError sql)
  return r

def routineOutputTests : IO Unit := do
  let r ← getRoutine "CREATE FUNCTION f(OUT b int, IN a int, INOUT c int) LANGUAGE plpgsql AS 'BEGIN b:=$2; RETURN; END'"
  SQLean.Tests.assert ((RoutineContract.parameters r).map (·.index) == [1,2]) "SQL input numbering"
  SQLean.Tests.assert ((RoutineContract.outputColumns? r).map (List.map (·.name)) == some ["b","c"]) "output names"
  SQLean.Tests.assert ((RoutineContract.plContext? r).any (fun ctx => ctx.arguments.any (·.name == "$3"))) "PL ordinals include OUT"
  let unnamed ← getRoutine "CREATE FUNCTION f(OUT int) LANGUAGE sql AS 'SELECT 1'"
  SQLean.Tests.assert ((RoutineContract.outputColumns? unnamed).map (List.map (·.name)) == some ["f"]) "singleton function result label"
  let set ← getRoutine "CREATE FUNCTION f() RETURNS TABLE (x int,y text) LANGUAGE plpgsql AS 'BEGIN x:=3; RETURN NEXT; END'"
  SQLean.Tests.assert ((RoutineContract.check .basicV37 [] set).isOk) "implicit results"
  let changed ← getRoutine "CREATE FUNCTION f() RETURNS TABLE (x int,z text) LANGUAGE sql AS 'SELECT 1,NULL::text'"
  SQLean.Tests.assert (!CallContract.compatibleDeclaration set changed []) "replacement changes a row field"
  let single ← getRoutine "CREATE PROCEDURE p(IN a int,OUT b text) LANGUAGE sql AS 'SELECT NULL::text'"
  SQLean.Tests.assert (CallContract.signature single == [.int32] && CallContract.callSignature single == [.int32,.text]) "procedure input and call positions"

end SQLean.Tests
