import SQLean.CallContract.Checker
import SQLean.InitialCatalog.Procedure
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced CallContract

private def proc (sql : String) : IO Routine := do
  let .routine r ← expectOk sql (Advanced.parse sql) | throw (IO.userError sql)
  return r

private def callCmd (sql : String) : IO ProcedureCall := do
  let .procedureCall r ← expectOk sql (Advanced.parse sql) | throw (IO.userError sql)
  return r

def procedureCallTests : IO Nat := do
  let r1 ← proc "CREATE PROCEDURE a.p(int) LANGUAGE sql BEGIN ATOMIC END"
  let r2 ← proc "CREATE PROCEDURE b.p(int) LANGUAGE sql BEGIN ATOMIC END"
  let r3 ← proc "CREATE PROCEDURE b.p(text) LANGUAGE sql BEGIN ATOMIC END"
  let r4 ← proc "CREATE PROCEDURE a.w(bigint) LANGUAGE sql BEGIN ATOMIC END"
  let r5 ← proc "CREATE FUNCTION a.f() RETURNS int LANGUAGE sql RETURN 1"
  let r6 ← proc "CREATE PROCEDURE a.nested(\"out\" int) LANGUAGE plpgsql AS 'BEGIN ASSERT \"out\" > 0; END'"
  let reg : Registry := ⟨["a", "b"], [r1,r2,r3,r4,r5,r6], none⟩
  let verify := fun (cmd : ProcedureCall) => CallContract.check .basicV37 [] [] (some reg) cmd
  for (sql, expected) in [
      ("CALL p(2)", r1), ("CALL b.p(2)", r2), ("CALL p(CAST('x' AS text))", r3),
      ("CALL p(NULL)", r3), ("CALL p('hello')", r3), ("CALL w('42')", r4),
      ("CALL w(1 + 2)", r4), ("CALL w(NULL)", r4), ("CALL nested(2)", r6)] do
    let cmd ← callCmd sql
    let cert ← expectOk sql ((verify cmd).mapError reprStr)
    SQLean.Tests.assert (cert.definition == expected && cert.uses.isEmpty) sql
    SQLean.Tests.assert ((← callCmd (Advanced.renderPostgres (.procedureCall cmd))) == cmd) sql
    expectError "SQLite CALL" (Advanced.parseSQLite sql)
  for (sql, code) in [("CALL w(TRUE)", "postgresql.42883"), ("CALL w('x')", "postgresql.22P02"),
      ("CALL missing()", "call_missing"), ("CALL f()", "call_function"), ("CALL w((SELECT 1))", "postgresql.0A000")] do
    let cmd ← callCmd sql
    match verify cmd with
    | .error (.invalid d) | .error (.unsupported d) => SQLean.Tests.assert (d.code == code) sql
    | _ => throw (IO.userError sql)
  let bound ← callCmd "CALL w($1)"
  let cert ← expectOk "parameter" ((CallContract.check .basicV37 [] [⟨1, ⟨.int, []⟩, true⟩] (some reg) bound).mapError reprStr)
  SQLean.Tests.assert (cert.uses == [.numbered 1]) "CALL parameter uses"
  expectError "missing procedure registry" (CallContract.check .basicV37 [] [] none bound)
  expectError "duplicate routine" (CallContract.check .basicV37 [] [] (some {reg with definitions := r1 :: reg.definitions}) bound)
  let bad ← proc "CREATE PROCEDURE a.bad() LANGUAGE sql AS 'SELECT missing_column'"
  expectError "unchecked routine body" (CallContract.check .basicV37 [] [] (some {reg with definitions := [bad]}) (← callCmd "CALL bad()"))
  for declaration in ["OUT x int", "OUT int", "x INOUT bigint", "IN OUT int"] do
    let r ← proc ("CREATE PROCEDURE a.p(" ++ declaration ++ ") LANGUAGE sql AS 'SELECT 1'")
    SQLean.Tests.assert ((RoutineContract.outputArgs r).length == 1) declaration
  let v ← proc "CREATE PROCEDURE a.v(VARIADIC x int[]) LANGUAGE sql BEGIN ATOMIC END"
  let variants : Registry := {reg with definitions := v :: reg.definitions}
  for sql in ["CALL v(3,4)", "CALL a.v(VARIADIC ARRAY[3,4])"] do
    let cmd ← callCmd sql
    let cert ← expectOk sql ((CallContract.check .basicV37 [] [] (some variants) cmd).mapError reprStr)
    SQLean.Tests.assert (cert.definition == v && (← callCmd (Advanced.renderPostgres (.procedureCall cmd))) == cmd) sql
  let drops : Registry := {reg with dropConditions := some ⟨true, true⟩}
  let parseDrop := fun (sql : String) => do
    let .dropRoutine cmd ← expectOk sql (Advanced.parse sql) | throw (IO.userError sql)
    return cmd
  for (sql, expected) in [("DROP PROCEDURE p(integer)", some r1), ("DROP ROUTINE b.p(text) CASCADE", some r3),
      ("DROP FUNCTION a.f() RESTRICT", some r5), ("DROP ROUTINE IF EXISTS b.unknown()", none)] do
    let cmd ← parseDrop sql
    let cert ← expectOk sql ((CallContract.checkDrop .basicV37 [] (some drops) cmd).mapError reprStr)
    SQLean.Tests.assert (cert.removed == expected && cert.after.definitions == reg.definitions.filter (fun r => some r != expected)) sql
    SQLean.Tests.assert ((← parseDrop (Advanced.renderPostgres (.dropRoutine cmd))) == cmd) sql
    expectError "SQLite routine removal" (Advanced.parseSQLite sql)
  for sql in ["DROP PROCEDURE a.f()", "DROP FUNCTION IF EXISTS p(int)", "DROP PROCEDURE p(bigint)"] do
    expectError sql (CallContract.checkDrop .basicV37 [] (some drops) (← parseDrop sql))
  expectError "missing ownership and dependency facts" (CallContract.checkDrop .basicV37 [] (some reg) (← parseDrop "DROP ROUTINE p(int)"))
  let .routineRemoval multi ← expectOk "multiple targets" (Advanced.parse "DROP PROCEDURE p(int), w(bigint)")
    | throw (IO.userError "expected a structured multi-target routine drop")
  SQLean.Tests.assert (multi.kind == .procedure && multi.first.path == ["p"] && multi.rest.map (·.path) == [["w"]])
    "both routine targets must retain their independent identities"
  -- The fresh-catalog checker is separate from the explicit registry above.
  -- A failed argument precedes arity, notation, namespace and routine lookup.
  let initial := [
    ("CALL absent(*)", "42883"),
    ("CALL count(*)", "42809"),
    ("CALL public.count(*)", "42883"),
    ("CALL absent(1 ORDER BY unknown_col)", "42883"),
    ("CALL absent(VARIADIC ARRAY[1,2])", "42883"),
    ("CALL no_schema.absent(a => 1, a => 2)", "42601"),
    ("CALL no_schema.absent(a => 1, a => NOT missing_name)", "42703"),
    ("CALL absent(x := DEFAULT IS JSON OBJECT)", "42601"),
    ("CALL absent(x => DEFAULT LIKE ANY (SELECT))", "0A000"),
    ("CALL absent(DEFAULT LIKE ANY (DEFAULT))", "42601"),
    ("CALL absent(unknown_col IN (SELECT 1))", "0A000"),
    ("CALL absent(unknown_col, DEFAULT IS NULL)", "42703"),
    ("CALL absent(DEFAULT IS NULL, unknown_col)", "42601"),
    ("CALL absent(1/0, DEFAULT IS NOT UNKNOWN)", "42601"),
    ("CALL absent('bad'::int, DEFAULT IS NOT TRUE)", "22P02"),
    ("CALL absent(DEFAULT::missing_type IS NULL)", "42704"),
    ("CALL absent(NOT rel.x)", "42P01"),
    ("CALL absent(1 AND DEFAULT IS NULL)", "42804"),
    ("CALL absent(sum(1), DEFAULT IS NULL)", "42803"),
    ("CALL absent(unresolved(), DEFAULT IS NULL)", "42883"),
    ("CALL int4(1)", "42809")]
  for (sql, state) in initial do
    let cmd ← callCmd sql
    for c in [cmd, ← callCmd (Advanced.renderPostgres (.procedureCall cmd))] do
      SQLean.Tests.assert (InitialCatalog.Procedure.issue c == some state) sql
  return 33 + initial.length

end SQLean.Tests
