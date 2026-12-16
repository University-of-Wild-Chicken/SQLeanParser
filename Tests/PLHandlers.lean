import SQLean.PLpgSQL.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced PLpgSQL

example : (conditionMatches "P0004" .others, conditionMatches "57014" .others) = (false, false) := by decide
example (hit : cs.any (conditionMatches code) = true) : Selects code (.more cs body tail) body := .first hit

example : (Context.branchArm {} (.literal (.bool false)) true).canReadDiagnostics = true := by decide
example : (Context.branchArm {} .null false).canReadDiagnostics = false := by decide
example : (Context.branchArm {} (.parameter (.numbered 1)) true).canReadDiagnostics = false := by decide

private def missThenCatch : PLHandlers :=
  .more [.sqlstate "22012"] (.returnVoid .done) (.last [.sqlstate "0Z000"] .done)

#guard !(Context.protectedBody {} missThenCatch).inHandler
#guard (Context.protectedBody {} missThenCatch).canReadDiagnostics
example {cs last : List PLCondition} (miss : cs.any (conditionMatches "0Z002") = false)
    (matchLast : last.any (conditionMatches "0Z002") = true) :
    FallsThrough (.handled [] (.rethrow .done) (.more cs other (.last last .done)) .done) :=
  .caught (state := "0Z002") (by decide) (.later miss (.last matchLast)) .done (.normal .done)

def plHandlerTests : IO Nat := do
  SQLean.Tests.assert (conditionMatches "22012" (.sqlstate "22000")) "SQLSTATE category should match"
  for source in [
      "BEGIN PERFORM 1/0; EXCEPTION WHEN division_by_zero THEN ASSERT SQLSTATE = '22012'; END",
      "BEGIN RAISE EXCEPTION 'detail'; EXCEPTION WHEN SQLSTATE 'P0001' OR no_data_found THEN ASSERT SQLERRM = 'detail'; END",
      "DECLARE sqlstate int := 3; BEGIN DECLARE x int := sqlstate; BEGIN ASSERT x = 3; EXCEPTION WHEN OTHERS THEN PERFORM SQLSTATE; END; ASSERT sqlstate = 3; END",
      "BEGIN BEGIN RAISE EXCEPTION 'detail'; EXCEPTION WHEN raise_exception THEN RAISE; END; EXCEPTION WHEN OTHERS THEN PERFORM SQLERRM; END",
      "BEGIN RAISE; EXCEPTION WHEN diagnostics_exception THEN NULL; END",
      "BEGIN IF FALSE THEN RAISE; END IF; END",
      "BEGIN ASSERT FALSE; EXCEPTION WHEN OTHERS THEN RAISE; WHEN assert_failure THEN RETURN; END",
      "BEGIN NULL; EXCEPTION WHEN OTHERS THEN BEGIN NULL; EXCEPTION WHEN OTHERS THEN NULL; END; RAISE; END"] do
    let b ← expectOk source (parsePLBlock source)
    let _ ← expectOk source ((PLpgSQL.check .basicV37 1024 b).mapError reprStr)
    let rt ← expectOk source (Advanced.parse (Advanced.renderPostgres (.doBlock b)))
    SQLean.Tests.assert (rt == .doBlock b) source
  for (src, code) in [
      ("BEGIN NULL; EXCEPTION WHEN no_such_error THEN NULL; END", "plpgsql_condition"),
      ("BEGIN NULL; EXCEPTION WHEN SQLSTATE 'abc12' THEN NULL; END", "plpgsql_condition"),
      ("BEGIN RAISE; EXCEPTION WHEN data_exception THEN NULL; END", "postgresql.0Z002"),
      ("BEGIN IF TRUE THEN RAISE; END IF; END", "postgresql.0Z002"),
      ("BEGIN RAISE; END", "postgresql.0Z002"),
      ("BEGIN NULL; EXCEPTION WHEN OTHERS THEN SQLSTATE := 'x'; END", "plpgsql_constant")] do
    let b ← expectOk src (parsePLBlock src)
    match PLpgSQL.check .basicV37 1024 b with
    | .error (.invalid d) | .error (.unsupported d) => SQLean.Tests.assert (code == d.code) src
    | _ => throw (IO.userError src)
  let falls ← expectOk "handler can fall through" (parsePLBlock "BEGIN RETURN 3; EXCEPTION WHEN OTHERS THEN NULL; END")
  let returns ← expectOk "handler always returns" (parsePLBlock "BEGIN RETURN 3; EXCEPTION WHEN OTHERS THEN RETURN 1; END")
  SQLean.Tests.assert (!alwaysReturns falls && alwaysReturns returns) "handler fallthrough classification"
  return 16

end SQLean.Tests
