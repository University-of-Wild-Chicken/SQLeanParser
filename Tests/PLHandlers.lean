import SQLean.PLpgSQL.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced PLpgSQL

example : (conditionMatches "P0004" .others, conditionMatches "57014" .others) = (false, false) := by decide
example (hit : cs.any (conditionMatches code) = true) : Selects code (.more cs body tail) body := .first hit

def plHandlerTests : IO Nat := do
  SQLean.Tests.assert (conditionMatches "22012" (.sqlstate "22000")) "SQLSTATE category should match"
  for source in [
      "BEGIN PERFORM 1/0; EXCEPTION WHEN division_by_zero THEN ASSERT SQLSTATE = '22012'; END",
      "BEGIN RAISE EXCEPTION 'detail'; EXCEPTION WHEN SQLSTATE 'P0001' OR no_data_found THEN ASSERT SQLERRM = 'detail'; END",
      "DECLARE sqlstate int := 3; BEGIN DECLARE x int := sqlstate; BEGIN ASSERT x = 3; EXCEPTION WHEN OTHERS THEN PERFORM SQLSTATE; END; ASSERT sqlstate = 3; END",
      "BEGIN BEGIN RAISE EXCEPTION 'detail'; EXCEPTION WHEN raise_exception THEN RAISE; END; EXCEPTION WHEN OTHERS THEN PERFORM SQLERRM; END",
      "BEGIN ASSERT FALSE; EXCEPTION WHEN OTHERS THEN RAISE; WHEN assert_failure THEN RETURN; END",
      "BEGIN NULL; EXCEPTION WHEN OTHERS THEN BEGIN NULL; EXCEPTION WHEN OTHERS THEN NULL; END; RAISE; END"] do
    let b ← expectOk source (parsePLBlock source)
    let _ ← expectOk source ((PLpgSQL.check .basicV37 1024 b).mapError reprStr)
    let rt ← expectOk source (Advanced.parse (Advanced.renderPostgres (.doBlock b)))
    SQLean.Tests.assert (rt == .doBlock b) source
  for (src, code) in [
      ("BEGIN NULL; EXCEPTION WHEN no_such_error THEN NULL; END", "plpgsql_condition"),
      ("BEGIN NULL; EXCEPTION WHEN SQLSTATE 'abc12' THEN NULL; END", "plpgsql_condition"),
      ("BEGIN RAISE; END", "plpgsql_rethrow"),
      ("BEGIN NULL; EXCEPTION WHEN OTHERS THEN SQLSTATE := 'x'; END", "plpgsql_constant")] do
    let b ← expectOk src (parsePLBlock src)
    match PLpgSQL.check .basicV37 1024 b with
    | .error (.invalid d) | .error (.unsupported d) => SQLean.Tests.assert (code == d.code) src
    | _ => throw (IO.userError src)
  let falls ← expectOk "handler can fall through" (parsePLBlock "BEGIN RETURN 3; EXCEPTION WHEN OTHERS THEN NULL; END")
  let returns ← expectOk "handler always returns" (parsePLBlock "BEGIN RETURN 3; EXCEPTION WHEN OTHERS THEN RETURN 1; END")
  SQLean.Tests.assert (!alwaysReturns falls && alwaysReturns returns) "handler fallthrough classification"
  return 12

end SQLean.Tests
