import SQLean.PLpgSQL.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced PLpgSQL

example : Reaches (.raiseStructured .exception (.sqlstate "22012") [] next) .raised := .structuredError
example (rest : Reaches next outcome) : Reaches (.raiseStructured .notice (.named "no_data_found") [] next) outcome :=
  .structuredLog (by decide) rest

def plRaiseTests : IO Unit := do
  for (body, terminal) in [
    ("BEGIN RAISE SQLSTATE '00000' USING ERRCODE := 'A1234'; END", true),
    ("BEGIN RAISE NOTICE division_by_zero USING MESSAGE = 42; END", false),
    ("BEGIN RAISE EXCEPTION '%% %', NULL USING DETAIL='detail', HINT='hint'; END", true),
    ("BEGIN RAISE WARNING USING ERRCODE=22012; END", false),
    ("BEGIN RAISE exception USING column='c', constraint='k', datatype='d', table='t', schema='s'; EXCEPTION WHEN OTHERS THEN RAISE; END", true)] do
    let ast ← expectOk body (parsePLBlock body)
    let _ ← expectOk body ((PLpgSQL.check .basicV37 1024 ast).mapError reprStr)
    SQLean.Tests.assert (alwaysReturns ast == terminal) body
    let again ← expectOk body (Advanced.parse (Advanced.renderPostgres (.doBlock ast)))
    SQLean.Tests.assert (again == .doBlock ast) body
  for (body, reason) in [
    ("BEGIN RAISE SQLSTATE 'a0000'; END", "plpgsql_condition"),
    ("BEGIN RAISE '%%' USING MESSAGE='again'; END", "plpgsql_raise_conflict"),
    ("BEGIN RAISE USING ERRCODE='22012', ERRCODE='00000'; END", "plpgsql_raise_conflict"),
    ("BEGIN RAISE USING MESSAGE='', MESSAGE=NULL; END", "plpgsql_raise_null"),
    ("DECLARE division_by_zero int; BEGIN RAISE division_by_zero; END", "plpgsql_condition"),
    ("BEGIN RAISE '%%', 5 USING HINT='x'; END", "plpgsql_raise_format"),
    ("DECLARE s text; BEGIN RAISE USING MESSAGE=s; END", "plpgsql_raise_nullable"),
    ("DECLARE s text; BEGIN RAISE USING ERRCODE=s; END", "plpgsql_raise_dynamic_code")] do
    let ast ← expectOk body (parsePLBlock body)
    match PLpgSQL.check .basicV37 1024 ast with
    | .error (.invalid d) | .error (.unsupported d) => SQLean.Tests.assert (d.code == reason) body
    | _ => throw (IO.userError body)
  for src in ["BEGIN RAISE USING; END", "BEGIN RAISE INFO; END", "BEGIN RAISE USING bogus='x'; END",
      "BEGIN RAISE SQLSTATE 22012; END", "BEGIN RAISE WARNING USING MESSAGE 'x'; END"] do
    SQLean.Tests.assert ((parsePLBlock src).isOk == false) src

end SQLean.Tests
