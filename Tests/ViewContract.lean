import SQLean.ViewDefinitionContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced

private def viewSql (sql : String) : IO ViewStatement := do
  let .view cmd ← expectOk sql (Advanced.parse sql) | throw (IO.userError s!"expected view AST: {sql}")
  let rendered := Advanced.renderPostgres (.view cmd)
  let roundTrip ← expectOk rendered (Advanced.parse rendered)
  SQLean.Tests.assert (roundTrip == .view cmd) "view AST changed during rendering"
  return cmd

example (ordinary : ViewContract.ordinaryName (ViewContract.target none "v") = true) :
    ViewContract.Valid profile [] [⟨"public","v"⟩] (.drop none "v" false false) none [] :=
  .drop ordinary (by decide) (by decide)

def viewContractTests : IO Nat := do
  let good := ["CREATE VIEW v (a) AS SELECT 1, 2 AS b",
    "CREATE VIEW v AS VALUES (1, 'x')", "CREATE VIEW v AS SELECT 1", "CREATE VIEW v(ctid) AS SELECT 1",
    "CREATE VIEW app.v AS SELECT CAST(1 AS BIGINT) AS id",
    "CREATE VIEW v AS SELECT 'text' COLLATE \"C\" AS \"Exact\""]
  for sql in good do
    let cmd ← viewSql sql
    let cert ← expectOk sql ((ViewContract.check .basicV37 [] [] cmd).mapError reprStr)
    let some columns := cert.columns | throw (IO.userError "missing view descriptor")
    SQLean.Tests.assert (columns.all (·.type.nullable) && cert.after.length == 1) "view descriptor or inventory"
  for sql in ["CREATE VIEW v(a,b) AS SELECT 1", "CREATE VIEW v(a) AS SELECT 1, 2 AS a",
      "CREATE VIEW v AS SELECT 1, 2", "CREATE VIEW v AS SELECT $1", "DROP VIEW missing"] do
    expectError sql (ViewContract.check .basicV37 [] [] (← viewSql sql))
  let views : ViewContract.Catalog := [⟨"public","v"⟩, ⟨"other","v"⟩]
  let removed ← expectOk "DROP public view"
    ((ViewContract.check .basicV37 [] views (← viewSql "DROP VIEW IF EXISTS v CASCADE")).mapError reprStr)
  SQLean.Tests.assert (removed.after == [⟨"other","v"⟩] && removed.columns.isNone) "wrong view was removed"
  let noop ← expectOk "DROP absent view" ((ViewContract.check .basicV37 [] views
    (← viewSql "DROP VIEW IF EXISTS other.missing RESTRICT")).mapError reprStr)
  SQLean.Tests.assert (noop.after == views) "DROP IF EXISTS changed the inventory"
  let tables : Advanced.Catalog := [{name := "base", columns := [{name := "id", type := ⟨.int, []⟩}]}]
  for sql in ["DROP VIEW IF EXISTS base", "CREATE VIEW public.base AS SELECT 1"] do
    expectError sql (ViewContract.check .basicV37 tables [] (← viewSql sql))
  let drops ← expectOk "view drop target list" (Advanced.parse "DROP VIEW v, w")
  let .objectRemoval ⟨.relations .view false [["v"],["w"]],false,false⟩ := drops
    | throw (IO.userError "DROP VIEW target names or order changed")
  SQLean.Tests.assert ((← expectOk "view drop round trip" (Advanced.parse (Advanced.renderPostgres drops))) == drops)
    "plural DROP VIEW did not round trip"
  for sql in ["CREATE OR REPLACE VIEW v AS SELECT 1", "CREATE TEMP VIEW v AS SELECT 1",
      "CREATE RECURSIVE VIEW v(a) AS VALUES (1)"] do
    let cmd ← viewSql sql
    let _ ← expectOk sql ((ViewDefinitionContract.checkIn .basicV37 [] [] none none cmd 1024).mapError reprStr)
    expectError "SQLite configured view" (Advanced.parseSQLite sql)
  let _ ← viewSql "CREATE VIEW v AS SELECT 1 INTO t"
  for sql in good do expectError "SQLite view profile" (Advanced.parseSQLite sql)
  return good.length * 2 + 17

end SQLean.Tests
