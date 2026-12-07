import SQLean.RenameContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced

example (c : RenameContract.Certificate s cmd) :
    RenameContract.transition c.before cmd = .ok c.after := c.written

private def checkedRename (sql : String) : IO RenameCommand := do
  let st ← expectOk sql (Advanced.parse sql)
  SQLean.Tests.assert ((← expectOk sql (Advanced.parse (renderPostgres st))) == st) sql
  let .objectRename cmd := st | throw (IO.userError s!"expected catalog rename: {sql}")
  return cmd

def renameTests : IO Nat := do
  let aggr ← checkedRename "ALTER AGGREGATE a(VARIADIC \"any\" ORDER BY VARIADIC \"any\") RENAME TO b"
  let .rename (.routine .aggregate ["a"] (some [a]) (some [b])) "b" := aggr | throw (IO.userError "aggregate identity")
  SQLean.Tests.assert (a.mode == .variadic && a == b) "ordered-set variadic signature"
  let func ← checkedRename "ALTER FUNCTION AUTHORIZATION RENAME TO f"
  SQLean.Tests.assert (func == .rename (.routine .function ["authorization"] none none) "f") "type/function keyword identity"
  let unicode ← checkedRename "ALTER VIEW test RENAME TO U&\"f!006fo\" UESCAPE '!'"
  SQLean.Tests.assert (unicode == .rename (.relation .view false ⟨"test",none,none,.descendants⟩ .relation) "foo") "decoded identifier"
  let c := String.ofList (List.replicate 63 'a')
  let long ← checkedRename ("ALTER VIEW test RENAME TO " ++ c ++ "尾")
  SQLean.Tests.assert (long == .rename (.relation .view false ⟨"test",none,none,.descendants⟩ .relation) c) "UTF-8 name clipping"
  for sql in ["ALTER ROLE CURRENT_ROLE RENAME TO x","ALTER GROUP x RENAME TO PUBLIC"] do
    let cmd ← checkedRename sql
    let .error (.invalid d) := RenameContract.check none cmd 100 | throw (IO.userError sql)
    SQLean.Tests.assert (d.code == "postgresql.42939") sql
  for sql in ["ALTER POLICY IF EXISTS p ON t RENAME TO q","ALTER TYPE composite_t RENAME ATTRIBUTE x TO y CASCADE",
              "ALTER MATERIALIZED VIEW IF EXISTS m RENAME COLUMN a TO b",
              "ALTER TABLE ONLY (app.t) RENAME CONSTRAINT c TO d"] do
    let cmd ← checkedRename sql
    SQLean.Tests.assert ((Advanced.parseSQLite sql).isOk == false) sql
    let .error (.unsupported _) := RenameContract.check none cmd 100 | throw (IO.userError sql)
  return 10

end SQLean.Tests
