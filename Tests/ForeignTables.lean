import SQLean.ForeignTableContract.Checker
import SQLean.ForeignTableContract.Json
import SQLean.ForeignContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced ForeignTableContract

example (c : Certificate foreignState state cmd) : Transition c.foreign c.before cmd c.after := c.step

example (failed : DefinitionRefuted f s cmd code) : ¬ Transition f s cmd after := failed.excludes

def checkForeignDefinitionRefutations (schemaFile casesFile : System.FilePath) : IO Nat := do
  let raw ← IO.FS.readFile schemaFile
  let some f ← expectOk "foreign server catalog" (ForeignContract.decode raw) | throw (IO.userError "missing server catalog")
  let some s ← expectOk "foreign table catalog" (ForeignTableContract.decode raw) | throw (IO.userError "missing table catalog")
  SQLean.Tests.assert (ForeignContract.wellFormed f && legal f s) "malformed foreign catalog"
  let j ← expectOk "foreign refutation list" (Lean.Json.parse (← IO.FS.readFile casesFile))
  let cases : List (String × String) ← expectOk "foreign refutation cases" (Lean.fromJson? j)
  for (sql,code) in cases do
    let .foreignTable c ← expectOk sql (Advanced.parse sql) | throw (IO.userError sql)
    let some ⟨_proof⟩ := refuteDefinition? f s c code | throw (IO.userError s!"missing {code} proof for {sql}")
  return cases.length

example : ForeignContract.unnamed [] [⟨false,some ["f"]⟩,⟨false,none⟩] = .error .function := by rfl
example : ForeignContract.unnamed [] [⟨false,none⟩,⟨false,some ["f"]⟩] = .error .conflict := by rfl

def foreignTableTests : IO Nat := do
  let sql := "CREATE FOREIGN DATA WRAPPER w NO VALIDATOR HANDLER h"
  let stmt ← expectOk sql (Advanced.parse sql)
  let functions : List ForeignFunction := [⟨true,none⟩,⟨false,some ["h"]⟩]
  SQLean.Tests.assert (stmt == .foreignDDL (.wrapper true "w" functions [])) "NO VALIDATOR consumed HANDLER"
  let canonical ← expectOk sql (Advanced.parse (Advanced.renderPostgres stmt))
  SQLean.Tests.assert (canonical == stmt) sql
  let src ← IO.FS.readFile "fixtures/statement_families/foreign-table-state.json"
  let some f ← expectOk "server" (ForeignContract.decode src) | throw (IO.userError "missing server")
  let some initial ← expectOk "tables" (ForeignTableContract.decode src) | throw (IO.userError "missing tables")
  let mut s := initial
  for sql in ["CREATE FOREIGN TABLE link (value integer OPTIONS (column_name 'n')) SERVER loopback",
      "IMPORT FOREIGN SCHEMA remote LIMIT TO (items) FROM SERVER loopback INTO app"] do
    let stmt ← expectOk sql (Advanced.parse sql)
    let .foreignTable cmd := stmt | throw (IO.userError sql)
    let canonical ← expectOk sql (Advanced.parse (Advanced.renderPostgres stmt))
    SQLean.Tests.assert (canonical == stmt) sql
    let c ← expectOk sql ((ForeignTableContract.check (some f) (some s) cmd).mapError reprStr)
    s := c.after
  let some t := s.tables.getLast? | throw (IO.userError "missing import")
  SQLean.Tests.assert (t.options == [("schema_name","remote"),("table_name","items")] &&
    t.columns == [⟨"id",⟨"int4",-1,none⟩,true,none,[("column_name","id")]⟩]) "Import binds remote names and nullability"
  return 2
end SQLean.Tests
