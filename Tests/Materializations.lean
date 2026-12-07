import SQLean.MaterializationContract.Checker
import SQLean.MaterializationContract.Json
import Tests.Support

namespace SQLean.Tests
open Advanced MaterializationContract

example (c : Certificate profile inventory cmd) : Valid profile c.before cmd c.after := c.transition

def materializationTests : IO Nat := do
  let raw ← IO.FS.readFile "fixtures/statement_families/materialization-state.json"
  let some initial ← expectOk "materialization inventory" (MaterializationContract.decode raw) |
    throw (IO.userError "missing materialization inventory")
  let mut s := initial
  for (sql, populated, rows) in [
      ("CREATE TABLE app.ct_copy AS SELECT 1 AS i", true, [[some "1"]]),
      ("CREATE MATERIALIZED VIEW app.ct_view AS SELECT i FROM app.ct_copy WITH NO DATA", false, []),
      ("REFRESH MATERIALIZED VIEW app.ct_view", true, [[some "1"]]),
      ("REFRESH MATERIALIZED VIEW app.ct_view WITH NO DATA", false, [])] do
    let stmt ← expectOk sql (Advanced.parse sql)
    let .materialization cmd := stmt | throw (IO.userError sql)
    let again ← expectOk sql (Advanced.parse (Advanced.renderPostgres stmt))
    SQLean.Tests.assert (again == stmt) sql
    let cert ← expectOk sql ((check .basicV37 (some s) cmd).mapError reprStr)
    s := cert.after
    let some store := s.stores.getLast? | throw (IO.userError "missing store")
    SQLean.Tests.assert (store.rows == rows && store.populated == populated &&
      store.columns == [⟨"i",⟨.int,[]⟩,true,none⟩]) sql
  return 4
end SQLean.Tests
