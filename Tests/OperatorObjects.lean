import SQLean.OperatorObjectContract.Checker
import SQLean.OperatorObjectContract.Json
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced OperatorObjectContract

example (cert : Certificate input cmd) : Transition cert.before cmd cert.after := cert.step

def operatorObjectTests : IO Nat := do
  let raw ← IO.FS.readFile "fixtures/statement_families/operator-object-state.json"
  let some initial ← expectOk "operator objects" (OperatorObjectContract.decode raw) | throw (IO.userError "missing registry")
  let mut s := initial
  for sql in ["ALTER OPERATOR app.=== (int,int) SET (RESTRICT = pg_catalog.eqsel, JOIN = eqjoinsel)",
      "DROP OPERATOR app.=== (integer,integer)", "DROP AGGREGATE app.total(int)"] do
    let stmt ← expectOk sql (Advanced.parse sql)
    let .operatorObject cmd := stmt | throw (IO.userError sql)
    let canonical ← expectOk sql (Advanced.parse (Advanced.renderPostgres stmt))
    SQLean.Tests.assert (canonical == stmt) sql
    let c ← expectOk sql ((OperatorObjectContract.check (some s) cmd).mapError reprStr)
    s := c.after
    if cmd matches .alter .. then
      SQLean.Tests.assert (s.operators.any (fun x => x.name == "===" && x.restriction > 0 && x.joinEstimator > 0)) "Set selectivity OIDs"
  SQLean.Tests.assert (s.operators.all (fun x => x.name != "===" && x.negator == 0)) "Clear reciprocal negator"
  SQLean.Tests.assert (s.aggregates.length + 1 == initial.aggregates.length) "Remove one aggregate overload"
  return 3

end SQLean.Tests
