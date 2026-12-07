import SQLean.OpFamilyContract.Checker
import SQLean.OpFamilyContract.Json
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced OpFamilyContract

example (c : Certificate state cmd) : Transition c.before cmd c.after := c.step
example (c : Certificate state cmd) : legal c.after = true := c.outputValid

def operatorFamilyTests : IO Nat := do
  let raw ← IO.FS.readFile "fixtures/statement_families/operator-family-state.json"
  let some initial ← expectOk "operator families" (OpFamilyContract.decode raw) | throw (IO.userError "missing state")
  let mut s := initial
  for sql in ["CREATE OPERATOR FAMILY app.ints USING hash",
      "CREATE OPERATOR CLASS hints FOR TYPE int USING hash FAMILY ints AS OPERATOR 1 =, FUNCTION 1 pg_catalog.hashint4(integer)",
      "ALTER OPERATOR FAMILY ints USING hash ADD FUNCTION 2 (integer) pg_catalog.hashint4extended(integer,bigint)",
      "DROP OPERATOR CLASS app.hints USING hash", "DROP OPERATOR FAMILY ints USING hash"] do
    let stmt ← expectOk sql (Advanced.parse sql)
    let .opFamily cmd := stmt | throw (IO.userError sql)
    let canonical ← expectOk sql (Advanced.parse (Advanced.renderPostgres stmt))
    SQLean.Tests.assert (canonical == stmt) sql
    let c ← expectOk sql ((OpFamilyContract.check (some s) cmd).mapError reprStr)
    s := c.after
    if cmd.action matches .drop true .. then
      SQLean.Tests.assert (s.classes.isEmpty && s.members.map (·.oid) == [425] &&
        s.members.all (·.boundClass.isNone)) "DROP CLASS must preserve the loose extended hash function"
  SQLean.Tests.assert (s == initial) "DROP FAMILY removes the loose member"
  return 5
end SQLean.Tests
