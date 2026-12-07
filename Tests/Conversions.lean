import SQLean.ConversionContract.Checker
import SQLean.ConversionContract.Json
import SQLean.Parser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced ConversionContract

example (c : Certificate inventory cmd) : Transition c.before cmd c.after := c.step

example (refuted : IdentityRefuted s cmd code) : ¬ Transition s cmd after := refuted.excludes

/-- Replay native error observations against the independent source judgment. -/
def checkConversionIdentityRefutations (schemaFile casesFile : System.FilePath) : IO Nat := do
  let some state ← expectOk "conversion snapshot" (ConversionContract.decode (← IO.FS.readFile schemaFile)) |
    throw (IO.userError "expected a conversion catalog")
  SQLean.Tests.assert (legal state) "malformed conversion catalog"
  let json ← expectOk "refutation inputs" (Lean.Json.parse (← IO.FS.readFile casesFile))
  let cases : List (String × String) ← expectOk "refutation cases" (Lean.fromJson? json)
  for (sql,code) in cases do
    let .conversionDDL cmd ← expectOk sql (Advanced.parse sql) | throw (IO.userError sql)
    let some ⟨_certificate⟩ := refuteIdentity? state cmd code | throw (IO.userError s!"unproved {code} for {sql}")
  return cases.length

def conversionTests : IO Nat := do
  let raw ← IO.FS.readFile "fixtures/statement_families/conversion-state.json"
  let some initial ← expectOk "conversion inventory" (ConversionContract.decode raw) |
    throw (IO.userError "missing conversion inventory")
  let mut s := initial
  for sql in ["CREATE CAST (app.shade AS text) WITH INOUT AS ASSIGNMENT",
      "DROP CAST (app.shade AS text)",
      "CREATE TRANSFORM FOR app.hstore LANGUAGE plpython3u (FROM SQL WITH FUNCTION app.hstore_to_plpython3(internal))",
      "DROP TRANSFORM FOR app.hstore LANGUAGE plpython3u"] do
    let stmt ← expectOk sql (Advanced.parse sql)
    let .conversionDDL cmd := stmt | throw (IO.userError sql)
    let again ← expectOk sql (Advanced.parse (Advanced.renderPostgres stmt))
    SQLean.Tests.assert (again == stmt) sql
    let cert ← expectOk sql ((check (some s) cmd).mapError reprStr)
    s := cert.after
  SQLean.Tests.assert (s == initial) "Cast and transform retraction"
  let .conversionDDL malformed ← expectOk "malformed handler" (Advanced.parse
      "CREATE TRANSFORM FOR int LANGUAGE sql (FROM SQL WITH FUNCTION bad.*)") | throw (IO.userError "conversion")
  let some ⟨_refutation⟩ := refuteIdentity? initial malformed "42601" | throw (IO.userError "missing syntax proof")
  return 5
end SQLean.Tests
