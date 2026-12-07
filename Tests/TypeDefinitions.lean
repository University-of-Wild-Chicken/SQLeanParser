import SQLean.TypeDefinitionContract.Checker
import SQLean.TypeDefinitionContract.Json
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced TypeDefinitionContract

example (c : Certificate state cmd) : Transition c.before cmd c.after := c.step

def typeDefinitionTests : IO Nat := do
  let fixture ← IO.FS.readFile "fixtures/statement_families/type-definition-state.json"
  let some initial ← expectOk "type catalog" (TypeDefinitionContract.decode fixture) |
    throw (IO.userError "missing type definition catalog")
  let mut s := initial
  for sql in [
      "CREATE DOMAIN app.positive AS INTEGER DEFAULT 5 CONSTRAINT above_zero CHECK (VALUE > 0)",
      "ALTER DOMAIN app.positive SET DEFAULT '7'",
      "ALTER DOMAIN app.positive ADD CONSTRAINT cap CHECK (VALUE < 64) NOT VALID",
      "ALTER DOMAIN app.positive VALIDATE CONSTRAINT cap",
      "ALTER TYPE app.pair ADD ATTRIBUTE x VARCHAR(4)",
      "ALTER TYPE app.pair DROP ATTRIBUTE x",
      "ALTER TYPE app.pair ADD ATTRIBUTE x BIGINT",
      "ALTER TYPE app.payload SET (STORAGE = main)"] do
    let stmt ← expectOk sql (Advanced.parse sql)
    let .typeDefinition cmd := stmt | throw (IO.userError sql)
    let canonical ← expectOk sql (Advanced.parse (Advanced.renderPostgres stmt))
    SQLean.Tests.assert (canonical == stmt) sql
    let cert ← expectOk sql ((TypeDefinitionContract.check (some s) cmd).mapError reprStr)
    s := cert.after
  let some domain := s.domains.head? | throw (IO.userError "missing domain")
  SQLean.Tests.assert (domain.defaultValue == some 7 && domain.constraints.length == 2 &&
    domain.constraints.all (·.validated)) "Domain validation and normalized typed default"
  let some comp := s.composites.head? | throw (IO.userError "missing composite")
  SQLean.Tests.assert (comp.slots == [none,some ⟨"x",⟨"int8",-1,none⟩⟩]) "Preserve dropped physical attributes"
  SQLean.Tests.assert (s.bases.head?.any (·.storage == "main")) "Base type storage"
  return 8
end SQLean.Tests
