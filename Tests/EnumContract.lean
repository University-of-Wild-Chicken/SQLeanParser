import SQLean.EnumContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced NominalContract EnumContract

private def state : Snapshot :=
  {searchPath := ["pg_catalog","app"], enums := [], relations := [], closedNamespaces := ["app"], creationSchema := some "app"}

example (space : simpleCreate state ⟨"app","phase"⟩ = true) : Transition state ⟨none,"phase",.create ["todo","done"],none⟩
    (created state ⟨"app","phase"⟩ ["todo","done"]) :=
  .create rfl space (by decide) (by decide)

def enumContractTests : IO Nat := do
  let mut current := state
  for (source, labels) in [
      ("CREATE TYPE phase AS ENUM ('todo','done')", ["todo","done"]),
      ("ALTER TYPE phase ADD VALUE 'active' BEFORE 'done'", ["todo","active","done"]),
      ("ALTER TYPE app.phase RENAME VALUE 'active' TO 'progress'", ["todo","progress","done"]),
      ("ALTER TYPE app.phase ADD VALUE IF NOT EXISTS 'progress' AFTER 'missing'", ["todo","progress","done"])] do
    let .enumDDL cmd ← expectOk source (Advanced.parse source) | throw (IO.userError "missing typed enum DDL")
    let rebuilt ← expectOk "enum canonical" (Advanced.parse (Advanced.renderPostgres (.enumDDL cmd)))
    SQLean.Tests.assert (rebuilt == .enumDDL cmd) "enum syntax changed on render"
    let cert ← expectOk source ((EnumContract.check (some current) cmd).mapError reprStr)
    current := cert.output
    SQLean.Tests.assert (current.enums.map (·.labels) == [labels] && current.otherTypes == [⟨"app","_phase"⟩]) source
  pure 4

end SQLean.Tests
