import SQLean.TruncateContract.Checker
import SQLean.TruncateParser
import Tests.Support

namespace SQLean.Tests
open Advanced SelectContract TruncateContract

private def visibleTable : CatalogTable := {
  name := "items", schema := some "front",
  columns := [{name := "id", type := ⟨.int, []⟩}] }

private def hiddenTable := {visibleTable with schema := some "back", exposeUnqualified := false}

private def firstTarget : TruncateTarget := {name := "items", inheritance := .only}
private def secondTarget : TruncateTarget := {name := "items", schema := some "back", inheritance := .explicitDescendants}

/-- Bind an unqualified visible relation and a qualified hidden relation with
the same local name without appealing to checker acceptance. -/
example (front : ordinaryNamespace (some "front") = true)
    (back : ordinaryNamespace (some "back") = true) :
    Bindings [visibleTable, hiddenTable] [firstTarget, secondTarget]
    [visibleTable.identity, hiddenTable.identity] :=
  .cons (target := firstTarget) (table := visibleTable) rfl rfl rfl front
    (.cons (target := secondTarget) (table := hiddenTable) rfl back rfl back .nil)

def truncateContractTests : IO Nat := do
  let parsed ← expectOk "parse PostgreSQL TRUNCATE"
    ((TruncateParser.parse "TRUNCATE ONLY (items), back.items *, front.items RESTART IDENTITY CASCADE").mapError toString)
  SQLean.Tests.assert (parsed.first == firstTarget && parsed.rest.head? == some secondTarget &&
    parsed.restartIdentity && parsed.cascade) "wrong TRUNCATE options or target inheritance"
  let cert ← expectOk "bind standalone TRUNCATE tables"
    ((TruncateContract.check .basicV37 [visibleTable, hiddenTable] [] parsed).mapError reprStr)
  have _valid : Valid .basicV37 [visibleTable, hiddenTable] [] parsed cert.targets [] [visibleTable, hiddenTable] := cert.valid
  SQLean.Tests.assert (cert.targets == [visibleTable.identity, hiddenTable.identity]) "TRUNCATE physical identity deduplication"
  match TruncateContract.check .basicV37 [visibleTable, hiddenTable] [] parsed 2 with
  | .error (.inconclusive _) => pure ()
  | _ => throw (IO.userError "TRUNCATE exhausted target list returned a conclusive report")
  pure 3

end SQLean.Tests
