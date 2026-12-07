import Lean
import SQLean.AdvancedParser
import SQLean.MutationTreeContract.Checker
import SQLean.SchemaJson
import Tests.Support

namespace SQLean.Tests
open Advanced MutationTreeContract

/-- Check every concrete SQLSTATE refutation, and every successful descriptor
against native PREPARE. Unresolved rules are counted separately. -/
def replayMutationTargets (schemaFile casesFile : String) : IO (Nat × Nat × Nat) := do
  let catalog ← expectOk "mutation target catalog" (Advanced.decodeCatalogJson (← IO.FS.readFile schemaFile))
  let j ← expectOk "mutation test observations" (Lean.Json.parse (← IO.FS.readFile casesFile))
  let cases : List (String × String × List String) ← expectOk "native mutation outcomes" (Lean.fromJson? j)
  let mut refutations := 0
  let mut certified := 0
  let mut unresolved := 0
  for (sql,code,names) in cases do
    let tree ← expectOk sql (Advanced.parseMutationTree sql)
    let p := SelectContract.Profile.basicV37
    if let some derivedState :=  issue catalog tree then
      SQLean.Tests.assert (derivedState == code) s!"{sql}: expected native {code}, derived {derivedState}"
      let some ⟨_proof⟩ := refute? p catalog [] tree code | throw (IO.userError s!"missing {code} proof for {sql}")
      refutations := refutations + 1
    else
      match MutationTreeContract.check p catalog [] tree 1024 with
      | .ok cert =>
        SQLean.Tests.assert (code == "00000" && names == cert.output.map (·.name)) s!"{sql}: expected {code}, {names}"
        certified := certified + 1
      | .error (.invalid _) =>
        SQLean.Tests.assert (code != "00000") s!"{sql}: rejected a natively valid mutation"
        unresolved := unresolved + 1
      | .error _ => unresolved := unresolved + 1
  return (refutations,certified,unresolved)

end SQLean.Tests
