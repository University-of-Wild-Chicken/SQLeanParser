import SQLean.RelationAlterContract.Checker
import SQLean.RelationAlterContract.Json
import SQLean.AdvancedParser
import Tests.Support

namespace SQLean.Tests
open Advanced RelationAlterContract

def checkRelationAlterationRefutations (schemaFile casesFile : String) : IO Nat := do
  let some s ← expectOk "relation alteration catalog" (RelationAlterContract.decode (← IO.FS.readFile schemaFile))
    | throw (IO.userError "missing relation alteration catalog")
  SQLean.Tests.assert (legal s) "malformed relation alteration catalog"
  let j ← expectOk "relation alteration refutations" (Lean.Json.parse (← IO.FS.readFile casesFile))
  let cases : List (String × String) ← expectOk "relation alteration observations" (Lean.fromJson? j)
  for (sql,code) in cases do
    let statement ← expectOk sql (Advanced.parse sql)
    let cmd ← match statement with
      | .relationAlteration cmd => pure cmd
      | .alterTable table actions =>
        let some cmd := bindAttribute table actions | throw (IO.userError sql)
        pure cmd
      | _ => throw (IO.userError sql)
    let some ⟨_rejection⟩ := refute? s cmd code | throw (IO.userError s!"missing {code} proof for {sql}")
  return cases.length
end SQLean.Tests
