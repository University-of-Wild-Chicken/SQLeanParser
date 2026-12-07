import SQLean.WrittenDomainContract.Checker
import SQLean.WrittenDomainContract.Json
import SQLean.AdvancedParser
import Tests.Support

namespace SQLean.Tests
open Advanced WrittenDomainContract

def checkWrittenDomainRefutations (schemaFile casesFile : String) : IO Nat := do
  let some s ← expectOk "domain catalog" (WrittenDomainContract.decode (← IO.FS.readFile schemaFile))
    | throw (IO.userError "missing domain catalog")
  SQLean.Tests.assert (legal s) "malformed domain catalog"
  let j ← expectOk "domain refutations" (Lean.Json.parse (← IO.FS.readFile casesFile))
  let cases : List (String × String) ← expectOk "domain observations" (Lean.fromJson? j)
  for (sql,code) in cases do
    let stmt ← expectOk sql (Advanced.parse sql)
    let candidate : Option WrittenDomain := match stmt with
      | .writtenDomain d => some d | .typeDefinition t => ofTypeDefinition t | _ => none
    let some cmd := candidate | throw (IO.userError sql)
    let some ⟨_rejection⟩ := refute? s cmd code | throw (IO.userError s!"missing {code} proof for {sql}")
  return cases.length
end SQLean.Tests
