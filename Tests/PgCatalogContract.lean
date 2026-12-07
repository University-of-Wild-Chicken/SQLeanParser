import SQLean.BackendEffectContract.Checker
import SQLean.PgCatalogContract.Checker
import SQLean.PgCatalogContract.Json
import SQLean.AdvancedParser
import Tests.Support

namespace SQLean.Tests
open Advanced PgCatalogContract

example : Relation.pgClass.fields.length = 33 := rfl
example : Relation.pgNamespace.fields.length = 4 := rfl
example : Relation.pgStatActivity.fields.length = 22 := rfl

def pgCatalogTests : IO Nat := do
  let registry : Registry := ⟨relations⟩
  let q ← expectOk "catalog query" <| Advanced.parseQuery
    "SELECT c.oid, c.relkind, n.nspacl FROM pg_catalog.pg_class c JOIN pg_catalog.pg_namespace n ON n.oid=c.relnamespace WHERE c.relkind='i'"
  let cert ← expectOk "catalog bindings" ((PgCatalogContract.check .basicV37 registry [] [] q 1024).mapError reprStr)
  have _read := cert.valid
  SQLean.Tests.assert (cert.output.map (·.type.base) == [.catalogAtom .oid, .catalogAtom .internalChar,
    .array (.catalogAtom .aclitem)]) "system output lost native OID, internal char, or ACL identity"
  let unqualified ← expectOk "unqualified" (Advanced.parseQuery "SELECT oid FROM pg_class")
  let hidden : Registry := ⟨[.pgNamespace,.pgStatActivity]⟩
  expectError "unqualified hidden relation" (PgCatalogContract.check .basicV37 hidden [] [] unqualified 1024)
  let target : CatalogTable := {name := "pg_class", schema := some "app", exposeUnqualified := true, columns := []}
  SQLean.Tests.assert (!PgCatalogContract.handles [target] unqualified) "system registry intercepted an app relation"
  expectError "conflicting visibility" (PgCatalogContract.check .basicV37 registry [target] [] q 1024)
  expectError "missing registered fields" (PgCatalogContract.decode "{}")
  expectError "system bounds" (PgCatalogContract.check .basicV37 registry [] [] q 0)
  let notify ← expectOk "backend call" <| Advanced.parseQuery "SELECT pg_notify('topic','payload') AS delivered"
  let effect ← expectOk "void descriptor" ((BackendEffectContract.check 1024 .basicV37 [] notify).mapError reprStr)
  have _statement := effect.valid
  SQLean.Tests.assert (effect.label == "delivered") "wrong top-level VOID result label"
  let nested ← expectOk "array context" <| Advanced.parseQuery "SELECT ARRAY[pg_notify('a','b')]"
  expectError "VOID inside array" (SelectContract.checkQuery .basicV37 [] [] nested)
  expectError "backend bounds" (BackendEffectContract.check 0 .basicV37 [] notify)
  return 9

end SQLean.Tests
