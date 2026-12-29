import SQLean.RoutineContract.SignatureInventory

namespace SQLean.Tests.SignatureInventory
open RoutineContract.SQLSignature.Inventory

private def env := "{\"tables\":[],\"typeCatalog\":{\"searchPath\":[\"pg_catalog\",\"public\"],\"closedNamespaces\":[\"pg_catalog\",\"public\"],\"enums\":[],\"relations\":[]}}"

private def missing? (sql : String) (ctx := env) : Option String := do
  let .ok (.routine r) := Advanced.parse sql | none
  let proof ← check? ctx sql r
  return proof.slot.ref.name

private def later := "CREATE FUNCTION f(a int, b missing) RETURNS int LANGUAGE sql AS 'SELECT 1'"
#guard missing? later == some "missing"
#guard (missing? later "{\"tables\":[]}").isNone
#guard (missing? later (env.replace "\"closedNamespaces\":[\"pg_catalog\",\"public\"]" "\"closedNamespaces\":[\"pg_catalog\"]")).isNone
#guard missing? "CREATE FUNCTION f() RETURNS missing LANGUAGE plpgsql AS 'BEGIN RETURN NULL; END'" == some "missing"
#guard (missing? "CREATE FUNCTION f() RETURNS int LANGUAGE sql AS 'SELECT 1'").isNone

end SQLean.Tests.SignatureInventory
