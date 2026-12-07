import SQLean.SchemaContract.Spec
import Lean.Data.Json

namespace SQLean.SchemaContract
open Lean

private def keys (value : Json) (expected : List String) : Except String Unit := do
  for (key, _) in (← value.getObj?).toList do
    unless expected.contains key do throw s!"unknown schemaState field {key}"

def decodeEnvironment (source : String) : Except String (Option Context) := do
  let fields ← (← Json.parse source).getObj?
  let some state := fields.get? "schemaState" | return none
  keys state ["roles", "sessionUser", "currentUser", "databaseCreate", "settableRoles", "namespaces"]
  let entries ← (← (← state.getObjVal? "namespaces").getArr?).toList.mapM fun value => do
    keys value ["name", "owner"]
    return NamespaceEntry.mk (← value.getObjValAs? String "name") (← value.getObjValAs? String "owner")
  return some ⟨← state.getObjValAs? (List String) "roles", ← state.getObjValAs? String "sessionUser",
    ← state.getObjValAs? String "currentUser", ← state.getObjValAs? Bool "databaseCreate",
    ← state.getObjValAs? (List String) "settableRoles", entries⟩

def namespacesJson (entries : List NamespaceEntry) : Json := toJson (entries.map fun e =>
  Json.mkObj [("name", toJson e.name), ("owner", toJson e.owner)])

end SQLean.SchemaContract
