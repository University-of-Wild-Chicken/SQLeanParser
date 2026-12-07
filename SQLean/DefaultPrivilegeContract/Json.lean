import SQLean.DefaultPrivilegeContract.Spec
import Lean.Data.Json
namespace SQLean.DefaultPrivilegeContract
open Advanced
open Lean (Json toJson)

instance : Lean.ToJson DefaultPrivilegeKind := ⟨fun k => toJson k.sql.toLower⟩
instance : Lean.FromJson DefaultPrivilegeKind := ⟨fun j => do
  match ← j.getStr? with
  | "tables" => pure .tables | "sequences" => pure .sequences | "routines" => pure .routines
  | "types" => pure .types | "schemas" => pure .schemas | _ => throw "unknown pg_default_acl object kind"⟩
deriving instance Lean.ToJson, Lean.FromJson for Key
deriving instance Lean.ToJson, Lean.FromJson for Right
deriving instance Lean.ToJson, Lean.FromJson for Template
deriving instance Lean.ToJson, Lean.FromJson for Registry

def readRegistry (source : String) : Except String (Option Registry) := do
  let some j := (← (← Json.parse source).getObj?).get? "defaultPrivilegeState" | return none
  let exact := fun (obj : Json) (names : List String) => do
    for (key,_) in (← obj.getObj?).toList do unless names.contains key do throw s!"unknown default privilege field {key}"
    for n in names do let _ ← obj.getObjVal? n; pure ()
  exact j ["database","rows","externalObjectClear"]
  for t in ← (← j.getObjVal? "rows").getArr? do
    exact t ["key","acl"]
    exact (← t.getObjVal? "key") ["owner","schema","kind"]
    for a in ← (← t.getObjVal? "acl").getArr? do exact a ["grantee","privilege","grantable"]
  return some (← Lean.fromJson? j)
end SQLean.DefaultPrivilegeContract
