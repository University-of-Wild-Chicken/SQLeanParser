import SQLean.PrivilegeContract.Checker
import Lean.Data.Json

namespace SQLean.PrivilegeContract
open Lean Advanced

deriving instance FromJson, ToJson for PrivilegeObjectKind
deriving instance FromJson, ToJson for ObjectId
deriving instance FromJson, ToJson for Object
deriving instance FromJson, ToJson for Entry
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some doc := (← (← Json.parse source).getObj?).get? "privilegeState" | return none
  let s : State ← fromJson? doc
  unless toJson s == doc do throw "Unexpected or missing fields in privilegeState"
  return some s

end SQLean.PrivilegeContract
