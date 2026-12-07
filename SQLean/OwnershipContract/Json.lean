import SQLean.OwnershipContract.Checker
import SQLean.PrivilegeContract.Json

namespace SQLean.OwnershipContract
open Lean
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some doc := (← (← Json.parse source).getObj?).get? "ownershipState" | return none
  let state : State ← fromJson? doc
  unless toJson state == doc do throw "Unexpected or missing fields in ownershipState"
  return some state

end SQLean.OwnershipContract
