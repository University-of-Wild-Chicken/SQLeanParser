import SQLean.AlterObjectContract.Checker
import Lean.Data.Json

namespace SQLean.AlterObjectContract
open Lean
deriving instance FromJson, ToJson for Kind
deriving instance FromJson, ToJson for Object
deriving instance FromJson, ToJson for Dependency
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some doc := (← (← Json.parse source).getObj?).get? "alterObjectState" | return none
  let s : State ← fromJson? doc
  unless toJson s == doc do throw "Unexpected or missing fields in alterObjectState"
  return some s

end SQLean.AlterObjectContract
