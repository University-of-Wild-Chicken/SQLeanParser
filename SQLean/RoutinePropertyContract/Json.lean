import SQLean.RoutinePropertyContract.Checker
import Lean.Data.Json

namespace SQLean.RoutinePropertyContract
open Lean
deriving instance FromJson, ToJson for SupportFunction
deriving instance FromJson, ToJson for Attributes
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some doc := (← (← Json.parse source).getObj?).get? "routinePropertyState" | return none
  let s : State ← fromJson? doc
  unless toJson s == doc do throw "Unexpected or missing fields in routinePropertyState"
  return some s

end SQLean.RoutinePropertyContract
