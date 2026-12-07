import SQLean.CollationVersionContract.Checker
import Lean.Data.Json

namespace SQLean.CollationVersionContract
open Lean
deriving instance FromJson, ToJson for Row
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some doc := (← (← Json.parse source).getObj?).get? "collationVersionState" | return none
  let s : State ← fromJson? doc
  unless toJson s == doc do throw "Unexpected or missing fields in collationVersionState"
  return some s

end SQLean.CollationVersionContract
