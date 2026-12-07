import SQLean.LibraryLoadContract.Checker
import Lean.Data.Json

namespace SQLean.LibraryLoadContract
open Lean
deriving instance FromJson, ToJson for Library
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some doc := (← (← Json.parse source).getObj?).get? "libraryLoadState" | return none
  let s : State ← fromJson? doc
  unless toJson s == doc do throw "Unexpected or missing fields in libraryLoadState"
  return some s

end SQLean.LibraryLoadContract
