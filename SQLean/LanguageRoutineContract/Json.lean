import SQLean.LanguageRoutineContract.Checker
import Lean.Data.Json
namespace SQLean.LanguageRoutineContract
open Lean
deriving instance FromJson, ToJson for TypeBinding
deriving instance FromJson, ToJson for Language
deriving instance FromJson, ToJson for Identity
deriving instance FromJson, ToJson for Library
deriving instance FromJson, ToJson for State
deriving instance ToJson for Attributes
deriving instance ToJson for ProcRow

def ProcRow.reportJson (row : ProcRow) : Json :=
  let json := toJson row
  if row.argumentNames.isSome then json else
    match json with
    | .obj fields => .obj (fields.erase "argumentNames")
    | other => other

def decode (source : String) : Except String (Option State) := do
  let some doc := (← (← Json.parse source).getObj?).get? "languageRoutineState" | return none
  let mut obj ← doc.getObj?
  for (key,value) in [("checkFunctionBodies",Json.bool true),("plpgsqlValidator",Json.null),("transformTypeIds",Json.arr #[]),
      ("transforms",Json.arr #[]),("closedTransforms",Json.bool false)] do
    unless obj.contains key do obj := obj.insert key value
  let s : State ← fromJson? (Json.obj obj)
  unless toJson s == Json.obj obj do throw "Unexpected or missing fields in languageRoutineState"
  return some s

end SQLean.LanguageRoutineContract
