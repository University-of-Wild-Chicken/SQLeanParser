import SQLean.LanguageRoutineContract.Checker
import Lean.Data.Json
namespace SQLean.LanguageRoutineContract
open Lean
deriving instance FromJson, ToJson for TypeBinding
deriving instance FromJson, ToJson for Language
deriving instance FromJson, ToJson for Identity
deriving instance FromJson, ToJson for Library
deriving instance FromJson, ToJson for DeclarationRelation
deriving instance FromJson, ToJson for State
deriving instance ToJson for Attributes
deriving instance ToJson for ParameterLayout
deriving instance ToJson for ProcRow

def ProcRow.reportJson (row : ProcRow) : Json :=
  match toJson row with
  | .obj fields =>
    let fields := (fields.erase "costScale").erase "rowsScale"
    let fields := fields.insert "cost" (.num ⟨row.cost,row.costScale⟩)
    let fields := fields.insert "rows" (.num ⟨row.rows,row.rowsScale⟩)
    let fields := if row.configuration.isSome then fields else fields.erase "configuration"
    let fields := if row.parameterLayout.isSome then fields else fields.erase "parameterLayout"
    .obj (if row.argumentNames.isSome then fields else fields.erase "argumentNames")
  | other => other

def decode (source : String) : Except String (Option State) := do
  let some doc := (← (← Json.parse source).getObj?).get? "languageRoutineState" | return none
  let mut obj ← doc.getObj?
  for (key,value) in [("temporarySchema",Json.null),("closedTypes",Json.bool false),("freshShellTypes",Json.bool false),
      ("registerSql",Json.bool false),("configurationRoles",Json.null),("textSearchConfigs",Json.null),("visibleRelations",Json.null),("checkFunctionBodies",Json.bool true),("plpgsqlValidator",Json.null),("transformTypeIds",Json.arr #[]),
      ("transforms",Json.arr #[]),("closedTransforms",Json.bool false),("declarationRelations",Json.arr #[])] do
    unless obj.contains key do obj := obj.insert key value
  if let some types := obj.get? "types" then
    let entries ← (← types.getArr?).mapM fun entry => do
      let fields ← entry.getObj?
      return Json.obj (if fields.contains "composite" then fields else fields.insert "composite" Json.null)
    obj := obj.insert "types" (.arr entries)
  let s : State ← fromJson? (Json.obj obj)
  if s.freshShellTypes then throw "Shell allocation is reserved for the initial catalog"
  if s.temporarySchema == some "pg_temp" then throw "A supplied temporarySchema needs its physical namespace"
  unless toJson s == Json.obj obj do throw "Unexpected or missing fields in languageRoutineState"
  return some s

end SQLean.LanguageRoutineContract
