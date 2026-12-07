import SQLean.IndexContract.Spec
import Lean.Data.Json

namespace SQLean.IndexContract
open Lean

deriving instance FromJson, ToJson for ObjectName
deriving instance FromJson, ToJson for Key
deriving instance FromJson, ToJson for Entry
deriving instance FromJson, ToJson for State

def decodeState (source : String) : Except String (Option State) := do
  let fields ← (← Json.parse source).getObj?
  let some state := fields.get? "indexState" | return none
  return some (← fromJson? state)

def successorJson (source : String) (tables : Json) (state : State) : Json := Id.run do
  let result := (Json.parse source).toOption.getD (Json.mkObj [])
  return (result.setObjVal! "tables" ((tables.getObjVal? "tables").toOption.getD (.arr #[]))).setObjVal! "indexState" (toJson state)

end SQLean.IndexContract
