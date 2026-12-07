import SQLean.IndexDefinitionContract.Spec
import Lean.Data.Json

namespace SQLean.IndexDefinitionContract
open Lean
deriving instance FromJson, ToJson for Space
deriving instance FromJson, ToJson for Layout
deriving instance ToJson for Key
deriving instance ToJson for Entry

def decode (source : String) : Except String (Option Layout) := do
  let obj ← (← Json.parse source).getObj?
  let some l := obj.get? "indexLayout" | return none
  return some (← fromJson? l)

end SQLean.IndexDefinitionContract
