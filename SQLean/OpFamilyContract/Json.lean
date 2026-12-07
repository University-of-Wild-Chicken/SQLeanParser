import SQLean.OpFamilyContract.Spec
import Lean.Data.Json.FromToJson.Basic
import Lean.Data.Json.Parser

namespace SQLean.OpFamilyContract
open Lean (Json toJson)
deriving instance Lean.FromJson, Lean.ToJson for Key, Family, Class, Slot, Prototype, Member, State

def decode (source : String) : Except String (Option State) := do
  let raw ← Json.parse source
  let .ok fields := raw.getObjVal? "operatorFamilyState" | return none
  let state : State ← Lean.fromJson? fields
  unless toJson state == fields do throw "Missing or unmodeled operator class/family inventory fields"
  return some state
end SQLean.OpFamilyContract
