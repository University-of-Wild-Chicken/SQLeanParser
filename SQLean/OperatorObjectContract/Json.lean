import SQLean.OperatorObjectContract.Spec
import SQLean.ConversionContract.Json
namespace SQLean.OperatorObjectContract
open Lean (Json toJson)
deriving instance Lean.FromJson, Lean.ToJson for Row, Aggregate, State
def decode (source : String) : Except String (Option State) := do
  let raw ← Json.parse source
  let .ok fields := raw.getObjVal? "operatorObjectState" | return none
  let state : State ← Lean.fromJson? fields
  unless toJson state == fields do throw "Missing or unmodeled operator/aggregate catalog fields"
  return some state
end SQLean.OperatorObjectContract
