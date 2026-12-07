import SQLean.IndexInferenceContract.Spec
import SQLean.SequenceContract.Json
namespace SQLean.IndexInferenceContract
open Lean (Json toJson)
deriving instance Lean.ToJson, Lean.FromJson for FunctionEntry, Atom, IndexEntry, State

def decode (source : String) : Except String (Option State) := do
  let j ← Json.parse source
  let .ok raw := j.getObjVal? "indexInferenceState" | return none
  let state : State ← Lean.fromJson? raw
  unless toJson state == raw do throw "Missing or unmodeled index inference metadata"
  return some state
end SQLean.IndexInferenceContract
