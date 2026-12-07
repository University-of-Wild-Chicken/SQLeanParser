import SQLean.TablespaceContract.Spec
import Lean.Data.Json
namespace SQLean.TablespaceContract
open Lean (Json toJson)
deriving instance Lean.FromJson for Advanced.TablespaceOption
instance : Lean.ToJson Advanced.TablespaceOption where
  toJson o := Json.mkObj ([("name",toJson o.name),("value",toJson o.value)] ++
    o.optionNamespace.toList.map (fun n => ("optionNamespace",toJson n)))
deriving instance Lean.FromJson, Lean.ToJson for Grant
deriving instance Lean.FromJson, Lean.ToJson for Row
deriving instance Lean.FromJson, Lean.ToJson for State

def decode (source : String) : Except String State := do
  let raw ← Json.parse source
  let state : State ← Lean.fromJson? raw
  unless toJson state == raw do throw "Missing or unmodeled tablespace state field"
  return state
end SQLean.TablespaceContract
