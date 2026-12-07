import SQLean.ExtensionContract.Spec
import SQLean.CommentContract.Json
namespace SQLean.ExtensionContract
open Lean (Json toJson)
deriving instance Lean.FromJson, Lean.ToJson for VersionControl
deriving instance Lean.FromJson, Lean.ToJson for Script
deriving instance Lean.FromJson, Lean.ToJson for Package
deriving instance Lean.FromJson, Lean.ToJson for Configuration
deriving instance Lean.FromJson, Lean.ToJson for Installed
deriving instance Lean.FromJson, Lean.ToJson for Acl
deriving instance Lean.FromJson, Lean.ToJson for Member
deriving instance Lean.FromJson, Lean.ToJson for State

def decode (source : String) : Except String (Option State) := do
  let data ← Json.parse source
  let .ok raw := data.getObjVal? "extensionState" | return none
  let state : State ← Lean.fromJson? raw
  unless toJson state == raw do throw "Missing or unmodeled extension snapshot fields"
  return some state
end SQLean.ExtensionContract
