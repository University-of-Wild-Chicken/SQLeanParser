import Lean.Data.Json
import SQLean.ConversionContract.Spec
namespace SQLean.ConversionContract
open Lean (Json toJson)
deriving instance Lean.FromJson, Lean.ToJson for TypeEntry
deriving instance Lean.FromJson, Lean.ToJson for Proc
deriving instance Lean.FromJson, Lean.ToJson for Language
deriving instance Lean.FromJson, Lean.ToJson for Dependency
deriving instance Lean.FromJson, Lean.ToJson for CastRow
deriving instance Lean.FromJson, Lean.ToJson for Transform
deriving instance Lean.FromJson, Lean.ToJson for TypeAnchor
deriving instance Lean.FromJson, Lean.ToJson for IdentityScope
deriving instance Lean.FromJson, Lean.ToJson for State

def decode (source : String) : Except String (Option State) := do
  let raw ← Json.parse source
  let .ok fields := raw.getObjVal? "conversionState" | return none
  let s : State ← Lean.fromJson? fields
  unless toJson s == fields do throw "Missing or unmodeled conversion inventory fields"
  return some s
end SQLean.ConversionContract
