import SQLean.WrittenDomainContract.Spec
import SQLean.TypeDefinitionContract.Json
namespace SQLean.WrittenDomainContract
open Lean (Json toJson)
deriving instance Lean.FromJson, Lean.ToJson for CatalogType
deriving instance Lean.FromJson, Lean.ToJson for ExpressionCheck
deriving instance Lean.FromJson, Lean.ToJson for Entry
deriving instance Lean.FromJson, Lean.ToJson for State

def decode (source : String) : Except String (Option State) := do
  let raw ← Json.parse source
  let .ok fields := raw.getObjVal? "domainState" | return none
  let s : State ← Lean.fromJson? fields
  unless toJson s == fields do throw "Missing or unmodeled domain catalog fields"
  return some s
end SQLean.WrittenDomainContract
