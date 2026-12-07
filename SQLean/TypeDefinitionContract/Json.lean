import Lean.Data.Json
import SQLean.TypeDefinitionContract.Spec
namespace SQLean.TypeDefinitionContract
open Lean (Json toJson)
deriving instance Lean.FromJson, Lean.ToJson for Advanced.ComparisonOp
deriving instance Lean.FromJson, Lean.ToJson for Advanced.DomainPredicate
deriving instance Lean.FromJson, Lean.ToJson for Id
deriving instance Lean.FromJson, Lean.ToJson for FieldType
deriving instance Lean.FromJson, Lean.ToJson for Attribute
deriving instance Lean.FromJson, Lean.ToJson for Constraint
deriving instance Lean.FromJson, Lean.ToJson for Domain
deriving instance Lean.FromJson, Lean.ToJson for Composite
deriving instance Lean.FromJson, Lean.ToJson for BaseType
deriving instance Lean.FromJson, Lean.ToJson for State

def decode (source : String) : Except String (Option State) := do
  let raw ← Json.parse source
  let .ok fields := raw.getObjVal? "typeDefinitionState" | return none
  let s : State ← Lean.fromJson? fields
  unless toJson s == fields do throw "Missing or unmodeled type-definition inventory fields"
  return some s
end SQLean.TypeDefinitionContract
