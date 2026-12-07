import SQLean.RelationAlterContract.Spec
import SQLean.TypeDefinitionContract.Json
namespace SQLean.RelationAlterContract
open Lean (Json toJson)
deriving instance Lean.FromJson, Lean.ToJson for Attribute
deriving instance Lean.FromJson, Lean.ToJson for Check
deriving instance Lean.FromJson, Lean.ToJson for Relation
deriving instance Lean.FromJson, Lean.ToJson for PhysicalField
deriving instance Lean.FromJson, Lean.ToJson for InheritanceField
deriving instance Lean.FromJson, Lean.ToJson for TableLinks
deriving instance Lean.FromJson, Lean.ToJson for CompositeType
deriving instance Lean.FromJson, Lean.ToJson for ClusterIndex
deriving instance Lean.FromJson, Lean.ToJson for Relationships
deriving instance Lean.FromJson, Lean.ToJson for State

def decode (source : String) : Except String (Option State) := do
  let raw ← Json.parse source
  let .ok fields := raw.getObjVal? "relationAlterState" | return none
  let s : State ← Lean.fromJson? fields
  let normalized := if fields.getObjVal? "relationships" |>.isOk then fields else fields.setObjVal! "relationships" .null
  unless toJson s == normalized do throw "Missing or unmodeled relation alteration catalog fields"
  return some s
end SQLean.RelationAlterContract
