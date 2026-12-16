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
deriving instance Lean.FromJson, Lean.ToJson for Environment
deriving instance Lean.FromJson for Relationships

-- Keep the original projection byte-for-byte when no environment is supplied.
instance : Lean.ToJson Relationships where
  toJson l := Json.mkObj <|
    [("tables",toJson l.tables),("indexes",toJson l.indexes),
     ("types",toJson l.types),("closedTypes",toJson l.closedTypes)] ++
    l.environment.toList.map fun e => ("environment",toJson e)

deriving instance Lean.FromJson, Lean.ToJson for State

def decode (source : String) : Except String (Option State) := do
  let raw ← Json.parse source
  let .ok fields := raw.getObjVal? "relationAlterState" | return none
  let s : State ← Lean.fromJson? fields
  let normalized := if fields.getObjVal? "relationships" |>.isOk then fields else fields.setObjVal! "relationships" .null
  unless toJson s == normalized do throw "Missing or unmodeled relation alteration catalog fields"
  return some s
end SQLean.RelationAlterContract
