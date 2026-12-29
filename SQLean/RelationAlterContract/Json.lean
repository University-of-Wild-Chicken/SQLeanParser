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
deriving instance Lean.FromJson, Lean.ToJson for IdentitySequence
deriving instance Lean.FromJson, Lean.ToJson for IdentitySlot
deriving instance Lean.FromJson, Lean.ToJson for PartitionKey
deriving instance Lean.FromJson, Lean.ToJson for ColumnStatistics
deriving instance Lean.FromJson, Lean.ToJson for HeapColumnSettings
deriving instance Lean.FromJson, Lean.ToJson for HeapSettings
deriving instance Lean.FromJson for Relationships

-- Keep the original projection byte-for-byte when optional inventories are omitted.
instance : Lean.ToJson Relationships where
  toJson l := Json.mkObj <|
    [("tables",toJson l.tables),("indexes",toJson l.indexes),
     ("types",toJson l.types),("closedTypes",toJson l.closedTypes)] ++
    l.environment.toList.map (fun e => ("environment",toJson e)) ++
    l.identitySlots.toList.map (fun slots => ("identitySlots",toJson slots)) ++
    l.partitionKeys.toList.map (fun keys => ("partitionKeys",toJson keys)) ++
    l.statistics.toList.map (fun rows => ("statistics",toJson rows)) ++
    l.settings.toList.map (fun heaps => ("settings",toJson heaps))

deriving instance Lean.FromJson, Lean.ToJson for State

def decode (source : String) : Except String (Option State) := do
  let raw ← Json.parse source
  let .ok fields := raw.getObjVal? "relationAlterState" | return none
  let s : State ← Lean.fromJson? fields
  let normalized := if fields.getObjVal? "relationships" |>.isOk then fields else fields.setObjVal! "relationships" .null
  unless toJson s == normalized do throw "Missing or unmodeled relation alteration catalog fields"
  return some s
end SQLean.RelationAlterContract
