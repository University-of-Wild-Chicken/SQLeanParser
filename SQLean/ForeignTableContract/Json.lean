import SQLean.ForeignTableContract.Spec
import SQLean.TypeDefinitionContract.Json
import SQLean.DDLContract.SchemaCreate

namespace SQLean.ForeignTableContract
open Lean (Json toJson)
deriving instance Lean.FromJson, Lean.ToJson for Column
deriving instance Lean.FromJson, Lean.ToJson for Table
deriving instance Lean.FromJson, Lean.ToJson for RemoteColumn
deriving instance Lean.FromJson, Lean.ToJson for RemoteTable
deriving instance Lean.FromJson, Lean.ToJson for RemoteSchema
deriving instance Lean.FromJson, Lean.ToJson for Parent
deriving instance Lean.FromJson, Lean.ToJson for Inheritance
deriving instance Lean.FromJson, Lean.ToJson for Hierarchy
deriving instance Lean.FromJson, Lean.ToJson for State

def decode (source : String) : Except String (Option State) := do
  let raw ← Json.parse source
  let .ok fields := raw.getObjVal? "foreignTableState" | return none
  let s : State ← Lean.fromJson? fields
  unless toJson s == fields do throw "Missing or unmodeled foreign table inventory fields"
  return some s
end SQLean.ForeignTableContract
