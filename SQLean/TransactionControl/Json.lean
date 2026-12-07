import SQLean.TransactionControl.Checker
import Lean.Data.Json

namespace SQLean.TransactionControlContract
open Lean Advanced

deriving instance FromJson, ToJson for TableLockMode
deriving instance FromJson, ToJson for Phase
deriving instance FromJson, ToJson for Privilege
deriving instance FromJson, ToJson for ConstraintKind
deriving instance FromJson, ToJson for TableId
deriving instance FromJson, ToJson for OtherKind
deriving instance FromJson, ToJson for OtherRelation
deriving instance FromJson, ToJson for TableAccess
deriving instance FromJson, ToJson for Timing
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let obj ← (← Json.parse source).getObj?
  let some doc := obj.get? "transactionControl" | return none
  for table in ← (← ((Json.obj obj).getObjVal? "tables")).getArr? do
    for (k,_) in (← table.getObj?).toList do
      unless ["name","schema","columns","uniqueKeys","primaryKey","namedKeys","exposeUnqualified","columnCollations"].contains k do
        throw s!"Unknown transactionControl table metadata '{k}'"
  let mut normalized := doc
  for field in ["otherRelations","unusableSchemas"] do
    unless (← normalized.getObj?).contains field do normalized := normalized.setObjVal! field (.arr #[])
  let state : State ← fromJson? normalized
  unless normalized == toJson state do throw "Unknown or inconsistent transactionControl metadata"
  return some state

end SQLean.TransactionControlContract
