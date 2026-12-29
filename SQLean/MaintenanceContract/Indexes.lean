import SQLean.MaintenanceContract.IndexSpec
import SQLean.MaintenanceContract.Checker
import Lean.Data.Json

namespace SQLean.MaintenanceContract.Indexes
open Advanced SelectContract
open Lean (FromJson ToJson fromJson? toJson Json)

deriving instance FromJson, ToJson for Entry
deriving instance FromJson, ToJson for Registry

def decode (source : String) : Except String (Option Registry) := do
  let some doc := (← (← Json.parse source).getObj?).get? "indexMaintenance" | return none
  let state : Registry ← fromJson? doc
  unless toJson state == doc do throw "Unexpected indexMaintenance fields"
  return some state

private def failure : Error → Failure
  | .option .unregistered | .gap => unsupported "index_maintenance.scope" "The target, grant, tablespace or option requires additional catalog rules"
  | .option _ => invalid "postgresql.42601" "Invalid index maintenance option"
  | .absentRelation => invalid "postgresql.42P01" "The selected relation or index is absent"
  | .absentSchema => invalid "postgresql.3F000" "The selected schema is absent"
  | .absentClusterIndex => invalid "postgresql.42704" "Table has no previously clustered index"
  | .wrongIndex => invalid "postgresql.42809" "The resolved relation is not the required table or an index of that table"
  | .unsuitable => invalid "postgresql.0A000" "The requested index operation is unavailable for this target"
  | .transaction => invalid "postgresql.25001" "This maintenance operation requires top-level autocommit"
  | .aborted => invalid "postgresql.25P02" "The transaction is aborted"
  | .otherDatabase => invalid "postgresql.0A000" "Only the currently open database may be reindexed"

def check (catalog : Option PrivilegeContract.State) (registry : Option Registry) (session : Phase) (cmd : IndexMaintenance)
    (fuel : Nat) : Except Failure (Certificate catalog registry session cmd) := do
  if fuel == 0 then throw exhausted
  match hc : catalog, hr : registry with
  | some c, some r =>
    if wf : layout c r then
      if phaseOk : session ≠ .failed then
        match transition : setting c r session cmd with
        | .error e => throw (failure e)
        | .ok result =>
          if after : layout c result.after then
            return ⟨c,r,result,⟨hc,hr⟩,phaseOk,wf,transition,after⟩
          else throw (invalid "index_maintenance.successor" "Inconsistent resulting index inventory")
      else throw (failure .aborted)
    else throw (invalid "index_maintenance.layout" "Inconsistent table and index visibility, identity or clustering metadata")
  | _, _ => throw (unsupported "index_maintenance.state" "Both object ownership and index metadata are required")

end SQLean.MaintenanceContract.Indexes
