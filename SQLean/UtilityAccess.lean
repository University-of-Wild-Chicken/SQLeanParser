import SQLean.RoleContract.Session
import SQLean.SessionGucContract.Checker

/-! PostgreSQL 16.15, tcop/utility.c, ClassifyUtilityCommandAsReadOnly.
These typed DDL forms enter ProcessUtility without first analyzing a
relational child. A failure of an earlier grammar action has priority. -/
namespace SQLean.UtilityAccess
open Advanced SelectContract

def requiresWrite : Advanced.Statement → Bool
  | .schemaMove _ | .catalogObject _ | .createIndex _ | .indexDefinition _
  | .dropRoutine _ | .objectRemoval _ | .routineRemoval _ | .createSchema _
  | .schemaElements .. | .routineDeclaration _ | .quotedRoutine .. | .atomicRoutine ..
  | .view _ | .truncate _ | .textSearch _ | .securityLabel _ | .rule _
  | .relationSettings _ | .objectRename _ | .objectOwner _ | .createTrigger _
  | .handlerDDL _ | .callableDefinition _ | .createCollation _ | .searchDefinition _
  | .structuredType _ | .baseType _ | .relationAlteration _ | .writtenDomain _
  | .typeDefinition _ | .materialization (.refresh ..) | .conversionDDL _ | .extensionDDL _
  | .tablespaceDDL _ | .commentOn _ | .defaultPrivileges _ | .statistics _ | .rowPolicy _
  | .eventTrigger _ | .replicationDDL _ | .operatorObject _ | .writtenOpFamily _ | .opFamily _
  | .foreignTable _ | .foreignDDL _ | .objectPrivileges _ | .extendedPrivileges _
  | .sequenceDDL _ | .databaseDDL _ | .refreshCollation _ | .routineProperties _
  | .alterObject _ | .ownedCommand _ | .roleDDL _ | .enumDDL _ | .routine _
  | .createTable _ | .alterTable .. | .dropTable .. => true
  | _ => false

/-- This is an observation of the current transaction. The next transaction's
default and a previous transaction's rollback image give no such evidence. -/
def observed (s : SessionGucContract.State) : Bool :=
  s.phase == "active" && (RoleContract.Session.project? s none).any (·.readOnly)

structure Refusal (s : SessionGucContract.State) (cmd : Advanced.Statement) : Prop where
  active : observed s = true
  writes : requiresWrite cmd = true

def denied (settings : Option SessionGucContract.State) (cmd : Advanced.Statement) : Bool :=
  settings.any (fun s => requiresWrite cmd && observed s)

theorem denied_iff : denied settings cmd = true ↔ ∃ s, settings = some s ∧ Refusal s cmd := by
  cases settings <;> simp [denied] <;> exact ⟨fun ⟨w,a⟩ => ⟨a,w⟩,fun h => ⟨h.writes,h.active⟩⟩

def failure := invalid "postgresql.25006" "This statement requires a writable transaction"

def fromSource? (src : String) (cmd : Advanced.Statement) : Option (Subtype (fun s => Refusal s cmd)) := do
  if writes : requiresWrite cmd then
    let some s ← (SessionGucContract.decode src).toOption | none
    if active : observed s then return ⟨s,active,writes⟩
  none

end SQLean.UtilityAccess

