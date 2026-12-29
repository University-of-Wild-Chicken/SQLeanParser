import SQLean.ObjectPrerequisites
import SQLean.TransactionControl.Spec
import SQLean.TwoPhaseContract

/-! A table name in a compact input does not close the lock graph or
register constraints. A prepared transaction cannot be inferred from
the spelling of a GID. Preserve the user's ordered references, even
when one relation or constraint appears more than once. -/
namespace SQLean.TransactionPrerequisites
open Advanced
open Lean (Json toJson)

def sessionConditions := [
  "A single primary backend with its transaction phase, effective search path, ordinary relations, privileges and constraints.",
  "All conflicting locks and pending constraint events are registered. A blocked request without NOWAIT needs scheduling evidence."]

def clusterConditions := [
  "The role, database and prepared transaction inventory on the primary describe the same instant.",
  "Finishing a prepared transaction requires an idle backend. Locks, completion callbacks and concurrent changes are external."]

private def inheritanceName : TruncateInheritance → String
  | .only => "only" | .descendants => "descendants" | .explicitDescendants => "explicitDescendants"

private def lockRef (t : TruncateTarget) : Json :=
  Json.mkObj [("path",toJson (t.database.toList ++ t.schema.toList ++ [t.name])),
    ("inheritance",toJson (inheritanceName t.inheritance))]

private def constraintRef (t : ConstraintRef) : Json :=
  Json.mkObj [("path",toJson (t.database.toList ++ t.schema.toList ++ [t.name]))]

private def report (field ty : String) (conditions : List String) (data : List (String × Json)) :=
  Json.mkObj ([("kind",toJson "transaction-prerequisites"),("stage",toJson "catalog-check"),
    ("resolution",toJson "registration"),("status",toJson "unsupported"),
    ("obligations",toJson [Json.mkObj [("field",toJson field),("type",toJson ty)]]),
    ("conditions",toJson conditions)] ++ data)

inductive Report (source : String) : Advanced.Statement → Type where
  | control (context : ObjectPrerequisites.Compact source) (cmd : TransactionControl) :
      Report source (.transactionControl cmd)
  | finish (context : ObjectPrerequisites.Compact source) (commit : Bool) (gid : String) :
      Report source (.twoPhase (.finish commit gid))

def inspect? (source : String) : (stmt : Advanced.Statement) → Option (Report source stmt)
  | .transactionControl cmd => do return .control (← ObjectPrerequisites.compact? source) cmd
  | .twoPhase (.finish commit gid) => do return .finish (← ObjectPrerequisites.compact? source) commit gid
  | _ => none

def controlJson : TransactionControl → Json
  | .lockTable first rest mode nowait =>
    report "transactionControl" "TransactionControlContract.State" sessionConditions [
      ("operation",toJson "lock"),("mode",toJson mode.sql),("nowait",toJson nowait),
      ("targets",toJson ((first :: rest).map lockRef))]
  | .setConstraints names deferred =>
    let refs := names.toList.flatMap (fun (h,t) => h :: t)
    report "transactionControl" "TransactionControlContract.State" sessionConditions [
      ("operation",toJson "constraints"),("deferred",toJson deferred),("all",toJson names.isNone),
      ("targets",toJson (refs.map constraintRef))]

def Report.json : Report source stmt → Json
  | .control _ cmd => controlJson cmd
  | .finish _ commit gid =>
    report "twoPhaseTransactions" "TwoPhaseContract.Site" clusterConditions [
      ("operation",toJson (if commit then "commit-prepared" else "rollback-prepared")),("gid",toJson gid)]

theorem lock_requires_active
    (cert : TransactionControlContract.Certificate tables ctx (.lockTable first rest mode nowait)) :
    ∃ state, ctx = some state ∧ state.transaction = .active := by
  rcases cert with ⟨before,given,_,after,step,_⟩
  refine ⟨before,given,?_⟩
  cases step with
  | lock live _ => exact live

theorem constraints_require_live
    (cert : TransactionControlContract.Certificate tables ctx (.setConstraints targets deferred)) :
    ∃ state, ctx = some state ∧ state.transaction ≠ .failed := by
  rcases cert with ⟨before,given,_,after,step,_⟩
  refine ⟨before,given,?_⟩
  cases step with
  | set live _ _ _ => exact live

theorem finish_requires_inventory (cert : TwoPhaseContract.Certificate tx site (.finish commit gid)) :
    tx = .idle ∧ ∃ s, site = some s ∧ TwoPhaseContract.finishIssue s gid = none ∧
      cert.entries = some (s.remove gid) := by
  rcases cert with ⟨entries,tag,result⟩
  cases result with
  | finish _ admitted => exact ⟨rfl,_,rfl,admitted,rfl⟩

end SQLean.TransactionPrerequisites
