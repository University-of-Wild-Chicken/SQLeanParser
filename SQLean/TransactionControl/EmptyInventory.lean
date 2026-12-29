import SQLean.TransactionPrerequisites
import SQLean.TransactionControl.Json
import SQLean.IndexContract.Lookup

/-! Conditional transaction judgments for an empty set of constraint
events or a primary configured with no prepared transaction slots. -/
namespace SQLean.TransactionControlContract.EmptyInventory
open Advanced
open Lean (Json toJson)

def disabled : TwoPhaseContract.Site :=
  ⟨"postgres","sqlean_test",true,0,[],false,false,false⟩

/-- An inventory with no slots cannot have a prepared transaction, even
if the backend is a superuser and the GID is otherwise legal. -/
theorem no_prepared {s : TwoPhaseContract.Site} (h : s.wellFormed = true)
    (zero : s.maxPrepared = 0) (gid : String) :
    TwoPhaseContract.finishIssue s gid = some "42704" := by
  have len : s.entries.length ≤ s.maxPrepared := by
    simp only [TwoPhaseContract.Site.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  rw [zero] at len
  have empty : s.entries = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
  simp [TwoPhaseContract.finishIssue, TwoPhaseContract.Site.find, empty]

def session : State := {
  transaction := .active, database := "postgres",
  schemas := ["pg_catalog","public","information_schema","pg_toast"],
  searchPath := ["pg_catalog","public"], relations := [], constraints := [] }

theorem empty_events (defer : Bool) :
    changed session [] defer = session := by
  cases defer <;> rfl

structure Report where
  issue : Option SelectContract.Diagnostic
  conditions : List String
  json : Json

def constraintConditions := [
  "Active transaction on PostgreSQL 16.15 as sqlean_test in postgres, with the displayed schemas and path, no inaccessible or temporary schemas, no user tables, deferrable constraints or pending events. No stock constraint matches the named target. The state projects only relevant constraints and relations."]

def clusterConditions := [
  "PostgreSQL 16.15 primary, idle session and max_prepared_transactions = 0. The stable cluster inventory has no prepared transactions."]

private def control (cmd : TransactionControl) : Option Report := do
  let .setConstraints names _ := cmd | none
  if let some (r,_) := names then
    guard (!r.name.startsWith "pg_" && r.schema.all (fun n => !n.startsWith "pg_"))
  let before := toJson session
  match check [] (some session) cmd with
  | .ok c =>
    return ⟨none,constraintConditions,Json.mkObj [("before",before),("after",toJson c.after),
      ("commandTag","SET CONSTRAINTS")]⟩
  | .error (.invalid d) =>
    return ⟨some d,constraintConditions,Json.mkObj [("before",before),("sqlstate",toJson
      (d.code.dropPrefix "postgresql.").toString)]⟩
  | _ => none

def inspect? (schema : String) (statement : Advanced.Statement) : Option Report := do
  guard (IndexContract.Lookup.compact schema)
  let .ok fields := Json.parse schema >>= Json.getObj? | none
  guard (fields.get? "tables" == some (.arr #[]))
  match statement with
  | .transactionControl cmd => control cmd
  | .twoPhase (.finish commit gid) =>
    guard (TwoPhaseContract.gidValid gid)
    let .error (.invalid d) := TwoPhaseContract.check .idle (some disabled) (.finish commit gid)
      | none
    guard (d.code == "postgresql.42704")
    return ⟨some d,clusterConditions,Json.mkObj [("sqlstate","42704"),("gid",toJson gid),
      ("maxPrepared",toJson disabled.maxPrepared),("preparedTransactions",.arr #[])]⟩
  | _ => none

end SQLean.TransactionControlContract.EmptyInventory
