import SQLean.PLpgSQL.TriggerCommand
import SQLean.PLpgSQL.CurrentOwner
import SQLean.PLpgSQL.DynamicStatement

/-! A statement trigger projects the backend's visible COPY progress row
into a record. Non-STRICT INTO with no result sets the record's field to
SQL NULL. A visible row yields JSONB with two Boolean size comparisons. -/
namespace SQLean.PLpgSQL.TriggerProgress
open Advanced SelectContract TriggerCommand
open Lean (Json toJson FromJson ToJson)

def projection :=
  "WITH progress_data AS (SELECT relid::regclass::text AS relname, command, type, " ++
  "bytes_processed > 0 AS has_bytes_processed, bytes_total > 0 AS has_bytes_total, " ++
  "tuples_processed, tuples_excluded FROM pg_stat_progress_copy WHERE pid=pg_backend_pid()) " ++
  "SELECT to_jsonb(r) AS value FROM progress_data r"

def body (target : Name) (q : Advanced.Query) : PLProgram :=
  let value := Advanced.Expr.cast (.column (some target) "value" none) ⟨.text,[]⟩
  .declared [.recordVar target] (.intoRows q false [target]
    (.raiseMessage .info "progress: %" [value] (.returnValue (.column none "new" none) .done))) .done

def project? (r : Routine) : Option (Name × Advanced.Query) := do
  guard (header r)
  let .plpgsql (.declared [.recordVar target] (.intoRows ..) .done) := r.body | none
  guard (TemporaryPlan.nameOK target && !target.startsWith "tg_" &&
    !["new","old","r","pid","relid","command","type","bytes_processed",
      "bytes_total","tuples_processed","tuples_excluded"].contains target)
  let .query q ← DynamicStatement.parse? projection | none
  return (target,q)

structure Open (r : Routine) where
  target : Name
  query : Advanced.Query
  checked : project? r = some (target,query)
  exactBody : (r.body == .plpgsql (body target query)) = true

def certify (r : Routine) : Option (Open r) := do
  match h : project? r with
  | none => none
  | some (x,q) =>
    if exact : (r.body == .plpgsql (body x q)) = true then return ⟨x,q,h,exact⟩
    none

structure Observation where
  pid : Nat
  relid : Nat
  command : String
  type : String
  bytesProcessed : Nat
  bytesTotal : Nat
  tuplesProcessed : Nat
  tuplesExcluded : Nat
  deriving FromJson, ToJson

structure Progress where
  complete : Bool
  backendPid : Nat
  row : Option Observation
  deriving FromJson, ToJson

def visible (p : Progress) (relid : Nat) : Bool :=
  p.complete && 0 < p.backendPid && p.backendPid ≤ 2147483647 && p.row.all fun row =>
    row.pid == p.backendPid && row.relid == relid && row.command == "COPY FROM" &&
    ["PIPE","FILE"].contains row.type && (row.type != "PIPE" || row.bytesTotal == 0) &&
    [row.bytesProcessed,row.bytesTotal,row.tuplesProcessed,row.tuplesExcluded].all (· ≤ 9223372036854775807)

def snapshot? (s : Site) (cat : Catalog) (snap : Snapshot) : Option Progress := do
  let [t] := cat | none
  guard (!s.rowLevel && s.timing == "after" && s.operation == "insert" && integers t)
  let p : Progress ← (Lean.fromJson? snap.data).toOption
  guard (snap.data == toJson p && visible p snap.binding.relationOid)
  return p

def value (table : Name) : Option Observation → Json
  | none => .null
  | some row => Json.mkObj [("relname",toJson (CurrentOwner.quote table)),
    ("command",toJson row.command),("type",toJson row.type),
    ("has_bytes_processed",toJson (decide (row.bytesProcessed > 0))),("has_bytes_total",toJson (decide (row.bytesTotal > 0))),
    ("tuples_processed",toJson row.tuplesProcessed),("tuples_excluded",toJson row.tuplesExcluded)]

theorem null_iff (table : Name) (row : Option Observation) :
    value table row = .null ↔ row = none := by
  cases row <;> simp [value,Json.mkObj]

structure Entry (r : Routine) (cat : Catalog) (site : Site) (doc : Json) where
  program : Open r
  firing : Firing r cat site doc "triggerCopyProgress"
  progress : Progress
  observation : snapshot? site cat firing.snapshot = some progress

def check? (w : Open r) (cat : Catalog) (s : Site) (doc : Json) :
    Option (Entry r cat s doc) := do
  let f ← bind? r cat s doc "triggerCopyProgress"
  match h : snapshot? s cat f.snapshot with
  | none => none
  | some progress => return ⟨w,f,progress,h⟩

def conditions := TriggerCommand.conditions ++ [
  "The observation is the complete pg_stat_progress_copy projection visible for this backend at the query, possibly from an earlier statistics snapshot. An active COPY alone does not determine visibility.",
  "The table name is visible unqualified with quote_all_identifiers off. The result gives the INFO argument as JSONB or SQL NULL. Delivery and whitespace are external. An AFTER statement trigger ignores the returned NEW."]

def Open.report (_ : Open r) := pending "copy-progress" conditions
  ["Supply an AFTER INSERT statement firing and triggerCopyProgress with the backend pid and its visible row or null."] []

def Entry.report (e : Entry r cat site doc) := Json.mkObj [
  ("triggerOid",toJson e.firing.snapshot.binding.triggerOid),
  ("found",toJson e.progress.row.isSome),("value",value site.table e.progress.row),("returnIgnored",toJson true)]

end SQLean.PLpgSQL.TriggerProgress
