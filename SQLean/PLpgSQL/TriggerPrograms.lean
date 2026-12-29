import SQLean.PLpgSQL.TriggerDDL
import SQLean.PLpgSQL.TriggerProgress
import SQLean.PLpgSQL.TriggerRecord
import SQLean.PLpgSQL.TriggerSlot

/-! Bridge from installation-independent program evidence to an opt-in
trigger firing. In particular, a valid descriptor for a trigger with a
%TYPE local says nothing about whether a reached RAISE will fire. -/
namespace SQLean.PLpgSQL.TriggerPrograms
open Advanced SelectContract
open Lean (Json)

def pending? (r : Routine) : String → Option Json
  | "plpgsql_trigger_site" => (TriggerDDL.certify r).map (·.report)
  | "cte_row_sources" => (TriggerProgress.certify r).map (·.report)
  | "plpgsql_cursor_value" => (TriggerRecord.certify r).map (·.report)
  | "plpgsql_type_reference" => (TriggerSlot.certify r).map (·.report)
  | _ => none

structure Outcome where
  field : String
  report : Json
  conditions : List String
  issue : Option Diagnostic

inductive Decision where
  | incomplete
  | checked (result : Outcome)

def check? (r : Routine) (cat : Catalog) (site : TriggerCommand.Site) (doc : Json)
    (descriptor : Except Failure Unit) : Option Decision := do
  let present (key : String) := (doc.getObjVal? key).isOk
  if present "triggerDDL" then
    let w ← TriggerDDL.certify r
    let active := w.plan.table == site.table
    match descriptor with
    | .error (.invalid d) => guard (active && d.code == "postgresql.55006")
    | .error (.unsupported d) => guard (["plpgsql_constraint","index_environment"].contains d.code)
    | _ => none
    let some e := TriggerDDL.check? w cat site doc | return .incomplete
    return .checked ⟨"triggerDDL",e.report,TriggerDDL.conditions,e.issue⟩
  if present "triggerCopyProgress" then
    let w ← TriggerProgress.certify r
    let .error (.unsupported d) := descriptor | none
    guard (d.code == "cte_row_sources")
    let some e := TriggerProgress.check? w cat site doc | return .incomplete
    return .checked ⟨"triggerCopyProgress",e.report,TriggerProgress.conditions,none⟩
  if present "triggerRecordCall" then
    let w ← TriggerRecord.certify r
    let .error (.unsupported d) := descriptor | none
    guard (d.code == "plpgsql_cursor_value")
    let some e := TriggerRecord.check? w cat site doc | return .incomplete
    return .checked ⟨"triggerRecordCall",e.report,TriggerRecord.conditions,e.issue⟩
  if present "triggerSlot" then
    let w ← TriggerSlot.certify r
    guard descriptor.isOk
    let some e := TriggerSlot.check? w cat site doc | return .incomplete
    return .checked ⟨"triggerSlot",e.report,TriggerSlot.conditions,e.issue⟩
  none

end SQLean.PLpgSQL.TriggerPrograms
