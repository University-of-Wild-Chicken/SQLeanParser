import SQLean.CursorContract.Checker
import SQLean.Assurance
import SQLean.AdvancedParser
import Lean.Data.Json

namespace SQLean.CursorContract
open Advanced SelectContract Lean

def Phase.label : Phase → String | .idle => "idle" | .active => "active" | .failed => "failed"
def Position.label : Position → String | .before => "before" | .after => "after" | .onRow => "onRow" | .unknown => "unknown"

structure Snapshot where
  state : State
  sources : List (String × String × String)

private def bad := invalid "environment.cursorState"

private def readPhase (s : String) : Except Failure Phase := match s with
  | "idle" => pure .idle | "active" => pure .active | "failed" => pure .failed
  | _ => throw (bad "Unknown transaction phase")

private def readPosition (s : String) : Except Failure Position := match s with
  | "before" => pure .before | "after" => pure .after | "onRow" => pure .onRow | "unknown" => pure .unknown
  | _ => throw (bad "Unknown cursor position")

private def entryJson (e : Entry) (source params : String) (column : OutputColumn → Json) : Json :=
  Json.mkObj ([("sql", toJson source), ("parameterTypes", toJson params), ("position", toJson e.position.label),
    ("scrollable", toJson e.scrollable), ("committed", toJson e.committed), ("outputColumns", toJson (e.output.map column)),
    ("outputCollations", toJson (e.output.map fun c => c.collation.map CollationId.label))] ++
    e.rowCount.toList.map (fun n => ("rowCount",toJson n)) ++
    e.positionLimit.toList.map (fun n => ("positionLimit",toJson n)) ++
    e.rowNumber.toList.map (fun n => ("rowNumber",toJson n)))

def decode (profile : Profile) (catalog : Catalog) (source : String) (fuel : Nat) (column : OutputColumn → Json) :
    Except Failure (Option Snapshot) := do
  let obj ← ((Json.parse source).bind Json.getObj?).mapError bad
  let some doc := obj.get? "cursorState" | return none
  let phase ← readPhase (← (doc.getObjValAs? String "transaction").mapError bad)
  let readOnly ← (doc.getObjValAs? Bool "readOnly").mapError bad
  let entries ← (doc.getObjValAs? (List Json) "cursors").mapError bad
  let mut portals := #[]
  let mut sources := #[]
  for item in entries do
    let sql ← (item.getObjValAs? String "sql").mapError bad
    let parameters ← (item.getObjValAs? String "parameterTypes").mapError bad
    let params ← (Assurance.parseContractParameterTypes parameters).mapError bad
    let .cursor (.declare d) ← (Advanced.parse sql).mapError (bad ∘ toString) | throw (bad "Saved cursor requires DECLARE SELECT SQL")
    let position ← readPosition (← (item.getObjValAs? String "position").mapError bad)
    let scroll ← (item.getObjValAs? (Option Bool) "scrollable").mapError bad
    let committed ← (item.getObjValAs? Bool "committed").mapError bad
    let q ← checkDefinition profile catalog params d fuel
    let obj ← item.getObj? |>.mapError bad
    let count ← (obj.get? "rowCount").mapM fun v => v.getNat?.mapError bad
    let number ← (obj.get? "rowNumber").mapM fun v => v.getNat?.mapError bad
    let cap ← (obj.get? "positionLimit").mapM fun v => v.getNat?.mapError bad
    let e : Entry := ⟨d, params, q.val, position, scroll, committed, count, number, cap⟩
    unless e.consistent do throw (bad "Cursor count or row number conflicts with its position or query")
    unless item == entryJson e sql parameters column do throw (bad "Saved cursor result descriptor or metadata differs from the declaration")
    portals := portals.push e
    sources := sources.push (d.name, sql, parameters)
  return some ⟨⟨phase, readOnly, portals.toList⟩, sources.toList⟩

def encode (s : State) (sources : List (String × String × String)) (column : OutputColumn → Json) : Except Failure Json := do
  let entries ← s.cursors.mapM fun e => do
    let some (_, sql, parameters) := sources.find? (fun (n, _) => n == e.declaration.name)
      | throw (bad "Missing cursor declaration source")
    return entryJson e sql parameters column
  return Json.mkObj [("transaction", toJson s.transaction.label), ("readOnly", toJson s.readOnly), ("cursors", toJson entries)]

end SQLean.CursorContract
