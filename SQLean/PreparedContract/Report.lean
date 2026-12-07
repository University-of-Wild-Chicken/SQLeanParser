import SQLean.PreparedContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Lean.Data.Json

namespace SQLean.PreparedContract
open Advanced SelectContract
open Lean (Json toJson)

private def entryJson (column : OutputColumn → Json) (source : String) (entry : Entry) : Json :=
  Json.mkObj [("sql", toJson source), ("parameterTypes", toJson (entry.definition.types.map DataType.toSql)),
    ("outputColumns", toJson (entry.output.map column)),
    ("outputCollations", toJson (entry.output.map (fun c => c.collation.map CollationId.label)))]

structure Snapshot where
  registry : Registry := []
  sources : List (Name × String) := []
  deriving Inhabited

private def badSnapshot (msg : String) := invalid "prepared_registry" msg

/-- Keep the exact SQL that created each entry. Re-parse it and verify its
parameter types and result descriptor before trusting any serialized metadata. -/
def decode (profile : Profile) (catalog : Catalog) (source : String) (fuel : Nat)
    (column : OutputColumn → Json) : Except Failure Snapshot := do
  let doc ← (Json.parse source).mapError badSnapshot
  let obj ← doc.getObj?.mapError badSnapshot
  unless obj.size == 1 do throw (badSnapshot "Expected an object with a statements array")
  let entries ← ((doc.getObjVal? "statements").bind Json.getArr?).mapError badSnapshot
  if entries.size > fuel then throw exhausted
  let mut reg := #[]
  let mut sources := #[]
  for item in entries do
    let sql ← ((item.getObjVal? "sql").bind Json.getStr?).mapError badSnapshot
    let .prepared (.prepare d) ← (Advanced.parse sql).mapError (badSnapshot ∘ toString)
      | throw (badSnapshot "Registry SQL must be a PREPARE definition")
    let out ← checkDefinition profile catalog d fuel
    let entry : Entry := ⟨d, out.val⟩
    unless item == entryJson column sql entry do
      throw (badSnapshot s!"Saved parameter signature or result descriptor differs for '{d.name}'")
    reg := reg.push entry
    sources := sources.push (d.name, sql)
  return ⟨reg.toList, sources.toList⟩

def encode (reg : Registry) (sources : List (Name × String)) (column : OutputColumn → Json) :
    Except Failure Json := do
  let entries ← reg.mapM fun e => do
    let some (_, sql) := sources.find? (fun p => p.1 == e.definition.name)
      | throw (badSnapshot s!"Missing source for '{e.definition.name}'")
    pure (entryJson column sql e)
  return Json.mkObj [("statements", toJson entries)]

end SQLean.PreparedContract
