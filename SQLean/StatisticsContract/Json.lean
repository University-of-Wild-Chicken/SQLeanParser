import SQLean.StatisticsContract.Checker
import SQLean.PrivilegeContract.Json
import SQLean.AdvancedPretty

namespace SQLean.StatisticsContract
open Advanced Lean

private structure WireEntry where
  schema : String
  name : String
  owner : String
  table : PrivilegeContract.ObjectId
  keys : List String
  kinds : List String
  expressions : List String
  target : Int
  deriving FromJson, ToJson

private structure WireState where
  creationSchema : String
  createSchemas : List String
  entries : List WireEntry
  deriving FromJson, ToJson

def encode (s : State) : Json :=
  let entries := s.entries.map fun e => WireEntry.mk e.schema e.name e.owner e.table e.keys e.kinds
    (e.expressions.map fun | .stored text => text | .expression expr => expr.toSql true) e.target
  toJson (WireState.mk s.creationSchema s.createSchemas entries)

def decode (source : String) : Except String (Option State) := do
  let some j := (← (← Json.parse source).getObj?).get? "statisticsState" | return none
  let w : WireState ← fromJson? j
  let s := State.mk w.creationSchema w.createSchemas (w.entries.map fun e =>
    ⟨e.schema,e.name,e.owner,e.table,e.keys,e.kinds,e.expressions.map Definition.stored,e.target⟩)
  unless encode s == j do throw "Unexpected statisticsState fields"
  return some s

end SQLean.StatisticsContract
