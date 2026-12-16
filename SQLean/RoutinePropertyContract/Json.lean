import SQLean.RoutinePropertyContract.Checker
import Lean.Data.Json

namespace SQLean.RoutinePropertyContract
open Lean
instance : ToJson Estimate where
  toJson
    | .infinity => .str "Infinity"
    | .finite u =>
      let denominator := 2^149
      let common := Nat.gcd u denominator
      let scale := 149 - common.log2
      .num ⟨Int.ofNat ((u / common) * 5^scale),scale⟩

instance : FromJson Estimate where
  fromJson? j := do
    if j == .str "Infinity" then return .infinity
    let .num ⟨m,e⟩ := j | throw "Expected a numeric planner estimate"
    unless m ≥ 0 && e ≤ 320 && m.natAbs ≤ 10^320 do throw "Unsupported planner estimate"
    let n := m.natAbs
    let d := 10^e
    let .finite u := Estimate.ofRatio n d | throw "Use Infinity for positive overflow"
    -- Accept exact decimal values and float8 output of a promoted real.
    let (a,b) := Estimate.binary64 n d
    unless a * 2^149 == b * u do throw "Planner estimate is not a stored float4 value"
    return .finite u

instance : ToJson Current where
  toJson
    | .flag b => toJson b
    | .display v => toJson v

instance : FromJson Current where
  fromJson?
    | .bool b => pure (.flag b)
    | .str v => pure (.display v)
    | _ => throw "Expected a Boolean or a displayed user setting"

deriving instance FromJson, ToJson for SupportFunction
deriving instance FromJson, ToJson for Attributes
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some doc := (← (← Json.parse source).getObj?).get? "routinePropertyState" | return none
  let s : State ← fromJson? doc
  let input ← (← doc.getObjVal? "attributes").getArr?
  let normalized ← input.toList.zip s.attributes |>.mapM fun (row,r) => do
    return (row.setObjVal! "cost" (toJson r.cost)).setObjVal! "rows" (toJson r.rows)
  unless toJson s == (doc.setObjVal! "attributes" (toJson normalized)) do
    throw "Unexpected or missing fields in routinePropertyState"
  return some s

end SQLean.RoutinePropertyContract
