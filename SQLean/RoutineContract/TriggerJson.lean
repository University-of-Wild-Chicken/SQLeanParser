import SQLean.RoutineContract.Spec
import Lean.Data.Json

namespace SQLean.RoutineContract
open Lean

def decodeTriggerSite (source : String) : Except String (Option TriggerSite) := do
  let fields ← (← Json.parse source).getObj?
  let some j := fields.get? "triggerInvocation" | return none
  let obj ← j.getObj?
  for (key, _) in obj.toList do
    unless ["schema","table","timing","operation","rowLevel","oldTable","newTable"].contains key do
      throw ("Unexpected triggerInvocation field " ++ key)
  let optional := fun (k : String) => (obj.get? k).mapM Json.getStr?
  return some ⟨← j.getObjValAs? String "schema", ← j.getObjValAs? String "table",
    ← j.getObjValAs? String "operation", ← j.getObjValAs? String "timing",
    ← j.getObjValAs? Bool "rowLevel", ← optional "oldTable", ← optional "newTable"⟩

end SQLean.RoutineContract
