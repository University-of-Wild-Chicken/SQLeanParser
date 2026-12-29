import SQLean.RoutinePropertyContract.Json
import SQLean.RoutinePropertyContract.Prerequisites

namespace SQLean.RoutinePropertyContract
open Advanced SelectContract
open Lean (Json toJson)

/-- Under a closed identity inventory, only the actual registered target row
has to exist. Its contents need not be known to certify the update. -/
def Projected.complete (p : Projected objects cmd) (s : State) (r : Attributes)
    (legalInput : legal objects s = true)
    (entry : s.attributes.find? (·.oid == p.identity.target.oid) = some r) :
    Certificate (some objects) (some s) cmd := by
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp legalInput).2 r (List.mem_of_find?_eq_some entry)
  have after := (fold_preserves p.plan.safe r good).2
  exact ⟨objects,rfl,s,rfl,legalInput,p.identity.target,p.identity.signature,p.identity.location,
    p.identity.resolved,p.identity.kind,p.identity.owner,r,entry,p.actions.nonempty,p.actions.unique,
    p.actions.applicable,_,p.plan.steps s r,_,rfl,updated_legal legalInput after⟩

theorem Projected.preserves_identity (p : Projected objects cmd) (s : State) (r : Attributes)
    (legalInput : legal objects s = true)
    (entry : s.attributes.find? (·.oid == p.identity.target.oid) = some r) :
    (p.complete s r legalInput entry).updatedRow.oid = r.oid :=
  (fold_preserves p.plan.safe r (List.all_eq_true.mp (Bool.and_eq_true_iff.mp legalInput).2 r
    (List.mem_of_find?_eq_some entry))).1

def compactObjects (source : String) : Bool := Id.run do
  let .ok fields := Json.parse source >>= Json.getObj? | return false
  return fields.get? "tables" == some (.arr #[]) && fields.contains "alterObjectState" &&
    fields.toList.all (fun (k,v) => k == "tables" || k == "alterObjectState" ||
      (k == "rawModeVariables" && v == Json.arr #[]))

private def field (key : String) (value : Json) := Json.mkObj [(key,value)]

def Write.report : Write → Json
  | .volatility v => field "volatility" (toJson v)
  | .strict b => field "strict" (toJson b)
  | .security b => field "securityDefiner" (toJson b)
  | .leakproof b => field "leakproof" (toJson b)
  | .parallelSafety p => field "parallelSafety" (toJson p)
  | .cost n => field "cost" (toJson n)
  | .config .clear => field "resetAll" (toJson true)
  | .config (.put k v) => field "config" (Json.mkObj [("name",k),("value",toJson v)])

def Projected.report (p : Projected objects cmd) :=
  Json.mkObj [("oid",toJson p.identity.target.oid),("writes",toJson (p.plan.writes.map Write.report))]

def projectionConditions := [
  "The PostgreSQL 16.15 identity inventory covers visible functions and procedures with input-only signatures, ownership and namespace visibility. There are no other competing routines.",
  "The target has a legal stored row. Apply the listed writes in order, preserving omitted fields. A null setting value removes that key. No hooks or concurrent changes."]

end SQLean.RoutinePropertyContract
