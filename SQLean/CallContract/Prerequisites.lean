import SQLean.CallContract.Checker
import SQLean.PostgresScript.AstJson

namespace SQLean.CallContract.Prerequisites
open Advanced
open Lean (Json toJson)

def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return (obj.get? "tables").any (·.getArr?.isOk) &&
    obj.toList.all (fun (k,v) => k == "tables" || (k == "rawModeVariables" && v == Json.arr #[]))

theorem noCall {cmd} (blocked : ordinaryCall cmd = false) (p tabs params env) :
    ¬ Nonempty (Certificate p tabs params env cmd) := by
  rintro ⟨cert⟩
  cases cert.valid with
  | invoke _ _ _ _ _ _ _ _ resolved _ _ =>
    have allowed := resolved.ordinary
    rw [blocked] at allowed
    contradiction

theorem deletionConditions {p tabs env cmd} (cert : DropCertificate p tabs env cmd)
    (removed : cert.removed.isSome = true) :
    cert.before.dropConditions = some ⟨true,true⟩ := by
  obtain ⟨before,_,target,after,_,step,_⟩ := cert
  cases step with
  | skip => contradiction
  | drop _ _ _ h => exact h

def conditions := [
  "The registry contains the visible ordinary routines and effective search path. Every candidate has a checked definition.",
  "Argument analysis and overload resolution precede rejection of aggregate syntax. The first SQLSTATE therefore depends on the available routines.",
  "CALL assumes USAGE and EXECUTE privileges. Removal requires authority and no dependents. Execution and concurrent changes are external."]

def callRequest (cmd : ProcedureCall) : Json :=
  Json.mkObj [("kind","procedure-call-prerequisites"),("command",toJson cmd),
    ("conditions",toJson conditions),("obligations",toJson (["routineRegistry","argument-types","visible-overloads",
      "procedure-kind","output-descriptor"] ++ (if cmd.namedArguments.isEmpty then [] else ["named-argument-positions"]) ++
      (if cmd.variadic then ["variadic-binding"] else []))),
    ("obstruction",toJson (if ordinaryCall cmd then none else some "call.aggregate_form"))]

def dropRequest (cmd : DropRoutine) : Json :=
  Json.mkObj [("kind","registry-drop-prerequisites"),("command",toJson cmd),
    ("conditions",toJson conditions),("obligations",toJson ["routineRegistry","exact-input-identity","routine-kind",
      "dropConditions.mayDropAll","dropConditions.noDependents"])]

end SQLean.CallContract.Prerequisites
