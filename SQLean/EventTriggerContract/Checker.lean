import SQLean.EventTriggerContract.Spec
import SQLean.SelectContract.Checker
import Lean.Data.Json

namespace SQLean.EventTriggerContract
open Advanced SelectContract
open Lean (Json FromJson ToJson fromJson? toJson)

deriving instance FromJson, ToJson for EventEnable
deriving instance FromJson, ToJson for Function
deriving instance FromJson, ToJson for Trigger
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some j := (← (← Json.parse source).getObj?).get? "eventTriggerState" | return none
  let s : State ← fromJson? j
  unless toJson s == j do throw "Unexpected eventTriggerState fields"
  return some s

private def error : Error → Failure
  | .lookup => unsupported "event_trigger.lookup" "Unregistered database qualification or namespace visibility"
  | .permission => invalid "postgresql.42501" "Insufficient privilege to create or alter an event trigger"
  | .syntax => invalid "postgresql.42601" "Invalid event name, filter variable or DDL command tag"
  | .tag => invalid "postgresql.0A000" "PostgreSQL does not fire this event for the specified command tag"
  | .duplicate => invalid "postgresql.42710" "An event trigger with this name already exists"
  | .missing => invalid "postgresql.42704" "Event trigger does not exist"
  | .absentFunction => invalid "postgresql.42883" "Event trigger function with zero arguments does not exist"
  | .resultType => invalid "postgresql.42P17" "Function must return event_trigger"

def check (state : Option State) (cmd : EventTriggerDDL) (fuel : Nat) : Except Failure (Certificate state cmd) := do
  if fuel == 0 then throw exhausted
  match hs : state with
  | none => throw (unsupported "event_trigger.catalog" "Event trigger and zero-argument routine metadata are required")
  | some s =>
    if wf : wellFormed s then
      match ht : transition s cmd with
      | .error e => throw (error e)
      | .ok next =>
        if out : wellFormed next then return ⟨s,next,hs,wf,ht,out⟩
        else throw (invalid "event_trigger.output" "Inconsistent resulting event trigger catalog")
    else throw (invalid "event_trigger.catalog" "Inconsistent event trigger or routine identity")

end SQLean.EventTriggerContract
