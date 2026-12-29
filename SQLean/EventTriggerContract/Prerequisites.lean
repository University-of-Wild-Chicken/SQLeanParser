import SQLean.EventTriggerContract.Checker

namespace SQLean.EventTriggerContract.Prerequisites
open Advanced
open Lean (Json toJson)

def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return (obj.get? "tables").any (·.getArr?.isOk) &&
    obj.toList.all (fun (k,v) => k == "tables" || (k == "rawModeVariables" && v == Json.arr #[]))

structure Exclusion (cmd : EventTriggerDDL) where
  code : String
  message : String
  impossible : ∀ state, ¬ Nonempty (Certificate state cmd)

theorem noRegistration {ev fs e} (rejected : validateFilters ev fs = .error e) (name fn state) :
    ¬ Nonempty (Certificate state (.create name ev fs fn)) := by
  rintro ⟨cert⟩
  have step := cert.step
  cases super : cert.before.superuser <;> simp [transition,super,rejected] at step <;> contradiction

def exclude? : (cmd : EventTriggerDDL) → Option (Exclusion cmd)
  | .alter .. => none
  | .create n ev fs fn =>
    match h : validateFilters ev fs with
    | .ok _ => none
    | .error _ =>
      if events.contains ev then
        some ⟨"event_trigger.filter","No registration satisfies the event filter",noRegistration h n fn⟩
      else some ⟨"event_trigger.event","Unknown PostgreSQL 16 event",noRegistration h n fn⟩

def conditions := [
  "PostgreSQL 16 checks superuser status before event names and filters. The first SQLSTATE can depend on the current role.",
  "The event inventory and zero-argument function visibility are complete. This judgment covers registration and enablement. Firing is external."]

def report (cmd : EventTriggerDDL) : Json :=
  let (fields,needs) : List (String × Json) × List String := match cmd with
    | .alter n mode => ([("operation","alter"),("name",toJson n),("mode",toJson mode)],
      ["registered-event-trigger","owner-or-superuser"])
    | .create n ev fs fn =>
      ([("operation","create"),("name",toJson n),("event",toJson ev),("function",toJson fn),
        ("filters",toJson (fs.map fun f => Json.mkObj [("name",toJson f.name),("values",toJson f.values)]))],
       ["superuser","supported-event-and-tags","fresh-trigger-name","visible-event-trigger-function"])
  Json.mkObj ([("kind",toJson "event-trigger-prerequisites"),("conditions",toJson conditions),
    ("obligations",toJson ("eventTriggerState" :: needs)),
    ("obstruction",toJson ((exclude? cmd).map (·.code)))] ++ fields)

end SQLean.EventTriggerContract.Prerequisites
