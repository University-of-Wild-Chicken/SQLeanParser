import SQLean.TriggerContract.Spec
import SQLean.ConversionContract.Json
import SQLean.SelectContract.Checker
namespace SQLean.TriggerContract
open Advanced SelectContract
open Lean (Json FromJson ToJson fromJson? toJson)

deriving instance FromJson, ToJson for Target
deriving instance FromJson, ToJson for Existing
deriving instance FromJson, ToJson for State
deriving instance ToJson for Descriptor

def decode (source : String) : Except String (Option State) := do
  let some j := (← (← Json.parse source).getObj?).get? "triggerState" | return none
  let s ← fromJson? j
  unless toJson (s : State) == j do throw "Unexpected trigger catalog fields"
  return some s

private def fail : Error → Failure
  | .syntax => invalid "postgresql.42601" "Conflicting trigger events or attributes"
  | .privilege => invalid "postgresql.42501" "Insufficient trigger or function privilege"
  | .feature => invalid "postgresql.0A000" "Unsupported PostgreSQL trigger definition"
  | .kind => invalid "postgresql.42809" "Relation kind disallows this trigger"
  | .definition => invalid "postgresql.42P17" "Invalid timing, transition variable or trigger handler"
  | .unknownFunction => invalid "postgresql.42883" "No zero-argument trigger function with this name"
  | .duplicate => invalid "postgresql.42710" "A trigger of this name already exists"
  | .column => invalid "postgresql.42703" "Unknown trigger column"
  | .duplicateColumn => invalid "postgresql.42701" "Repeated trigger column"
  | .args => invalid "postgresql.54023" "Too many trigger arguments"
  | .outside => unsupported "trigger.scope" "Additional lookup, partition, or dependency rules are required"

private def predicate (p : Profile) (c : TriggerDefinition) (t : Target) (cols : List OutputColumn) (fuel : Nat) :
    (w : Option TriggerWhen) → Except Failure (PLift (WhenValid p c t cols w))
  | none => pure ⟨.absent⟩
  | some (.rowNull old _) => do
    if h : wholeRowAllowed c t old = true then return ⟨.rowNull h⟩ else throw (fail .definition)
  | some (.compareRows _ _) => do
    if h : wholeRowsAllowed c t = true then return ⟨.rows h⟩ else throw (fail .definition)
  | some (.expression e) => do
    let full ← match checkPredicateCore NoSubqueries [] noSubqueryChecker fuel p [] (qualifiedRows cols) (some e) with
      | .error (.invalid _) => throw (unsupported "trigger.when" "Additional trigger expression or system-column binding rules are required")
      | other => other
    let allowed ← match checkPredicateCore NoSubqueries [] noSubqueryChecker fuel p [] (permittedRows c t cols) (some e) with
      | .error (.invalid _) => throw (fail .definition)
      | .error (.unsupported d) =>
        if d.code == "whole_row_function" then throw (fail .definition) else throw (.unsupported d)
      | other => other
    if h : full.val = [] then
      if h' : allowed.val = [] then return ⟨.expression (h ▸ full.property) (h' ▸ allowed.property)⟩
    throw (unsupported "trigger.parameters" "Stored trigger conditions require closed expressions")

def check (p : Profile) (ts : Catalog) (state : Option State) (c : TriggerDefinition) (fuel : Nat) :
    Except Failure (Certificate p ts state c) := do
  if fuel == 0 then throw exhausted
  let ⟨ha⟩ ← (show Except Failure (PLift (syntactic c = .ok ())) from
    match syntactic c with
    | .error e => .error (fail e)
    | .ok () => .ok ⟨rfl⟩)
  match hs : state with
  | none => throw (unsupported "trigger.catalog" "Supply the trigger target, procedure and privilege inventory")
  | some s =>
    if wf : legal ts s = true then
      let ⟨env⟩ ← checkEnvironment p ts []
      match ht : targets s c with
      | .error e => throw (fail e)
      | .ok (t,ref) =>
        let src ← checkSource fuel p ts [] [] (some (.table t.name none [] (some t.schema)))
        let ⟨w⟩ ← predicate p c t src.scope.output fuel c.condition
        match hi : install s c t ref with
        | .error e => throw (fail e)
        | .ok d =>
          if z : src.uses = [] then
            return ⟨s,t,ref,src.scope,d,hs,⟨env.wellFormed,env.supported,env.collations⟩,wf,ha,ht,z ▸ src.valid,w,hi⟩
          else throw (unsupported "trigger.parameters" "A trigger has no external parameter slots")
    else throw (invalid "trigger.catalog" "Inconsistent trigger relation and function inventory")

end SQLean.TriggerContract
