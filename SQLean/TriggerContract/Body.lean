import SQLean.TriggerContract.Checker
import SQLean.RoutineContract.Checker

namespace SQLean.TriggerContract
open Advanced SelectContract

/-- The OID identifies the stored function whose qualified PL definition was supplied. -/
structure HandlerBody where
  oid : Nat
  routine : Routine

def registeredSite (c : TriggerDefinition) (d : Descriptor) (e : TriggerEvent) : RoutineContract.TriggerSite :=
  { schema := d.schema, table := d.relation, rowLevel := c.rowLevel,
    oldTable := d.oldTable, newTable := d.newTable,
    operation := match e with
      | .insert => "insert" | .update _ => "update" | .delete => "delete" | .truncate => "truncate",
    timing := match c.timing with
      | .before => "before" | .after => "after" | .insteadOf => "instead of" }

structure RegisteredBody (p : Profile) (ts : Catalog) (s : Option State) (c : TriggerDefinition)
    (registration : Certificate p ts s c) (body : HandlerBody) where
  catalogFunction : ConversionContract.Proc
  found : registration.inventory.functions.find? (fun f => f.oid == registration.descriptor.handler) = some catalogFunction
  handler : body.oid = registration.descriptor.handler
  qualified : body.routine.schema = some catalogFunction.schema ∧ body.routine.name = catalogFunction.name
  relationKind : registration.target.kind = "r"
  invocations : ∀ e ∈ c.events, Nonempty (RoutineContract.TriggerCertificate p ts body.routine
    (registeredSite c registration.descriptor e))

private def checkEvents (p : Profile) (ts : Catalog) (c : TriggerDefinition) (d : Descriptor) (r : Routine)
    (fuel : Nat) : (es : List TriggerEvent) →
    Except Failure (PLift (∀ e ∈ es, Nonempty (RoutineContract.TriggerCertificate p ts r (registeredSite c d e))))
  | [] => pure ⟨by simp⟩
  | e :: tail => do
    let first ← RoutineContract.checkTrigger p ts r (registeredSite c d e) fuel
    let rest ← checkEvents p ts c d r fuel tail
    return ⟨by
      intro x member
      rcases List.mem_cons.mp member with hx | ht
      · subst x
        exact ⟨first⟩
      · exact rest.down x ht⟩

/-- Specialize an installed ordinary-table trigger to the supplied stored body on every firing event.
    CREATE TRIGGER can be checked independently when the procedure source is unavailable. -/
def checkRegisteredBody {p : Profile} {ts : Catalog} {s : Option State} {c : TriggerDefinition}
    (registration : Certificate p ts s c) (body : HandlerBody) (fuel : Nat := 1024) :
    Except Failure (RegisteredBody p ts s c registration body) := do
  let mismatch := invalid "trigger_handler_identity" "The supplied OID and qualified function name must identify the installed handler"
  if h : body.oid = registration.descriptor.handler then
    match hf : registration.inventory.functions.find? (fun f => f.oid == registration.descriptor.handler) with
    | none => throw mismatch
    | some f =>
      if hq : body.routine.schema = some f.schema ∧ body.routine.name = f.name then
        if hr : registration.target.kind = "r" then
          let events ← checkEvents p ts c registration.descriptor body.routine fuel c.events
          return ⟨f,hf,h,hq,hr,events.down⟩
        else throw (unsupported "trigger_body_relation_kind" "The PL invocation context requires an ordinary table")
      else throw mismatch
  else throw mismatch

end SQLean.TriggerContract
