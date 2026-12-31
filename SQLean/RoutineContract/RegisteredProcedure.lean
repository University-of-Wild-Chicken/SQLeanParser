import SQLean.RoutineContract.RegisteredTargets
import SQLean.RoutineContract.ProcedureSlots

/-! Standalone CALL of an installed polymorphic SQL procedure. Lookup
sees every written slot, including OUT placeholders. Only inputs enter
the SQL body, and only OUT and INOUT slots appear in the result. -/
namespace SQLean.RoutineContract.RegisteredProcedure
open Advanced SelectContract ConcreteInvocation
open Lean (Json toJson)

variable {doc : Json} {query : String}

structure Request (doc : Json) (query : String) where
  written : ProcedureCall
  parsed : ((Advanced.parse query).toOption == some (.procedureCall written)) = true
  installed : RegisteredTargets.Installed doc query
  procedure : (installed.routine.result == .procedure) = true
  sql : installed.routine.body.sql?.isSome = true
  selection : ConcreteInvocation.Selection installed.routine doc query
  call : NamedArguments.Call installed.routine selection.base.sql
  actual : selection.base.request.uniform? = some (.ok call)
  positional : call.cmd.namedArguments = []
  name : call.cmd.name = installed.routine.name
  schema : call.cmd.schema = some (namespaceOf installed.routine)
  arguments : NamedArguments.Decision call
  resolved : NamedArguments.decide? call = some arguments

/-- The candidate whose body we inspect is the sole visible entry at
the selected name, even with unrelated entries in the registry. -/
theorem Request.visible (q : Request doc query) :
    CallContract.visibleNamed q.installed.lookup.registry q.call.cmd =
      [q.installed.lookup.installed] := by
  have restrict : CallContract.visibleNamed q.installed.lookup.registry q.call.cmd =
      (ConcreteInvocation.matching q.installed.routine q.installed.lookup.registry).filter
        (fun x => x.schema.any [namespaceOf q.installed.routine].contains) := by
    simp [CallContract.visibleNamed,q.name,q.schema,ConcreteInvocation.matching,
      List.singleton,List.filter_filter,Bool.and_comm]
  simp [restrict,q.installed.lookup.only,q.installed.lookup.schema]

private def request? (doc : Json) (query : String) (cmd : ProcedureCall) :
    Option (Request doc query) := do
  if parsed : ((Advanced.parse query).toOption == some (.procedureCall cmd)) = true then
    let i ← RegisteredTargets.resolveProgram? doc query cmd.name
    if proc : (i.routine.result == .procedure) = true ∧ i.routine.body.sql?.isSome = true then
      let s ← ConcreteInvocation.select? i.routine doc query
      match actual : s.base.request.uniform? with
      | some (.ok c) =>
        if routed : c.cmd.namedArguments = [] ∧ c.cmd.name = i.routine.name ∧
            c.cmd.schema = some (namespaceOf i.routine) then
          let ⟨arguments,resolved⟩ ← (NamedArguments.decide? c).attach
          return ⟨cmd,parsed,i,proc.1,proc.2,s,c,actual,routed.1,routed.2.1,routed.2.2,arguments,resolved⟩
      | _ => none
  none

variable {q : Request doc query}

inductive Outcome (q : Request doc query) where
  | arguments (d : Diagnostic) (refused : q.arguments.issue = some d)
  | body (p : ProcedureSlots.Certificate q.arguments) (d : Diagnostic)
      (refused : RoutineContract.check .basicV37 [] q.installed.routine 1024 (TargetList.caller p.types) =
        .error (.invalid d))
  | success (p : ProcedureSlots.Certificate q.arguments)
      (checked : RoutineContract.Certificate .basicV37 [] q.installed.routine (TargetList.caller p.types))

private def assess? (q : Request doc query) : Option (Outcome q) := do
  match issue : q.arguments.issue with
  | some d => return .arguments d issue
  | none =>
    let p ← ProcedureSlots.certify? q.arguments
    match checked : RoutineContract.check .basicV37 [] q.installed.routine 1024 (TargetList.caller p.types) with
    | .ok proof => return .success p proof.down
    | .error (.invalid d) =>
      guard (d.code.startsWith "postgresql.")
      return .body p d checked
    | .error _ => none

def Outcome.issue : Outcome q → Option Diagnostic
  | .arguments d _ | .body _ d _ => some d
  | .success .. => none

def Outcome.columns : Outcome q → List OutputColumn
  | .success p _ => p.descriptor.fields
  | _ => []

theorem Outcome.priority (o : Outcome q) (bad : q.arguments.issue = some d) :
    o.issue = some d := by
  cases o with
  | arguments _ refused => exact refused.symm.trans bad
  | body p _ _ | success p _ => simp [p.ready] at bad

/-- Each successful result preserves the declaration indices. The
certificate uses the input projection of those same slots. -/
theorem Outcome.sound (o : Outcome q) (ok : o.issue = none) :
    ∃ p : ProcedureSlots.Certificate q.arguments,
      o.columns = p.descriptor.fields ∧
      p.descriptor.slots.map ProcedureSlots.Slot.position = List.range q.installed.routine.arguments.length ∧
      RoutineContract.Certificate .basicV37 [] q.installed.routine (TargetList.caller p.types) := by
  cases o with
  | success p checked => exact ⟨p,rfl,p.descriptor.routed.ordered,checked⟩
  | _ => simp [issue] at ok

structure Decision (doc : Json) (query : String) where
  request : Request doc query
  outcome : Outcome request

def check? (schema query : String) (cmd : ProcedureCall) :
    Option ((registry : Json) × Decision (RegisteredTargets.caller registry query) query) := do
  let doc ← (Json.parse schema).toOption
  let registry ← (doc.getObjVal? "routineRegistry").toOption
  guard (doc == Json.mkObj [("tables",.arr #[]),("routineRegistry",registry)])
  let q ← request? (RegisteredTargets.caller registry query) query cmd
  return ⟨registry,q,← assess? q⟩

def Decision.issue (d : Decision doc query) := d.outcome.issue
def Decision.columns (d : Decision doc query) := d.outcome.columns

def Decision.fields (d : Decision doc query) : List (String × Json) :=
  let header := d.request.selection.fields ++ [("namedCall",d.request.arguments.report)]
  header ++ match d.outcome with
  | .arguments .. => []
  | .body p .. => [("procedureCall",p.report)]
  | .success p _ =>
    let signature := Json.mkObj [("schema",toJson p.concrete.schema),("name",toJson p.concrete.name),
      ("inputTypes",toJson ((inputArgs p.concrete).map fun a => a.type.toSql))]
    [("procedureCall",p.report),("resolvedProcedure",signature)]

def Decision.conditions (d : Decision doc query) : List String :=
  let rules := if PositionalArguments.variadic d.request.installed.routine then
      NamedArguments.variadicConditions else NamedArguments.conditions
  d.request.selection.conditions ++ rules ++
    ["CALL resolves OUT placeholders during lookup. Only IN, INOUT and packed VARIADIC arguments reach the SQL body. Execution privileges, returned values, side effects and catalog changes require separate checks."]

end SQLean.RoutineContract.RegisteredProcedure
