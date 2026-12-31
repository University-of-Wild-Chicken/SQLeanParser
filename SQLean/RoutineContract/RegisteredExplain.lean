import SQLean.RoutineContract.RegisteredTargets
import SQLean.RoutineContract.PolymorphicExplain

/-! EXPLAIN over an installed SQL table function. The registry supplies
the body. The child supplies its arguments, record layout and aliases.
Bind the child before checking options or inspecting an inline plan. -/
namespace SQLean.RoutineContract.RegisteredExplain
open Advanced SelectContract ConcreteInvocation
open Lean (Json)

private def rangeName? (query : Advanced.Query) : Option Name := do
  let .select s := query.body | none
  let expr ← match s.source with
    | some (.rangeFunction e ..) | some (.functionTable _ [e]) => some e
    | _ => none
  match expr with
  | .call path _ | .namedCall path _ => path.getLast?
  | _ => none

structure Decision (doc : Json) (source : String) where
  installed : RegisteredTargets.Installed doc source
  checked : PolymorphicExplain.Checked installed.routine doc source
  name : checked.request.call.cmd.name = installed.routine.name
  schema : checked.request.call.cmd.schema = some (namespaceOf installed.routine)

variable {doc : Json} {source : String}

theorem Decision.visible (d : Decision doc source) :
    CallContract.visibleNamed d.installed.lookup.registry d.checked.request.call.cmd =
      [d.installed.lookup.installed] :=
  d.installed.lookup.visible _ d.name d.schema

theorem Decision.output (d : Decision doc source) (ok : d.checked.result.issue = none) :
    d.checked.result.output =
      some [⟨"QUERY PLAN",ExplainContract.resultType d.checked.request.opts,false⟩] :=
  (d.checked.result.descriptor_iff _).mpr ⟨ok,rfl⟩

def Decision.fields (d : Decision doc source) (encode : OutputColumn → Json) :=
  -- The qualification belongs to the child. Retain the entire submitted
  -- statement as the caller, including its options and original spelling.
  d.installed.lookup.fields d.checked.request.selection.base.sql ++
    (d.checked.fields encode).filter fun field =>
      field.1 != "routineLookup" && field.1 != "concreteInvocation"

def check? (schema source : String) (opts : List ExplainOption) (query : Advanced.Query) :
    Option ((reg : Json) × Decision (RegisteredTargets.caller reg source) source) := do
  let name ← rangeName? query
  let doc ← (Json.parse schema).toOption
  let reg ← (doc.getObjVal? "routineRegistry").toOption
  guard (doc == Json.mkObj [("tables",.arr #[]),("routineRegistry",reg)])
  guard ((Advanced.parse source).toOption == some (.explain opts query))
  let caller := RegisteredTargets.caller reg source
  let entry ← RegisteredTargets.resolveProgram? caller source name
  let request ← PolymorphicExplain.request? entry.routine caller source true
  if chosen : request.call.cmd.name = entry.routine.name ∧
      request.call.cmd.schema = some (namespaceOf entry.routine) then
    let result ← PolymorphicExplain.outcome? request
    return ⟨reg,entry,⟨request,result⟩,chosen.1,chosen.2⟩
  none

end SQLean.RoutineContract.RegisteredExplain
