import SQLean.RoutineContract.RegisteredTargets
import SQLean.RoutineContract.MixedValues

/-! A single installed function applied to a derived VALUES relation.
All rows share the same types. Strictness is evaluated after reordering
the arguments and packing variadics, separately for each row. -/
namespace SQLean.RoutineContract.RegisteredValues
open Advanced SelectContract ConcreteInvocation NamedArguments
open Lean (Json toJson)

private def target? (tree : Advanced.Statement) : Option (Name × Name) := do
  let .query q := tree | none
  let .select s := q.body | none
  let [.expression e alias] := s.items | none
  let some (.derived sub ..) := s.source | none
  let .values _ := sub.body | none
  let name ← match e with
    | .call path _ | .namedCall path _ | .pgScalar (.quantifiedCall .variadic path _ []) _ => path.getLast?
    | _ => none
  guard (alias.all exactIdentifier)
  return (name,alias.getD name)

structure Request (doc : Json) (query : String) where
  installed : RegisteredTargets.Installed doc query
  selection : Selection installed.routine doc query
  name : selection.base.request.cmd.name = installed.routine.name
  schema : selection.base.request.cmd.schema = some (namespaceOf installed.routine)
  label : Name
  target : target? selection.base.request.tree = some (installed.routine.name,label)
  batch : MixedValues.Batch selection.base.request
  checked : MixedValues.check? selection.base.request = some batch

variable {doc : Json} {query : String} {q : Request doc query}

theorem Request.visible (q : Request doc query) :
    CallContract.visibleNamed q.installed.lookup.registry q.selection.base.request.cmd =
      [q.installed.lookup.installed] :=
  q.installed.lookup.visible _ q.name q.schema

/-- In particular, even a skipped row has an independently checked
argument vector. A NULL in a different row cannot supply its flags. -/
structure Frame (q : Request doc query) where
  types : List ScalarType
  flags : List Bool
  bound : q.batch.selected.decision.inputs = some (types,flags)
  action : NullInputAction
  observed : q.batch.selected.action = some action

theorem Frame.row (f : Frame q) (i : Fin q.batch.scope.table.rows.length) :
    ∃ e ∈ q.batch.entries, e.index = i ∧ ∃ fs act,
      e.decision.inputs = some (f.types,fs) ∧ nullInputAction? q.installed.routine fs = some act :=
  q.batch.bound f.bound i

theorem Frame.entered (f : Frame q) :
    f.action = .enterBody ↔ ∃ e ∈ q.batch.entries, e.action = some .enterBody := by
  rw [← q.batch.enter_iff,f.observed,Option.some.injEq]

def Frame.verify (f : Frame q) :=
  RoutineContract.check .basicV37 [] q.installed.routine 1024 (TargetList.caller f.types)

variable {f : Frame q}

/-- A scalar SQL body may need analysis for inlining even if every
row skips execution. Require a planning witness in exactly this case. -/
inductive Demand (f : Frame q) where
  | run (entered : f.action = .enterBody)
  | plan (skipped : f.action ≠ .enterBody) (inspect : strictPlan? q.batch.selected.call = some true)

inductive Body (f : Frame q) where
  | checked (demand : Demand f)
      (proof : Certificate .basicV37 [] q.installed.routine (TargetList.caller f.types))
  | skipped (strict : f.action ≠ .enterBody) (clear : strictPlan? q.batch.selected.call = some false)

theorem Body.reached (b : Body f) (e : MixedValues.Entry q.selection.base.request q.batch.scope)
    (member : e ∈ q.batch.entries) (entered : e.action = some .enterBody) :
    Certificate .basicV37 [] q.installed.routine (TargetList.caller f.types) := by
  cases b with
  | checked _ proof => exact proof
  | skipped strict => exact (strict (f.entered.mpr ⟨e,member,entered⟩)).elim

inductive Outcome (q : Request doc query) where
  | argument (d : Diagnostic) (failed : q.batch.selected.decision.issue = some d)
  | body (f : Frame q) (target : TargetCall.Projection q.batch.selected.decision)
      (demand : Demand f) (d : Diagnostic) (failed : f.verify = .error (.invalid d))
  | ready (f : Frame q) (target : TargetCall.Projection q.batch.selected.decision) (body : Body f)
  | inferred (r : RecordCall.Inferred q.batch.selected.decision)
  | skipRecord (f : Frame q) (anon : anonymousSqlRecord q.installed.routine = true)
      (strict : f.action ≠ .enterBody) (clear : strictPlan? q.batch.selected.call = some false)

private def inspect? (f : Frame q) (t : TargetCall.Projection q.batch.selected.decision)
    (need : Demand f) : Option (Outcome q) := do
  match result : f.verify with
  | .ok cert => return .ready f t (.checked need cert.down)
  | .error (.invalid d) =>
    guard (d.code.startsWith "postgresql.")
    if f.action != .enterBody then guard (d.code == "postgresql.42883")
    return .body f t need d result
  | .error _ => none

def assess? (q : Request doc query) : Option (Outcome q) := do
  let d := q.batch.selected.decision
  if let some ⟨issue,failed⟩ := d.issue.attach then return .argument issue failed
  let ⟨(ts,bs),bound⟩ ← d.inputs.attach
  let ⟨a,observed⟩ ← q.batch.selected.action.attach
  let frame : Frame q := ⟨ts,bs,bound,a,observed⟩
  if anon : anonymousSqlRecord q.installed.routine then
    if entered : a = .enterBody then
      return .inferred (← RecordCall.infer? d)
    else
      if clear : strictPlan? q.batch.selected.call = some false then
        return .skipRecord frame anon entered clear
      none
  let target ← TargetCall.certify? d
  if entered : a = .enterBody then inspect? frame target (.run entered)
  else
    match plan : strictPlan? q.batch.selected.call with
    | some true => inspect? frame target (.plan entered plan)
    | some false => return .ready frame target (.skipped entered plan)
    | none => none

def Outcome.issue : Outcome q → Option Diagnostic
  | .argument d _ | .body _ _ _ d _ => some d
  | _ => none

def Outcome.columns : Outcome q → List OutputColumn
  | .ready _ t _ => [t.column]
  | .inferred .. | .skipRecord .. => [⟨q.label,⟨.catalogAtom .anonymousRecord,true⟩,none⟩]
  | _ => []

theorem Outcome.one (o : Outcome q) (ok : o.issue = none) : o.columns.length = 1 := by
  cases o <;> simp_all [issue,columns]

private def skippedFields := [("routineBodySkipped",toJson true),("strictOnNullInput",toJson true)]

def Outcome.fields (o : Outcome q) : List (String × Json) :=
  let named := if q.selection.base.request.uniform?.isSome then q.batch.selected.decision.report
    else q.batch.report
  q.selection.fields ++ [("namedCall",named)] ++
    match o with
    | .argument .. => []
    | .inferred r => [("recordCall",Json.mkObj [("inferredTypes",toJson
        (r.columns.map fun c => UnknownArguments.label c.type.base.unmodified))])]
    | .skipRecord .. => skippedFields
    | .body _ t demand .. => ("selectedCall",t.report) :: match demand with
      | .plan .. => [("routineBodyPlanning",toJson true)]
      | .run .. => []
    | .ready f t _ => ("selectedCall",t.report) :: if f.action == .enterBody then [] else skippedFields

def Request.conditions (q : Request doc query) :=
  q.selection.conditions ++ MixedValues.conditions ++
    (if PositionalArguments.variadic q.installed.routine then variadicConditions else NamedArguments.conditions) ++
    ["The stock planner can inspect a strict SQL scalar body before scanning the rows. Execution errors and result values are external."]

def check? (schema query : String) (q : Advanced.Query) :
    Option ((reg : Json) × (req : Request (RegisteredTargets.caller reg query) query) × Outcome req) := do
  let (name,label) ← target? (.query q)
  let doc ← (Json.parse schema).toOption
  let reg ← (doc.getObjVal? "routineRegistry").toOption
  guard (doc == Json.mkObj [("tables",.arr #[]),("routineRegistry",reg)])
  guard ((Advanced.parse query).toOption == some (.query q))
  let caller := RegisteredTargets.caller reg query
  let entry ← RegisteredTargets.resolveProgram? caller query name
  let sel ← select? entry.routine caller query
  let ⟨batch,checked⟩ ← (MixedValues.check? sel.base.request).attach
  if valid : sel.base.request.cmd.name = entry.routine.name ∧
      sel.base.request.cmd.schema = some (namespaceOf entry.routine) ∧
      target? sel.base.request.tree = some (entry.routine.name,label) then
    let req : Request caller query := ⟨entry,sel,valid.1,valid.2.1,label,valid.2.2,batch,checked⟩
    return ⟨reg,req,← assess? req⟩
  none

end SQLean.RoutineContract.RegisteredValues
