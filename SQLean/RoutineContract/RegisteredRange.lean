import SQLean.RoutineContract.RegisteredTargets
import SQLean.RoutineContract.RangeClauses

/-! A registry supplies the installed SQL or PL/pgSQL program. A function in FROM
also needs a range namespace. Keep the result descriptor supplied to
the body separate from the columns visible after aliasing and ordinality. -/
namespace SQLean.RoutineContract.RegisteredRange
open Advanced SelectContract ConcreteInvocation
open Lean (Json toJson)
variable {doc : Json} {query : String}

private def functionName? (q : Advanced.Query) : Option Name := do
  let .select s := (← NamedArguments.rangeQuery? (.query q)).body | none
  let expr ← match s.source with
    | some (.rangeFunction e ..) | some (.functionTable _ [e]) => some e
    | none => match s.items with
      | [.expression e none] => some e
      | _ => none
    | _ => none
  match expr with
  | .call p _ | .namedCall p _ | .pgScalar (.quantifiedCall .variadic p _ []) _ => p.getLast?
  | _ => none

structure Request (doc : Json) (query : String) where
  installed : RegisteredTargets.Installed doc query
  selection : Selection installed.routine doc query
  call : NamedArguments.Call installed.routine selection.base.sql
  actual : selection.base.request.uniform? = some (.ok call)
  inputs : InputCalls.Evaluation doc call
  stmt : Advanced.Query
  core : Advanced.Select
  unwrapped : NamedArguments.rangeQuery? call.tree = some stmt
  selected : stmt.body = .select core

variable {q : Request doc query}

def Request.plain (q : Request doc query) : Bool :=
  q.call.tree == .query {body := .select {items := q.core.items, source := q.core.source}}

private def request? (doc : Json) (query : String) (name : Name) : Option (Request doc query) := do
  let entry ← RegisteredTargets.resolveProgram? doc query name
  let sel ← select? entry.routine doc query
  match actual : sel.base.request.uniform? with
  | some (.ok call) =>
    let ⟨stmt,unwrapped⟩ ← (NamedArguments.rangeQuery? call.tree).attach
    match selected : stmt.body with
    | .select core =>
      -- A source-free record is handled only by RecordCall.infer?. The
      -- FROM readers check every clause in the same typed statement.
      if core.source.isNone then
        guard (anonymousSqlRecord entry.routine && call.tree == .query {body := .select {items := core.items}})
      else
        guard ((NamedArguments.declaredRange? entry.routine call.tree).isSome ||
          (NamedArguments.recordRange? entry.routine call.tree).isSome)
      let e ← InputCalls.evaluate? sel.base call
      return ⟨entry,sel,call,actual,e,stmt,core,unwrapped,selected⟩
    | _ => none
  | _ => none

inductive Range (q : Request doc query) where
  | declared (req : DeclaredRange.Request q.inputs.decision) (checked : DeclaredRange.Outcome req)
  | record (checked : RecordCall.Checked q.inputs.decision)

private def range? (q : Request doc query) : Option (Range q) := do
  if let some ⟨req,checked⟩ := DeclaredRange.certify? q.inputs.decision then
    return .declared req checked
  return .record (← RecordCall.certify? q.inputs.decision)

def Range.visible : Range q → Option RangeProjection.Source
  | .declared _ checked => RangeProjection.visible? checked
  | .record checked => RangeProjection.recordVisible? checked

def Range.expected : Range q → Option (List OutputColumn)
  | .declared .. => none
  | .record checked => checked.columns

def Range.issue : Range q → Option Diagnostic
  | .declared _ checked => checked.issue
  | .record checked => checked.issue

def Range.fields (encode : OutputColumn → Json) : Range q → List (String × Json)
  | .declared _ checked => [("declaredRange",checked.report)]
  | .record checked => [("recordCall",checked.report encode)]

def Range.caller (b : Range q) (types : List ScalarType) : PLpgSQL.Caller :=
  {routineInvocationTypes := some types,expectedRecord := b.expected}

/-- The visible descriptor may include renamed columns and ordinality.
Body arguments are checked against the underlying result descriptor. -/
structure Bound (q : Request doc query) (b : Range q) where
  types : List ScalarType
  flags : List Bool
  converted : q.inputs.error? = none
  ready : q.inputs.decision.issue = none
  bound : q.inputs.decision.inputs = some (types,flags)
  scope : RangeProjection.Source
  seen : b.visible = some scope
  clauses : RangeClauses.Checked q.call.tree b.visible

variable {b : Range q}

def Bound.evaluate (x : Bound q b) :=
  (RoutineContract.check .basicV37 [] q.installed.routine 1024 (b.caller x.types)).mapError
    (TargetList.bodyFailure q.installed.routine x.types)

/-- A body is needed only when the outer query demands a row and the
function is entered. A skipped query must still derive its output. -/
inductive Demand (x : Bound q b) where
  | pruned (skip : x.clauses.skips q.installed.routine = true)
  | reached (shape : b.issue = none) (action : NullInputAction)
      (entered : nullInputAction? q.installed.routine x.flags = some action)
      (checked : action ≠ .enterBody ∨ Certificate .basicV37 [] q.installed.routine (b.caller x.types))

structure Valid (q : Request doc query) (b : Range q) (cols : List OutputColumn) extends Bound q b where
  analyzed : clauses.issue = none
  paged : clauses.pageIssue = none
  projected : clauses.columns = cols
  width : cols.length ≤ 1664
  demand : Demand toBound

theorem Valid.unique (x : Valid q b left) (y : Valid q b right) : left = right := by
  rw [← x.projected,← y.projected,x.clauses.unique y.clauses]

theorem Valid.entered (x : Valid q b cols) (required : x.clauses.skips q.installed.routine = false)
    (runs : nullInputAction? q.installed.routine x.flags = some .enterBody) :
    Certificate .basicV37 [] q.installed.routine (b.caller x.types) := by
  cases x.demand with
  | pruned skipped => simp [required] at skipped
  | reached _ _ entered checked =>
    exact checked.resolve_left (fun h => h (Option.some.inj (entered.symm.trans runs)))

inductive Outcome (q : Request doc query) where
  | conversion (code : String) (failure : q.inputs.error? = some code)
  | arguments (d : Diagnostic) (failure : q.inputs.decision.issue = some d)
  | descriptor (b : Range q) (d : Diagnostic) (failure : b.issue = some d)
  | inferred (target : q.core.source = none) (result : RecordCall.Inferred q.inputs.decision)
  | clause {b : Range q} (x : Bound q b) (d : Diagnostic) (failure : x.clauses.issue = some d)
  | page {b : Range q} (x : Bound q b) (d : Diagnostic) (failure : x.clauses.pageIssue = some d)
  | mismatch {b : Range q} (x : Bound q b) (checked : RecordCall.Checked q.inputs.decision)
      (same : b = .record checked) (bad : InputCalls.Mismatch q.inputs.decision checked)
      (needed : x.clauses.skips q.installed.routine = false)
  | body {b : Range q} (x : Bound q b) (entered : nullInputAction? q.installed.routine x.flags = some .enterBody)
      (d : Diagnostic) (failed : x.evaluate = .error (.invalid d))
  | success (b : Range q) (cols : List OutputColumn) (proof : Valid q b cols)

private def finish? (x : Bound q b) : Option (Outcome q) := do
  let r := q.installed.routine
  let plan := x.clauses
  match analyzed : plan.issue with
  | some d => return .clause x d analyzed
  | none =>
    if let some ⟨d,h⟩ := plan.pageIssue.attach then
      if RangePagination.canPrune r then return .page x d h
    let succeed := fun (ready : Demand x) => do
      match paged : plan.pageIssue with
      | some d => return Outcome.page x d paged
      | none =>
        if width : plan.columns.length ≤ 1664 then
          return Outcome.success b plan.columns ⟨x,analyzed,paged,rfl,width,ready⟩
        none
    if skip : plan.skips r = true then return ← succeed (.pruned skip)
    else
      match shape : b.issue with
      | some d =>
        guard (!plan.uncertain r)
        return .descriptor b d shape
      | none =>
        let ⟨a,enter⟩ ← (nullInputAction? r x.flags).attach
        if run : a = .enterBody then
          -- Binding the visible range is distinct from assigning the
          -- body's result row to the caller's record descriptor.
          match same : b with
          | .record record =>
            if let some bad := InputCalls.mismatch? q.inputs.decision record then
              guard (!plan.uncertain r)
              return .mismatch x record same bad (Bool.eq_false_iff.mpr skip)
          | .declared .. => pure ()
          match failed : x.evaluate with
          | .ok valid => succeed (.reached shape a enter (.inr valid.down))
          | .error (.invalid d) =>
            guard (!plan.uncertain r && d.code.startsWith "postgresql.")
            return .body x (enter.trans (congrArg some run)) d failed
          | .error _ => none
        else succeed (.reached shape a enter (.inl run))

private def assess? (q : Request doc query) : Option (Outcome q) := do
  match converted : q.inputs.error? with
  | some code => return .conversion code converted
  | none =>
    match early : q.inputs.decision.issue with
    | some d => return .arguments d early
    | none =>
      let ⟨(ts,bs),bound⟩ ← q.inputs.decision.inputs.attach
      if alone : q.core.source = none then
        return .inferred alone (← RecordCall.infer? q.inputs.decision)
      let b ← range? q
      match seen : b.visible with
      | none =>
        let ⟨d,h⟩ ← b.issue.attach
        return .descriptor b d h
      | some s =>
        let plan ← RangeClauses.check? q.call.tree b.visible
        finish? (b := b) ⟨ts,bs,converted,early,bound,s,seen,plan⟩

def Outcome.issue : Outcome q → Option Diagnostic
  | .conversion code _ => some ⟨"postgresql." ++ code,"Argument conversion failed"⟩
  | .arguments d _ | .descriptor _ d _ | .body _ _ d _ | .page _ d _ => some d
  | .mismatch .. => some ⟨"postgresql.42P13","A numeric result cannot be assigned to the caller's point field"⟩
  | .clause x d _ =>
    if q.plain && x.clauses.projection.any (fun p => p.result matches .failed ..) then
      some ⟨d.code,"Invalid function range projection"⟩
    else some d
  | .success .. | .inferred .. => none

def Outcome.columns : Outcome q → List OutputColumn
  | .inferred .. => [⟨q.installed.routine.name,⟨.catalogAtom .anonymousRecord,true⟩,none⟩]
  | .success _ cols _ => cols
  | _ => []

private def Bound.fields (x : Bound q b) (encode : OutputColumn → Json) : List (String × Json) :=
  if q.plain && x.clauses.aggregate.isNone then
    let failure := x.clauses.projection.toList.flatMap fun p =>
      match p.result with
      | .failed pos code _ => [("rangeProjection",Json.mkObj [("targetIndex",toJson pos),("sqlstate",toJson code)])]
      | _ => []
    b.fields encode ++ failure
  else x.clauses.fields q.installed.routine ++
    (if x.clauses.issue.isSome || x.clauses.skips q.installed.routine then [] else b.fields encode)

def Outcome.fields (o : Outcome q) (encode : OutputColumn → Json) : List (String × Json) :=
  q.selection.fields ++ q.inputs.fields ++ [("namedCall",q.inputs.decision.report)] ++
    match o with
    | .descriptor b .. => b.fields encode
    | .inferred _ result =>
      [("recordCall",Json.mkObj [("inferredTypes",toJson
        (result.columns.map fun c => UnknownArguments.label c.type.base.unmodified))])]
    | .mismatch x _ _ bad _ => ("recordMismatch",bad.report) :: x.fields encode
    | .clause x .. | .page x .. | .body x .. => x.fields encode
    | .success _ _ v => v.toBound.fields encode ++ match v.demand with
      | .pruned _ => [("routineBodySkipped",toJson true)]
      | .reached _ a .. => [("strictSkip",toJson (a != .enterBody))]
    | _ => []

def Outcome.conditions (o : Outcome q) : List String :=
  let clauses := match o with
    | .clause x .. | .page x .. | .body x .. | .mismatch x .. => x.clauses.conditions
    | .success _ _ v => v.clauses.conditions
    | _ => []
  q.selection.conditions ++ (if PositionalArguments.variadic q.installed.routine then
    NamedArguments.variadicConditions else NamedArguments.conditions) ++ clauses ++
    [if q.installed.routine.body.sql?.isSome && q.plain && clauses.isEmpty then
      "The installed SQL function supplies the only range or a single record target. Aliases and ordinality affect the visible namespace. Row counts, values and execution failures are external."
    else "The installed function supplies the only range. The caller sees aliases and ordinality, while the body uses the original descriptor. Unmodeled execution effects and result values are external."]

def check? (schema query : String) (q : Advanced.Query) :
    Option ((reg : Json) × (req : Request (RegisteredTargets.caller reg query) query) × Outcome req) := do
  let name ← functionName? q
  let doc ← (Json.parse schema).toOption
  let reg ← (doc.getObjVal? "routineRegistry").toOption
  guard (doc == Json.mkObj [("tables",.arr #[]),("routineRegistry",reg)])
  guard ((Advanced.parse query).toOption == some (.query q))
  let req ← request? (RegisteredTargets.caller reg query) query name
  return ⟨reg,req,← assess? req⟩

end SQLean.RoutineContract.RegisteredRange
