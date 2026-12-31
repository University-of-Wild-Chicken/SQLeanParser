import SQLean.RoutineContract.InputCalls
import SQLean.RoutineContract.ConcreteInvocation
import SQLean.RoutineContract.RangeProjection
import SQLean.ExplainContract.Spec

/-! Planning a polymorphic SQL table function. PostgreSQL analyzes the
child before processing EXPLAIN options. In a plan without ANALYZE, the
planner can still check the SQL result against the supplied record when
considering a set-returning function for inlining. -/
namespace SQLean.RoutineContract.PolymorphicExplain
open Advanced SelectContract NamedArguments ExplainContract
open Lean (Json toJson)

variable {r : Routine} {sql source : String} {doc : Json} {call : Call r sql}
  {d : Decision call} {opts : List ExplainOption}

/-- The child binder is allowed to see just the SELECT, without changing
the search path or the installed definition. Preserve both parsed trees. -/
structure Request (r : Routine) (doc : Json) (source : String) where
  original : PostgresGrammar.Parsed source
  raw : PostgresGrammar.ReductionErrors.first original.lexical.pieces original.grammatical.tree = none
  opts : List ExplainOption
  query : Advanced.Query
  parsed : Advanced.parse source = .ok (.explain opts query)
  range : Advanced.From
  targets : List Advanced.SelectItem
  simple : (query == {body := .select {items := targets,source := some range}}) = true
  child : Advanced.Statement
  read : Advanced.parse (renderPostgres (.query query)) = .ok child
  same : (child == .query query) = true
  selection : ConcreteInvocation.Selection r
    (doc.setObjVal! "routineNamedCall" (toJson (renderPostgres (.query query)))) (renderPostgres (.query query))
  call : Call r selection.base.sql
  selected : selection.base.request.uniform? = some (.ok call)
  inputs : InputCalls.Evaluation (doc.setObjVal! "routineNamedCall"
    (toJson (renderPostgres (.query query)))) call
  arguments : ∀ e ∈ call.cmd.arguments, ∃ value, Literal.HasValue e value
  noDefaults : r.defaults.isEmpty = true
  plain : PositionalArguments.variadic r = false
  language : r.body.sql?.isSome = true
  behavior : FunctionBehavior
  properties : functionBehavior r = .ok behavior
  set : ∃ t, effectiveResult r = .setOf t

def request? (r : Routine) (doc : Json) (source : String) (installed := false) :
    Option (Request r doc source) := do
  guard ((doc.getObjVal? "routineNamedCall").toOption == some (toJson source))
  match parsed : Advanced.parse source, properties : functionBehavior r, set : effectiveResult r with
  | .ok (.explain opts query), .ok behavior, .setOf t =>
    let original ← (PostgresGrammar.parse source).toOption
    let .select s := query.body | none
    let some table := s.source | none
    if raw : PostgresGrammar.ReductionErrors.first original.lexical.pieces original.grammatical.tree = none then
      if simple : query == {body := .select {items := s.items,source := some table}} then
        let inner := renderPostgres (.query query)
        match read : Advanced.parse inner with
        | .ok child =>
          if same : child == .query query then
            let selection ← ConcreteInvocation.select? r (doc.setObjVal! "routineNamedCall" (toJson inner)) inner
            -- Only the standalone rule supplies a separate installation
            -- certificate for an already qualified child.
            guard (installed || selection.witness.isNone)
            match selected : selection.base.request.uniform? with
            | some (.ok call) =>
              guard ((recordRange? r call.tree).isSome || (declaredRange? r call.tree).isSome)
              -- Restrict every written argument to the literal grammar,
              -- which has no volatile functions or subplans. Do not
              -- introduce unchecked expressions by expanding defaults.
              if safe : (call.cmd.arguments.all fun e => (Literal.value? e).isSome) = true ∧
                  r.defaults.isEmpty = true ∧ PositionalArguments.variadic r = false ∧
                  r.body.sql?.isSome = true then
                have args : ∀ e ∈ call.cmd.arguments, ∃ value, Literal.HasValue e value := by
                  intro e member
                  obtain ⟨v,known⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp safe.1 e member)
                  exact ⟨v,Literal.sound known⟩
                return ⟨original,raw,opts,query,parsed,table,s.items,simple,child,read,same,selection,call,
                  selected,← InputCalls.evaluate? selection.base call,args,safe.2.1,safe.2.2.1,safe.2.2.2,
                  behavior,properties,⟨t,set⟩⟩
              none
            | _ => none
          none
        | _ => none
    none
  | _,_,_ => none

inductive Bound (d : Decision call) where
  | record (c : RecordCall.Checked d)
  | declared (q : DeclaredRange.Request d) (o : DeclaredRange.Outcome q)

def bind? (d : Decision call) : Option (Bound d) := do
  if let some c := RecordCall.certify? d then return .record c
  let ⟨q,o⟩ ← DeclaredRange.certify? d
  match o with
  | .matched .. | .refused .. | .noArray .. => return .declared q o
  | _ => none

theorem Bound.ready (b : Bound d) : d.issue = none := by
  cases b with
  | record c => exact c.afterBinding
  | declared q => exact q.afterBinding

def Bound.issue : Bound d → Option Diagnostic
  | .record c => c.issue
  | .declared _ o => o.issue

def Bound.spec : Bound d → FunctionTable
  | .record c => c.spec
  | .declared q _ => q.spec

def Bound.expected : Bound d → Option (List OutputColumn)
  | .record c => c.columns
  | .declared .. => none

/-- Strictness blocks inlining even for non-NULL actuals. WITH ORDINALITY
also keeps a function scan, including a one-member ROWS FROM. -/
def inspect (r : Routine) (f : FunctionBehavior) (spec : FunctionTable) : Bool :=
  !spec.ordinality && !f.strict && !f.securityDefiner && decide (f.volatility ≠ .volatile) &&
    !(r.properties.any fun p => p matches .config _)

theorem inspect_iff {f : FunctionBehavior} {spec : FunctionTable} :
    inspect r f spec = true ↔
      spec.ordinality = false ∧ f.strict = false ∧ f.securityDefiner = false ∧
      f.volatility ≠ .volatile ∧ (r.properties.any fun p => p matches .config _) = false := by
  simp [inspect,and_assoc]

inductive Body (b : Bound d) where
  | certified (types : List ScalarType) (flags : List Bool) (bound : d.inputs = some (types,flags))
      (valid : RoutineContract.Certificate .basicV37 [] r
        {routineInvocationTypes := some types,expectedRecord := b.expected})
  | assignment (types : List ScalarType) (flags : List Bool) (bound : d.inputs = some (types,flags))
      (inst : Routine) (resolved : invocationRoutine r (some types) (arrayPolymorphic r) = .ok inst)
      (row fields : List OutputColumn) (typed : RecordCall.projection? inst = some row)
      (provided : b.expected = some fields) (bad : rowAssignment? fields (some row) = some false)
  | point (record : RecordCall.Checked d) (same : b = .record record)
      (m : InputCalls.Mismatch d record)

def Body.failed {b : Bound d} : Body b → Bool
  | .certified .. => false
  | .assignment .. | .point .. => true

/-- A rejected inline check comes with an actual typed, specialized query
and a supplied record, plus either a negative assignment result or a
specific field for which no SQL result coercion exists. Failure to build
a positive body certificate alone never constitutes a rejection. -/
theorem Body.refuted {b : Bound d} (x : Body b) (failed : x.failed = true) :
    ∃ ts bs inst row fields, d.inputs = some (ts,bs) ∧
      invocationRoutine r (some ts) (arrayPolymorphic r) = .ok inst ∧
      (∃ query, inst.body = .quoted [.query query] ∧
        QueriesValid .basicV37 [] inst [.query query] (some row)) ∧
      b.expected = some fields ∧
      (rowAssignment? fields (some row) = some false ∨
        ¬ ∀ (i : Nat) (a z : OutputColumn), row[i]? = some a → fields[i]? = some z →
          sqlResultAssignable a.type.base z.type.base = true) := by
  cases x with
  | certified => simp [Body.failed] at failed
  | assignment ts bs bound inst resolved row fields typed provided bad =>
    exact ⟨ts,bs,inst,row,fields,bound,resolved,RecordCall.projection_typed typed,provided,.inl bad⟩
  | point record same m =>
    subst b
    exact ⟨m.types,m.flags,m.specialized,m.row,m.descriptor,m.bound,m.determined,
      RecordCall.projection_typed m.produced,m.assigned,.inr m.incompatible⟩

def body? (b : Bound d) : Option (Body b) := do
  match bound : d.inputs with
  | some (ts,bs) =>
    if let .ok cert := RoutineContract.check .basicV37 [] r 1024
        {routineInvocationTypes := some ts,expectedRecord := b.expected} then
      return .certified ts bs bound cert.down
    match same : b with
    | .record record =>
      if let some m := InputCalls.mismatch? d record then
        return .point record same m
    | _ => pure ()
    match resolved : invocationRoutine r (some ts) (arrayPolymorphic r) with
    | .ok inst =>
      match typed : RecordCall.projection? inst, provided : b.expected with
      | some row, some fields =>
        if bad : rowAssignment? fields (some row) = some false then
          return .assignment ts bs bound inst resolved row fields typed provided bad
        none
      | _,_ => none
    | _ => none
  | _ => none

/-- An option decoding error wins over instrumentation conflicts. -/
def optionError (opts : List ExplainOption) : Option String :=
  if OptionsValid opts then none else some ((explainOptionError opts).getD "22023")

theorem validOptions : optionError opts = none ↔ OptionsValid opts := by
  unfold optionError
  split <;> simp_all

variable {q : Request r doc source}

inductive Result (q : Request r doc source) (b : Bound q.inputs.decision) where
  | options (code : String) (refused : optionError q.opts = some code)
  | scan (ok : OptionsValid q.opts) (staticPlan : explainFlag q.opts .analyze = false)
      (blocked : inspect r q.behavior b.spec = false)
  | inlineCheck (ok : OptionsValid q.opts) (staticPlan : explainFlag q.opts .analyze = false)
      (eligible : inspect r q.behavior b.spec = true) (body : Body b)

def result? (q : Request r doc source) (b : Bound q.inputs.decision) : Option (Result q b) := do
  match refused : optionError q.opts with
  | some code => return .options code refused
  | none =>
    if plan : explainFlag q.opts .analyze = false then
      if eligible : inspect r q.behavior b.spec then
        return .inlineCheck (validOptions.mp refused) plan eligible (← body? b)
      else return .scan (validOptions.mp refused) plan (Bool.eq_false_iff.mpr eligible)
    none

variable {b : Bound q.inputs.decision}

def Result.issue : Result q b → Option Diagnostic
  | .options code _ => some ⟨"postgresql." ++ code,"Invalid EXPLAIN options"⟩
  | .scan .. => none
  | .inlineCheck _ _ _ body => if body.failed then
      some ⟨"postgresql.42P13","SQL function result does not fit the record descriptor during planning"⟩ else none

theorem Result.success (x : Result q b) (ok : x.issue = none) :
    OptionsValid q.opts ∧ explainFlag q.opts .analyze = false ∧
    (inspect r q.behavior b.spec = true → ∃ ts bs, q.inputs.decision.inputs = some (ts,bs) ∧
      RoutineContract.Certificate .basicV37 [] r {routineInvocationTypes := some ts, expectedRecord := b.expected}) := by
  cases x with
  | options _ _ => simp [issue] at ok
  | scan valid plan blocked => exact ⟨valid,plan,by simp [blocked]⟩
  | inlineCheck valid plan _ body =>
    refine ⟨valid,plan,fun _ => ?_⟩
    cases body with
    | certified ts bs bound cert => exact ⟨ts,bs,bound,cert⟩
    | _ => simp [issue,Body.failed] at ok

theorem Result.failedInspection (x : Result q b) (valid : OptionsValid q.opts)
    (failed : x.issue ≠ none) :
    inspect r q.behavior b.spec = true ∧ ∃ body : Body b, body.failed = true := by
  cases x with
  | options _ refused => rw [validOptions.mpr valid] at refused; contradiction
  | scan => exact False.elim (failed rfl)
  | inlineCheck _ _ eligible body =>
    refine ⟨eligible,body,?_⟩
    by_cases ok : body.failed = true
    · exact ok
    · exact False.elim (failed (by simp [issue,ok]))

def Bound.visible : Bound d → Option RangeProjection.Source
  | .record c => RangeProjection.recordVisible? c
  | .declared _ o => RangeProjection.visible? o

def targets? (stmt : Advanced.Statement) : Option (List Advanced.SelectItem) := do
  let .query query := stmt | none
  let .select s := query.body | none
  guard (query == {body := .select {items := s.items,source := s.source}} && !s.items.isEmpty)
  return s.items

/-- Bind the child list in the post-alias namespace. This includes the
ordinary star, so every successful plan exposes a derivation for all
expanded child columns, independently of the utility descriptor. -/
structure Projection (b : Bound d) where
  scope : RangeProjection.Source
  bound : b.visible = some scope
  items : List Advanced.SelectItem
  selected : targets? call.tree = some items
  result : RangeProjection.Decision scope items

def project? (b : Bound d) : Option (Projection b) := do
  match bound : b.visible, selected : targets? call.tree with
  | some scope, some items =>
    return ⟨scope,bound,items,selected,← RangeProjection.decide? scope items⟩
  | _,_ => none

def Projection.issue {b : Bound d} (p : Projection b) : Option Diagnostic :=
  match p.result with
  | .failed _ code _ => some ⟨"postgresql." ++ code,"Invalid target in the EXPLAIN child"⟩
  | .bound cols _ =>
    if cols.length > 1664 then some ⟨"postgresql.54011","Too many expanded targets"⟩ else none

theorem Projection.correct {b : Bound d} (p : Projection b) :
    p.issue = none ↔ ∃ cols, RangeProjection.Projects p.scope p.items cols ∧ cols.length ≤ 1664 := by
  unfold issue
  cases p.result with
  | failed _ _ bad =>
    constructor
    · intro h; contradiction
    · rintro ⟨_,valid,_⟩; exact False.elim (bad.excludes valid)
  | bound cols typed =>
    dsimp only
    constructor
    · intro ok
      exact ⟨cols,typed,by split at ok <;> first | contradiction | omega⟩
    · rintro ⟨_,other,width⟩
      rw [typed.unique other,ite_eq_right (Nat.not_lt.mpr width)]

inductive Outcome (q : Request r doc source) where
  | conversion (code : String) (failed : q.inputs.error? = some code)
  | argument (clear : q.inputs.error? = none) (e : Diagnostic) (failed : q.inputs.decision.issue = some e)
  | descriptor (clear : q.inputs.error? = none) (b : Bound q.inputs.decision)
      (e : Diagnostic) (failed : b.issue = some e)
  | projection (clear : q.inputs.error? = none) (b : Bound q.inputs.decision)
      (ready : b.issue = none) (p : Projection b) (e : Diagnostic) (failed : p.issue = some e)
  | planning (clear : q.inputs.error? = none) (b : Bound q.inputs.decision)
      (ready : b.issue = none) (p : Projection b) (valid : p.issue = none) (result : Result q b)

def outcome? (q : Request r doc source) : Option (Outcome q) := do
  match clear : q.inputs.error? with
  | some code => return .conversion code clear
  | none =>
    match failed : q.inputs.decision.issue with
    | some e => return .argument clear e failed
    | none =>
      let b ← bind? q.inputs.decision
      match ready : b.issue with
      | some e => return .descriptor clear b e ready
      | none =>
        let p ← project? b
        match valid : p.issue with
        | some e => return .projection clear b ready p e valid
        | none => return .planning clear b ready p valid (← result? q b)

def Outcome.issue : Outcome q → Option Diagnostic
  | .conversion code _ => some ⟨"postgresql." ++ code,"Invalid routine input conversion"⟩
  | .argument _ e _ | .descriptor _ _ e _ | .projection _ _ _ _ e _ => some e
  | .planning _ _ _ _ _ x => x.issue

theorem Outcome.success (o : Outcome q) (ok : o.issue = none) :
    q.inputs.error? = none ∧ q.inputs.decision.issue = none ∧
    (∃ b : Bound q.inputs.decision, b.issue = none ∧ ∃ p : Projection b,
      ∃ cols, RangeProjection.Projects p.scope p.items cols ∧ cols.length ≤ 1664) ∧
    OptionsValid q.opts ∧ explainFlag q.opts .analyze = false := by
  cases o with
  | planning clear b ready p valid result =>
    have h := result.success ok
    exact ⟨clear,b.ready,⟨b,ready,p,p.correct.mp valid⟩,h.1,h.2.1⟩
  | _ => simp [issue] at ok

structure Checked (r : Routine) (doc : Json) (source : String) where
  request : Request r doc source
  result : Outcome request

def check? (r : Routine) (doc : Json) (source : String) : Option (Checked r doc source) := do
  let q ← request? r doc source
  return ⟨q,← outcome? q⟩

def Outcome.stage : Outcome q → String
  | .conversion .. => "input-conversion"
  | .argument .. => q.inputs.decision.stage
  | .descriptor .. => "range-binding"
  | .projection .. => "projection"
  | .planning _ _ _ _ _ (.options ..) => "explain-options"
  | .planning _ _ _ _ _ (.scan ..) => "planned"
  | .planning _ _ _ _ _ (.inlineCheck _ _ _ body) => if body.failed then "sql-inlining" else "planned"

def Outcome.output (o : Outcome q) : Option (List PlanColumn) :=
  if o.issue.isSome then none else some [⟨"QUERY PLAN",resultType q.opts,false⟩]

/-- The child can have any width. Its names and types cannot leak into
the fixed utility result, even when the child adds an ordinality field. -/
theorem Outcome.descriptor_iff (o : Outcome q) (cols : List PlanColumn) :
    o.output = some cols ↔ o.issue = none ∧ cols = [⟨"QUERY PLAN",resultType q.opts,false⟩] := by
  cases h : o.issue <;> simp [output,h,eq_comm]

theorem Outcome.argumentFirst (o : Outcome q) (clear : q.inputs.error? = none)
    (failed : q.inputs.decision.issue = some e) : o.issue = some e := by
  cases o with
  | conversion _ h => rw [clear] at h; contradiction
  | argument _ _ h => exact h.symm.trans failed
  | descriptor _ b _ _ | projection _ b _ _ _ _ | planning _ b _ _ _ _ => rw [b.ready] at failed; contradiction

theorem Result.strict (x : Result q b) (strict : q.behavior.strict = true)
    (valid : OptionsValid q.opts) : x.issue = none := by
  cases x with
  | options _ bad => rw [validOptions.mpr valid] at bad; contradiction
  | scan => rfl
  | inlineCheck _ _ h _ => simp [inspect,strict] at h

theorem Result.ordinal (x : Result q b) (ord : b.spec.ordinality = true)
    (valid : OptionsValid q.opts) : x.issue = none := by
  cases x with
  | options _ bad => rw [validOptions.mpr valid] at bad; contradiction
  | scan => rfl
  | inlineCheck _ _ h _ => simp [inspect,ord] at h

private def Bound.field (encode : OutputColumn → Json) : Bound d → String × Json
  | .record c => ("recordCall",c.report encode)
  | .declared _ o => ("declaredRange",o.report)

private def Outcome.inspected : Outcome q → Option Bool
  | .planning _ _ _ _ _ (.scan ..) => some false
  | .planning _ _ _ _ _ (.inlineCheck ..) => some true
  | _ => none

private def Outcome.refutation (encode : OutputColumn → Json) : Outcome q → List (String × Json)
  | .planning _ _ _ _ _ (.inlineCheck _ _ _ (.point _ _ m)) => [("recordMismatch",m.report)]
  | .planning _ _ _ _ _ (.inlineCheck _ _ _ (.assignment _ _ _ _ _ row fields ..)) =>
    [("recordMismatch",Json.mkObj [("projection",toJson (row.map encode)),
      ("expected",toJson (fields.map encode)),("sqlstate",toJson "42P13")])]
  | _ => []

private def Outcome.rangeField (encode : OutputColumn → Json) : Outcome q → List (String × Json)
  | .descriptor _ b .. => [b.field encode]
  | .projection _ b _ p .. | .planning _ b _ p .. =>
    let child := match p.result with
      | .failed i code _ => Json.mkObj [("targetIndex",toJson i),("sqlstate",toJson code)]
      | .bound cols _ => Json.mkObj [("columns",toJson (cols.map encode))]
    [b.field encode,("explainChild",child)]
  | _ => []

def Checked.conditions (c : Checked r doc source) : List String :=
  c.request.selection.conditions ++ NamedArguments.conditions ++
    ["Planning only, with stock planner settings, permission to execute and no hooks. Constant folding, resource use and execution-time value errors are outside this static type contract."]

def Checked.fields (c : Checked r doc source) (encode : OutputColumn → Json) : List (String × Json) :=
  let x := c.request
  let o := c.result
  let summary := Json.mkObj ([("stage",toJson o.stage),("strict",toJson x.behavior.strict),
      ("volatility",toJson x.behavior.volatility.keyword),("format",toJson (explainFormat x.opts).name)] ++
    o.inspected.toList.map (fun v => ("inlineCheck",toJson v)) ++
    o.output.toList.map (fun cols => ("columns",toJson (cols.map fun col =>
      Json.mkObj [("name",toJson col.name),("type",toJson col.type.name),("nullable",toJson col.nullable)]))) ++
    o.issue.toList.map (fun e => ("sqlstate",toJson (e.code.drop "postgresql.".length).toString)))
  x.selection.fields ++ x.inputs.fields ++
    [("namedCall",x.inputs.decision.report),("routineExplain",summary)] ++ o.rangeField encode ++ o.refutation encode

end SQLean.RoutineContract.PolymorphicExplain
