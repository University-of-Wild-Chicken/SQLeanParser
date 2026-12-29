import SQLean.PLpgSQL.ScalarCalls
import SQLean.RoutineContract.Spec

/-! Derive a Boolean helper result from its installed PL/pgSQL definition.
The wrapper supplies the call site and both argument positions. No callee
result observation is consumed on this path. -/
namespace SQLean.PLpgSQL.ScalarHelper
open Advanced BodyTransfer
open Lean (Json toJson)

/-- A STRICT comparison bypasses the entire body on a NULL argument,
including its special branch for two NULLs. -/
def skip (strict : Bool) (x y : Option Int) : Bool :=
  strict && (x.isNone || y.isNone)

inductive Applies (p : Comparison) (strict : Bool) (x y : Option Int) : Option Bool → Prop where
  | skipped (h : skip strict x y = true) : Applies p strict x y none
  | entered (h : skip strict x y = false) (proof : CompareResult p x y v) :
      Applies p strict x y v

def invoke (p : Comparison) (strict : Bool) (x y : Option Int) : Option Bool :=
  if skip strict x y then none else p.eq x y

theorem invoke_iff : invoke p strict x y = v ↔ Applies p strict x y v := by
  constructor
  · rintro rfl
    unfold invoke
    split
    · exact .skipped ‹_›
    · exact .entered (Bool.eq_false_iff.mpr ‹¬ _›) (p.correct x y)
  · intro h
    cases h with
    | skipped h => simp [invoke,h]
    | entered h cmp => simp [invoke,h,ScalarCalls.comparison_unique p x y cmp]

/-- Truth table for the outer NOT, retaining UNKNOWN independently of
whether it arose from a strict call or from SQL integer comparison. -/
inductive Negates : Option Bool → Option Bool → Prop where
  | unknown : Negates none none
  | yes : Negates (some false) (some true)
  | no : Negates (some true) (some false)

theorem negates_iff : Negates v w ↔ v.map (!·) = w := by
  constructor
  · intro h
    cases h <;> rfl
  · rintro rfl
    cases v with
    | none => exact .unknown
    | some b => cases b <;> constructor

structure Outcome where
  inner : Option Bool
  outer : Option Bool

def evaluate (p : Comparison) (strict : Bool) (x y : Option Int) : Outcome :=
  let v := invoke p strict x y
  ⟨v,v.map (!·)⟩

def Execution (p : Comparison) (strict : Bool) (x y : Option Int) (o : Outcome) : Prop :=
  Applies p strict x y o.inner ∧ Negates o.inner o.outer

theorem evaluate_iff : evaluate p strict x y = o ↔ Execution p strict x y o := by
  cases o
  simp only [evaluate,Outcome.mk.injEq,Execution,← invoke_iff,negates_iff]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

/-- For the same helper output, observing its result and evaluating its
body agree on the wrapper's return value. -/
theorem observation_agrees (h : Execution p strict x y o) :
    o.inner.map (!·) = o.outer := negates_iff.mp h.2

/-- Resolution is independent of the argument values. -/
structure Definition where
  helper : Routine
  comparison : ComparisonProof helper
  strict : Bool

def resolve? (r : Routine) (t fn : Name) (input : Json) : Option Definition := do
  let source ← (input.getObjValAs? String "definition").toOption
  guard (input == Json.mkObj [("type",toJson t),("representation","binary-int4"),
    ("definition",toJson source)])
  let .routine helper ← (Advanced.parse source).toOption | none
  let props ← (RoutineContract.functionBehavior helper).toOption
  guard (helper.name == fn && helper.schema.all (· == "public") &&
    r.schema.all (· == "public") && RoutineContract.exactIdentifier t &&
    RoutineContract.headerSupportedWith r (fun _ => true) &&
    RoutineContract.headerSupportedWith helper (fun _ => true) &&
    helper.defaults.isEmpty && props.volatility == .immutable &&
    helper.properties.all (fun | .volatility _ | .strict _ => true | _ => false))
  let proof ← comparisonProof? helper
  guard (proof.plan.target == t)
  return ⟨helper,proof,props.strict⟩

structure Binding where
  helper : Routine
  comparison : ComparisonProof helper
  strict : Bool
  x : Option Int
  y : Option Int

def bind? {r : Routine} (p : ScalarCalls.Plan r) (doc : Json) : Option Binding := do
  let .negate t fn .. := p | none
  let (input,[a,b]) ← ScalarCalls.inputs? doc | none
  guard ((doc.getObjVal? "tables").toOption == some (.arr #[]))
  let x ← ScalarCalls.int4? a
  let y ← ScalarCalls.int4? b
  let d ← resolve? r t fn input
  return ⟨d.helper,d.comparison,d.strict,x,y⟩

structure Call {r : Routine} (p : ScalarCalls.Plan r) (doc : Json) where
  input : Binding
  bound : bind? p doc = some input
  outcome : Outcome
  proof : Execution input.comparison.plan input.strict input.x input.y outcome

theorem Call.unique (a b : Call p doc) : a.outcome = b.outcome := by
  obtain ⟨u,hu,x,hx⟩ := a
  obtain ⟨v,hv,y,hy⟩ := b
  obtain rfl := Option.some.inj (hu.symm.trans hv)
  exact (evaluate_iff.mpr hx).symm.trans (evaluate_iff.mpr hy)

def check? {r : Routine} (p : ScalarCalls.Plan r) (doc : Json) : Option (Call p doc) :=
  match h : bind? p doc with
  | none => none
  | some i => some ⟨i,h,_,evaluate_iff.mp rfl⟩

theorem check_iff : (check? p doc).isSome ↔ Nonempty (Call p doc) := by
  constructor
  · intro h
    exact ⟨(check? p doc).get h⟩
  · rintro ⟨⟨i,h,_⟩⟩
    unfold check?
    split
    · simp_all
    · rfl

def Call.report {p : ScalarCalls.Plan r} (c : Call p doc) : Json :=
  let i := c.input
  let info := Json.mkObj [("function",toJson i.helper.name),("strict",toJson i.strict),
    ("bothNull",toJson i.comparison.plan.bothNull),("fallback",toJson i.comparison.plan.fallback),
    ("value",toJson c.outcome.inner)]
  Json.mkObj [("type",toJson p.target),("rule",toJson p.rule),
    ("helper",info),("value",toJson c.outcome.outer)]

def conditions := [
  "The public wrapper and supplied helper are installed. The unqualified call resolves to this exact helper on both evaluated arguments in order.",
  "The visible named type uses binary int4 representation and casts. Stock operators and conversions apply with no interfering hooks or resource failures."]

end SQLean.PLpgSQL.ScalarHelper
