import SQLean.PLpgSQL.AggregateNumeric
import SQLean.PLpgSQL.ScalarCalls

/-! An ordered group of integer inputs to a non-strict PL/pgSQL transition
function and a single final call. A NULL transition result is a new state,
so later inputs can initialize a fresh row. Supplying no input at all still
runs the final function on the initial state. -/
namespace SQLean.PLpgSQL.AggregateCalls

open Advanced CompositeNumeric
open CompositeTransfer (Plan project? inputsBy?)
open Lean (Json toJson)

structure Functions where
  transition : Plan
  finish : Plan
  empty : Row

inductive Verdict where
  | stepError (completed : Nat) (code : String)
  | finalError (completed : Nat) (code : String)
  | value (completed : Nat) (result : Option Int)
  deriving Repr, DecidableEq

def Verdict.completed : Verdict → Nat
  | .stepError n _ | .finalError n _ | .value n _ => n

def Verdict.code : Verdict → Option String
  | .stepError _ s | .finalError _ s => some s
  | .value .. => none

/-- The index counts completed transitions. An error in a transition
prevents the remaining transitions and the finalizer from running. -/
inductive Group (f : Functions) : Nat → Option Row → List (Option Int) → Verdict → Prop where
  | done (last : Execution f.finish (s.getD f.empty) none (.ok (.number v))) :
      Group f i s [] (.value i v)
  | final (last : Execution f.finish (s.getD f.empty) none (.error e)) :
      Group f i s [] (.finalError i e)
  | stop (first : Execution f.transition (s.getD f.empty) x (.error e)) :
      Group f i s (x :: xs) (.stepError i e)
  | next (first : Execution f.transition (s.getD f.empty) x (.ok (.state t)))
      (rest : Group f (i+1) t xs out) : Group f i s (x :: xs) out

def run (f : Functions) (i : Nat) (s : Option Row) : List (Option Int) → Option Verdict
  | [] =>
    match evaluate f.finish (s.getD f.empty) none with
    | some (.ok (.number v)) => some (.value i v)
    | some (.error e) => some (.finalError i e)
    | _ => none
  | x :: xs =>
    match evaluate f.transition (s.getD f.empty) x with
    | some (.ok (.state t)) => run f (i+1) t xs
    | some (.error e) => some (.stepError i e)
    | _ => none

theorem Group.exact (h : Group f i s xs out) : run f i s xs = some out := by
  induction h with
  | done h | final h | stop h => simp [run, h.exact]
  | next h _ ih => simp [run,h.exact,ih]

theorem run_iff : run f i s xs = some out ↔ Group f i s xs out := by
  refine ⟨?_, Group.exact⟩
  induction xs generalizing i s with
  | nil =>
    rw [run]
    split
    · rintro h
      cases h
      exact .done (evaluate_iff.mp (by assumption))
    · rintro h
      cases h
      exact .final (evaluate_iff.mp (by assumption))
    · simp
  | cons x xs ih =>
    rw [run]
    split
    · intro h
      exact .next (evaluate_iff.mp (by assumption)) (ih h)
    · intro h
      cases h
      exact .stop (evaluate_iff.mp (by assumption))
    · simp

theorem Group.unique (a : Group f i s xs x) (b : Group f i s xs y) : x = y :=
  Option.some.inj (a.exact.symm.trans b.exact)

theorem Group.progress (h : Group f i s xs out) :
    match out with
    | .stepError n _ => i ≤ n ∧ n < i + xs.length
    | .finalError n _ | .value n _ => n = i + xs.length := by
  induction h with
  | done | final => rfl
  | stop => simp
  | @next _ _ _ _ y _ _ _ ih =>
    cases y <;> simp_all <;> omega

/-- An arithmetic error in the transition depends only on the prefix
through its failing call. In particular, a later reset never erases it. -/
theorem Group.first_error (h : Group f i s xs (.stepError n e)) (suffix : List (Option Int)) :
    Group f i s (xs.take (n + 1 - i) ++ suffix) (.stepError n e) := by
  induction xs generalizing i s with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | stop first =>
      rw [show n + 1 - n = 1 by omega]
      exact .stop first
    | next first rest =>
      have progress : i + 1 ≤ n ∧ n < i + 1 + xs.length := rest.progress
      rw [show n + 1 - i = (n + 1 - (i+1)) + 1 by omega]
      exact .next first (ih rest)


/-- A NULL input clears the state. The next call observes the typed
NULL row, independent of the preceding total and count. -/
theorem null_reset (plan : f.transition = .state ty (.transition a b))
    (first : (s.getD f.empty).lookup a = some (.number u))
    (second : (s.getD f.empty).lookup b = some (.number v)) :
    run f i s (none :: xs) = run f (i+1) none xs := by
  have step : Execution f.transition (s.getD f.empty) none (.ok (.state none)) := by
    rw [plan]
    exact .transition first second
  simp [run,step.exact]

private def initial? (opts : List DefinitionOption) : Option Json := do
  let some option := opts.find? (·.name == "initcond") | return .null
  let some (.string s) := option.value | none
  guard (s.startsWith "(" && s.endsWith ")")
  let inside := ((s.drop 1).dropEnd 1).toString
  return .arr ((inside.splitOn ",").map Json.str).toArray

private def references (opts : List DefinitionOption) (key target : Name) : Bool :=
  opts.any fun opt => opt.name == key &&
    (opt.value == some (.name [target]) || opt.value == some (.name ["public",target]))

/-- Read a regular, single-input aggregate declaration. In particular,
there is no moving state, extra final argument or ordered-set dispatch. -/
private def declaration? (source : String) (step state finish : Name) : Option (Name × Json) := do
  let .callableDefinition (.aggregate _ path (.arguments [arg] none) opts) ←
      (Advanced.parse source).toOption | none
  let name ← path.getLast?
  guard (path == [name] || path == ["public",name])
  let ⟨none,.unspecified,.named ⟨⟨t,[]⟩,false,false,[]⟩⟩ := arg | none
  guard (t == .int || t == .named none "int4" || t == .named (some "pg_catalog") "int4")
  guard (opts.all (fun o => ["sfunc","stype","finalfunc","initcond"].contains o.name) &&
    (opts.map (·.name)).eraseDups.length == opts.length &&
    references opts "sfunc" step && references opts "stype" state &&
    references opts "finalfunc" finish)
  return (name,← initial? opts)


structure Binding where
  aggregate : Name
  transition : Routine
  finish : Routine
  step : CompositeTransfer.Projection transition
  last : CompositeTransfer.Projection finish
  empty : Row
  initial : Option Row
  values : List (Option Int)

def Binding.functions (b : Binding) : Functions := ⟨b.step.plan,b.last.plan,b.empty⟩

/-- Use the same typed row decoder as individual calls, including integer
width checks, initial NUMERIC typmod coercion and nullable attributes in physical order. -/
private def decode? (catalog : Catalog) (r : Routine) (p : Plan) (arg : Json) : Option Row := do
  let d := Json.mkObj [("routineInvocationArguments",.arr #[arg])]
  let (row,none) ← inputsBy? initialCell? catalog r p d | none
  return row

private def matchPair? (catalog : Catalog) (step last : Routine)
    (p : CompositeTransfer.Projection step) (q : CompositeTransfer.Projection last) (command : String)
    (values : List (Option Int)) : Option Binding := do
  let .state t (.transition a b) := p.plan | none
  let .state u (.finish total count) := q.plan | none
  guard (t == u && total == a && count.all (· == b))
  let empty ← decode? catalog last q.plan .null
  -- Resolve both transition fields even when this group has no inputs.
  guard ((evaluate p.plan empty none).isSome && (evaluate q.plan empty none).isSome)
  let (name,initial) ← declaration? command step.name t last.name
  let start ← decode? catalog last q.plan initial
  return ⟨name,step,last,p,q,empty,if initial == .null then none else some start,values⟩

/-- The submitted routine can occupy either position. The supplied body at
the other position must actually project to the complementary operation.
A name, a precomputed value or a caller-supplied plan is insufficient. -/
def bind? (catalog : Catalog) {r : Routine} (p : CompositeTransfer.Projection r) (doc : Json) : Option Binding := do
  let [ty] := catalog | none
  guard (ty.schema == some "public" && ty.exposeUnqualified)
  let root ← doc.getObj?.toOption
  let input ← root.get? "plpgsqlAggregateInput"
  guard (doc == Json.mkObj [("tables",.arr #[]),("plpgsqlAggregateInput",input)])
  let fields ← input.getObj?.toOption
  guard (fields.toList.all fun (k,_) => ["state","command","values","transition","final"].contains k)
  let _ ← fields.get? "state"
  let command ← (input.getObjValAs? String "command").toOption
  let args := (← (input.getObjVal? "values" >>= Json.getArr?).toOption).toList
  guard (args.length ≤ 4096)
  let values ← args.mapM ScalarCalls.int4?
  let isStep := p.plan matches .state _ (.transition ..)
  guard (!(fields.contains (if isStep then "transition" else "final")))
  let source ← (input.getObjValAs? String (if isStep then "final" else "transition")).toOption
  let .routine helper ← (Advanced.parse source).toOption | none
  let q ← project? helper
  if isStep then matchPair? catalog r helper p q command values
  else matchPair? catalog helper r q p command values

structure Call (catalog : Catalog) {r : Routine} (p : CompositeTransfer.Projection r) (doc : Json) where
  input : Binding
  bound : bind? catalog p doc = some input
  verdict : Verdict
  proof : Group input.functions 0 input.initial input.values verdict

def check? (catalog : Catalog) {r : Routine} (p : CompositeTransfer.Projection r) (doc : Json) :
    Option (Call catalog p doc) :=
  match h : bind? catalog p doc with
  | none => none
  | some b =>
    match steps : run b.functions 0 b.initial b.values with
    | none => none
    | some v => some ⟨b,h,v,run_iff.mp steps⟩

theorem Call.unique (a b : Call catalog p doc) : a.verdict = b.verdict := by
  obtain ⟨u,hu,x,hx⟩ := a
  obtain ⟨v,hv,y,hy⟩ := b
  obtain rfl := Option.some.inj (hu.symm.trans hv)
  exact hx.unique hy

theorem check_iff : (check? catalog p doc).isSome ↔ Nonempty (Call catalog p doc) := by
  constructor
  · intro ok
    exact ⟨(check? catalog p doc).get ok⟩
  · rintro ⟨⟨b,h,v,hv⟩⟩
    unfold check?
    split
    · simp_all
    · split
      · simp_all [hv.exact]
      · rfl

def Call.report (c : Call catalog p doc) : Json :=
  let b := c.input
  let common := [("aggregate",toJson b.aggregate),("type",toJson b.step.plan.target),("transition",toJson b.transition.name),
    ("final",toJson b.finish.name),("operation",toJson b.last.plan.label),
    ("inputCount",toJson b.values.length),("completed",toJson c.verdict.completed)]
  let detail := match c.verdict with
    | .stepError _ s => [("stage","transition"),("sqlstate",toJson s)]
    | .finalError _ s => [("stage","final"),("sqlstate",toJson s)]
    | .value _ n => [("stage","final"),("sqlstate","00000"),("result",toJson n)]
  Json.mkObj (common ++ detail)

def conditions := [
  "Both PL/pgSQL functions are installed in public with the indicated unique visible composite type, stock PostgreSQL 16 integer and NUMERIC operators and casts. NOTICE formatting succeeds.",
  "A serial aggregate calls the non-strict transition for each supplied int4 datum in order, starting from the supplied initial state or NULL. It then calls the supplied non-strict final function exactly once. Registration, input evaluation and planning are separate."]

end SQLean.PLpgSQL.AggregateCalls
