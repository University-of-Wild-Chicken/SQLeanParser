import SQLean.SequenceContract.Json

/-! PL/pgSQL integer loops that emit the current index paired with a stock
nextval. The visible physical last_value/is_called pair determines the
next call for cache size one, without a competing backend. A failure
preserves prior sequence advances, even when the statement returns no rows. -/
namespace SQLean.PLpgSQL.RowSequence
open SequenceContract
open Lean (Json toJson)

def next? (p : Parameters) : Option Int :=
  if !p.called then some p.last
  else
    let n := p.last + p.increment
    if n > p.max then if p.cycle then some p.min else none
    else if n < p.min then if p.cycle then some p.max else none
    else some n

def save (p : Parameters) (v : Int) : Parameters := {p with last := v, called := true}

theorem first (p : Parameters) (h : p.called = false) :
    next? p = some p.last := by simp [next?, h]

theorem inBounds {p : Parameters} (h : p.legal = true) (step : next? p = some v) :
    p.min ≤ v ∧ v ≤ p.max := by
  simp only [Parameters.legal, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [next?] at step
  repeat' split at step
  all_goals simp at step
  all_goals omega

theorem legal_after {p : Parameters} (h : p.legal = true) (step : next? p = some v) :
    (save p v).legal = true := by
  have bounds := inBounds h step
  simp only [Parameters.legal, save, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.1,decide_eq_true bounds.1⟩,decide_eq_true bounds.2⟩,h.1.2⟩,h.2⟩

structure Trace where
  after : Parameters
  values : List Int
  exhausted : Bool
  deriving Repr, BEq

def cons (v : Int) (t : Trace) : Trace := {t with values := v :: t.values}

def take : Nat → Parameters → Trace
  | 0, p => ⟨p,[],false⟩
  | n+1, p =>
    match next? p with
    | none => ⟨p,[],true⟩
    | some v => cons v (take n (save p v))

inductive Calls : Nat → Parameters → Trace → Prop where
  | nil : Calls 0 p ⟨p,[],false⟩
  | stop (limit : next? p = none) : Calls (n+1) p ⟨p,[],true⟩
  | more (step : next? p = some v) (rest : Calls n (save p v) t) :
      Calls (n+1) p (cons v t)

theorem takes_iff {p : Parameters} {n : Nat} {t : Trace} :
    Calls n p t ↔ take n p = t := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | stop limit => simp [take,limit]
    | more step _ ih => simp [take,step,ih]
  · rintro rfl
    induction n generalizing p with
    | zero => exact .nil
    | succ n ih =>
      cases step : next? p with
      | none => simpa [take,step] using (Calls.stop (n := n) step)
      | some v => simpa [take,step] using (Calls.more step (ih (p := save p v)))

theorem Calls.length {n : Nat} {p : Parameters} {t : Trace} (h : Calls n p t) :
    if t.exhausted then t.values.length < n else t.values.length = n := by
  induction h with
  | nil => rfl
  | stop => simp
  | more _ _ ih =>
    simp only [cons,List.length_cons]
    split at ih <;> rename_i h <;> simp [h,ih]

theorem Calls.preserves {n : Nat} {p : Parameters} {t : Trace} (h : Calls n p t) :
    p.legal = true → t.after.legal = true := by
  induction h with
  | nil | stop => exact id
  | more step _ ih => exact fun valid => ih (legal_after valid step)

/-- Even when the loop terminates with a sequence limit error, the state
records the last successful value. If no nextval succeeded it is unchanged. -/
theorem Calls.final_state {n : Nat} {p : Parameters} {t : Trace} (h : Calls n p t) :
    t.after = (t.values.reverse.head?.map (save p)).getD p := by
  induction h with
  | nil | stop => rfl
  | @more p v n t step rest ih =>
    simp only [cons,List.reverse_cons]
    rw [ih]
    cases t.values.reverse <;> rfl

def inputs? (name : String) (src : Json) : Option Parameters := do
  let p : Parameters ← (src.getObjValAs? Parameters "params").toOption
  guard (p.legal && p.cache == 1 && src == Json.mkObj [("sequence",toJson name),("params",toJson p)])
  return p

def Trace.report (t : Trace) : Json :=
  Json.mkObj [("nextval",toJson t.values),("last",toJson t.after.last),("called",toJson t.after.called)]

end SQLean.PLpgSQL.RowSequence
