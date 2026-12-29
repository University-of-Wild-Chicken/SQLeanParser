import SQLean.RoutineContract.RangeProjection

/-! A WHERE condition over one installed polymorphic function is
checked against the FROM namespace after the target expressions, but
before the expanded target count and the first invocation. -/
namespace SQLean.RoutineContract.RangeFilters
open Advanced SelectContract RangeProjection
open Lean (Json toJson)

inductive Accepted (s : Source) (e : Term) : Prop where
  | boolean (typed : Typed s e col) (coerced : e.booleanInput col = true)

inductive Refused (s : Source) (e : Term) : String → Prop where
  | expression (failure : Failed s e code) : Refused s e code
  | input (typed : Typed s e col) (bad : e.booleanInput col = false) : Refused s e "42804"

theorem Refused.excludes (r : Refused s e code) : ¬ Accepted s e := by
  rintro ⟨typed,ok⟩
  cases r with
  | expression h => exact h.excludes typed
  | input t bad => rw [t.unique typed,ok] at bad; contradiction

theorem Refused.unique (r : Refused s e code) (p : Refused s e other) : code = other := by
  cases r with
  | expression h =>
    cases p with
    | expression q => exact h.unique q
    | input t _ => exact False.elim (h.excludes t)
  | input t _ =>
    cases p with
    | expression h => exact False.elim (h.excludes t)
    | input => rfl

inductive Verdict (s : Source) (e : Term) where
  | yes (ok : Accepted s e)
  | no (code : String) (failure : Refused s e code)

def decide? (s : Source) (e : Term) : Option (Verdict s e) := do
  match ← infer? s e with
  | .no code fail => return .no code (.expression fail)
  | .yes col typed =>
    if h : e.booleanInput col then return .yes (.boolean typed h)
    else return .no _ (.input typed (Bool.eq_false_iff.mpr h))

/-- A Boolean can be true, false or SQL NULL. A present row can
contain both null and non-null fields. In that case neither row null
test succeeds, yet the row is distinct from an undecorated NULL.
For a non-Boolean scalar only the null bit matters. -/
inductive Datum where
  | scalar (truth : Option Bool)
  | row (allNull allPresent : Bool)
  deriving DecidableEq

abbrev Env := Option Name → Name → Datum

def Datum.truth : Datum → Option Bool
  | .scalar v => v
  | .row .. => none

def test (op : Test) (x : Datum) : Option Bool :=
  match op with
  | .truth b neg => some ((x.truth == b) != neg)
  | .negate => x.truth.map (!·)
  | .distinct _ neg => some ((x != .scalar none) != neg)
  | .nullTest neg => some (match x with
      | .scalar v => v.isNone != neg
      | .row n p => if neg then p else n)

/-- The absorbing value is TRUE for OR and FALSE for AND. -/
def combine (disj : Bool) (x y : Option Bool) : Option Bool :=
  if x == some disj || y == some disj then some disj
  else if x.isNone || y.isNone then none
  else some (!disj)

def value (ρ : Env) : Term → Datum
  | .constant b => .scalar b
  | .reference q n => ρ q n
  | .unary op arg => .scalar (test op (value ρ arg))
  | .logical d l r => .scalar (combine d (value ρ l).truth (value ρ r).truth)

abbrev Fixed (t : Term) := {b : Option Bool // ∀ ρ, value ρ t = .scalar b}

/-- Fold only constants and absorbing arguments after expression
binding. A missing field cannot be hidden by FALSE AND or TRUE OR. -/
def fold? : (t : Term) → Option (Fixed t)
  | .constant b => some ⟨b,fun _ => rfl⟩
  | .reference .. => none
  | .unary op arg => do
    let ⟨b,h⟩ ← fold? arg
    return ⟨test op (.scalar b),fun ρ => by rw [value,h ρ]⟩
  | .logical d l r =>
    match fold? l,fold? r with
    | some ⟨a,h⟩,some ⟨b,k⟩ =>
      some ⟨combine d a b,fun ρ => by rw [value,h ρ,k ρ]; rfl⟩
    | some ⟨a,h⟩,none =>
      if e : a = some d then
        some ⟨some d,fun ρ => by simp [value,h ρ,e,Datum.truth,combine]⟩
      else none
    | none,some ⟨a,h⟩ =>
      if e : a = some d then
        some ⟨some d,fun ρ => by simp [value,h ρ,e,Datum.truth,combine]⟩
      else none
    | none,none => none

def kept (t : Term) (ρ : Env) := value ρ t == .scalar (some true)

private def closedFalse (t : Term) := (fold? t).any (fun f => f.val != some true)

/-- A top-level conjunct can be incapable of passing a row without
being constant. NULL AND x evaluates to NULL or FALSE, so it blocks
the scan. It cannot generally be replaced by FALSE under NOT. -/
def blocks : Term → Bool
  | .logical false l r => blocks l || blocks r
  | t => closedFalse t

private theorem closed_rejects (h : closedFalse t = true) (ρ : Env) : kept t ρ = false := by
  unfold closedFalse at h
  cases eq : fold? t with
  | none => simp [eq] at h
  | some f =>
    simp [eq] at h
    simp [kept,f.property ρ,h]

private theorem not_true (a b : Datum) (h : a ≠ .scalar (some true) ∨ b ≠ .scalar (some true)) :
    combine false a.truth b.truth ≠ some true := by
  cases a with
  | row => simp [combine,Datum.truth]
  | scalar a =>
    cases a with
    | none => simp [combine,Datum.truth]
    | some a =>
      cases a
      · simp [combine,Datum.truth]
      · cases b with
        | row => simp [combine,Datum.truth]
        | scalar b =>
          cases b with
          | none => simp [combine,Datum.truth]
          | some b => cases b <;> simp_all [combine,Datum.truth]

theorem blocked (h : blocks t = true) (ρ : Env) : kept t ρ = false := by
  induction t with
  | logical d l r il ir =>
    cases d with
    | true => exact closed_rejects h ρ
    | false =>
      simp only [blocks,Bool.or_eq_true] at h
      simp only [kept,value,beq_eq_false_iff_ne,ne_eq,Datum.scalar.injEq]
      apply not_true
      rcases h with hx|hx
      · left; simpa [kept] using il hx
      · right; simpa [kept] using ir hx
  | _ => exact closed_rejects h ρ

def condition? (tree : Advanced.Statement) : Option Advanced.Expr := do
  let .select s := (← NamedArguments.rangeQuery? tree).body | none
  s.whereClause

/-- The same namespace is used on both sides. Target aliases do not
extend the namespace seen by WHERE. -/
structure Certificate (tree : Advanced.Statement) (visible : Option Source) where
  projection : RangeProjection.Certificate tree visible
  projected : ∃ cols, Projects projection.scope projection.items cols
  expr : Advanced.Expr
  written : condition? tree = some expr
  term : Parsed expr
  parsed : readTerm? expr = some term
  result : Verdict projection.scope term.val

def check? (p : RangeProjection.Certificate tree visible) : Option (Certificate tree visible) := do
  let .bound cols proof := p.result | none
  let some ⟨expr,written⟩ := (condition? tree).attach | none
  let some ⟨t,parsed⟩ := (readTerm? expr).attach | none
  return ⟨p,⟨cols,proof⟩,expr,written,t,parsed,← decide? p.scope t.val⟩

private def term? (tree : Advanced.Statement) : Option Term := do
  return (← readTerm? (← condition? tree)).val

private theorem Certificate.read (f : Certificate tree visible) : term? tree = some f.term.val := by
  simp [term?,f.written,f.parsed]

theorem Certificate.aligned (f g : Certificate tree visible) :
    f.projection.scope = g.projection.scope ∧ f.term.val = g.term.val :=
  ⟨Option.some.inj (f.projection.seen.symm.trans g.projection.seen),
   Option.some.inj (f.read.symm.trans g.read)⟩

def Certificate.issue (f : Certificate tree visible) : Option Diagnostic :=
  match f.result with
  | .yes _ => none
  | .no code _ => some ⟨"postgresql." ++ code,if code == "42804" then
      "A function range WHERE condition must be Boolean" else "Unresolved function range WHERE condition"⟩

theorem Certificate.correct (f : Certificate tree visible) :
    f.issue = none ↔ Accepted f.projection.scope f.term.val := by
  unfold issue
  cases f.result with
  | yes ok => exact iff_of_true rfl ok
  | no _ fail => exact iff_of_false (by simp) fail.excludes

theorem Certificate.agree (f g : Certificate tree visible) : f.issue = none ↔ g.issue = none := by
  rw [f.correct,g.correct,(f.aligned g).1,(f.aligned g).2]

theorem Certificate.noTargetError (f : Certificate tree visible) :
    ¬ Refutation f.projection.scope f.projection.items i code := by
  obtain ⟨_,h⟩ := f.projected
  exact fun bad => bad.excludes h

/-- A volatile scalar SQL function can still be expanded during
planning. Suppression requires a non-immutable PL/pgSQL function,
or a volatile SQL function returning a set or anonymous RECORD.
These cases avoid both constant evaluation and SQL inlining. -/
def canPrune (r : Routine) : Bool :=
  (functionBehavior r).toOption.any fun b =>
    if r.body matches .plpgsql _ then b.volatility != .immutable
    else b.volatility == .volatile &&
      (anonymousSqlRecord r || (effectiveResult r matches .setOf _))

/-- A compound row-dependent expression need not force entry. If the
body succeeds, the result is valid either way. A failure remains open
unless the call is strictly demanded or demonstrably pruned. -/
inductive Action where
  | scan | skip | conditional
  deriving BEq,DecidableEq

def action (r : Routine) (e : Term) : Action :=
  if blocks e then
    if canPrune r then .skip else .conditional
  else if (fold? e).isSome then .scan
  else match e with
    | .reference .. | .unary _ (.reference ..) => .scan
    | _ => .conditional

theorem skip_iff : action r t = .skip ↔ blocks t = true ∧ canPrune r = true := by
  unfold action
  split <;> rename_i h
  · simp [h]
  · simp [h]
    intro bad
    split at bad <;> first | contradiction | split at bad <;> contradiction

theorem skip_empty (h : action r t = .skip) (rows : List Env) :
    rows.filter (kept t) = [] := by
  induction rows with
  | nil => rfl
  | cons x _ ih => simp [blocked (skip_iff.mp h).1 x,ih]

def Certificate.action (f : Certificate tree visible) (r : Routine) : Action :=
  RangeFilters.action r f.term.val

def Certificate.report (f : Certificate tree visible) (r : Routine) : Json :=
  match f.result with
  | .no code _ => Json.mkObj [("sqlstate",toJson code)]
  | .yes _ =>
    let mode := match f.action r with
      | .scan => "scan"
      | .skip => "empty"
      | .conditional => "conditional"
    Json.mkObj [("type",toJson "boolean"),("plan",toJson mode)]

end SQLean.RoutineContract.RangeFilters
