import SQLean.RoutineContract.RangeFilters

/-! OFFSET and LIMIT/FETCH over one installed function in FROM.
Resolve row names before rejecting same-level variables. Assignment
casts to int8 can fail after the target width check, and a negative
bound fails before the executor requests the first row. -/
namespace SQLean.RoutineContract.RangePagination
open Advanced SelectContract RangeProjection
open Lean (Json toJson)

/-- Round NUMERIC to the nearest integer with halves away from zero.
The token reader supplies exact power-of-ten denominators. -/
def roundInt (n : Int) (d : Nat) : Int :=
  let magnitude := Int.ofNat ((2 * n.natAbs + d) / (2 * d))
  if n < 0 then -magnitude else magnitude

theorem integral (n : Int) : roundInt n 1 = n := by
  unfold roundInt
  dsimp
  split <;> omega

/-- The magnitude lies within half a unit of the input magnitude.
Only the larger integer is allowed at an exact midpoint. -/
theorem nearest (n : Int) (d : Nat) (positive : 0 < d) :
    let scaled := 2 * d * (roundInt n d).natAbs
    scaled ≤ 2 * n.natAbs + d ∧ 2 * n.natAbs < scaled + d := by
  have lo := Nat.mul_div_le (2 * n.natAbs + d) (2 * d)
  have hi := Nat.lt_mul_div_succ (2 * n.natAbs + d) (show 0 < 2 * d by omega)
  rw [Nat.mul_add,Nat.mul_one] at hi
  have magnitude : (roundInt n d).natAbs = (2 * n.natAbs + d) / (2 * d) := by
    unfold roundInt
    dsimp only
    split
    · rw [Int.natAbs_neg]; rfl
    · rfl
  dsimp only
  rw [magnitude]
  exact ⟨lo,by omega⟩

inductive Operand where
  | constant (value : Option Int)
  | expression (term : Term)
  | nullTies

private def read? : Option Advanced.Expr → Option Operand
  | none | some .null => some (.constant none)
  | some e => do
    if let some (n,d) := NamedArguments.pageNumber? e then
      guard (0 < d)
      return .constant (some (roundInt n d))
    return .expression (← readTerm? e).val

/-- Assignment coercion precedes the local-variable check. The only
numeric nonconstants in the admitted language are row references. -/
def rejection? : ScalarType → Option String
  | .smallInt | .int32 | .int64 | .numeric _ | .real | .doublePrecision => some "42P10"
  | .catalogAtom a => do
    guard (a == .anonymousRecord || (ScalarType.catalogAtom a).rangeSubtype?.isSome ||
      (ScalarType.catalogAtom a).singleRange?.isSome)
    return "42804"
  | _ => some "42804"

inductive Denied (s : Source) : Operand → String → Prop where
  | nullTies : Denied s .nullTies "2201W"
  | name (bad : Failed s t code) : Denied s (.expression t) code
  | typed (ok : Typed s t c) (reason : rejection? c.type.base.unmodified = some code) :
      Denied s (.expression t) code

theorem Denied.unique (a : Denied s e code) (b : Denied s e other) : code = other := by
  cases a with
  | nullTies => cases b; rfl
  | name bad =>
    cases b with
    | name next => exact bad.unique next
    | typed ok _ => exact False.elim (bad.excludes ok)
  | typed ok reason =>
    cases b with
    | name bad => exact False.elim (bad.excludes ok)
    | typed next why =>
      cases ok.unique next
      exact Option.some.inj (reason.symm.trans why)

private def deny? (s : Source) (t : Term) :
    Option {code : String // Denied s (.expression t) code} := do
  match ← RangeProjection.infer? s t with
  | .no code bad => return ⟨code,.name bad⟩
  | .yes c ok =>
    let some ⟨code,h⟩ := (rejection? c.type.base.unmodified).attach | none
    return ⟨code,.typed ok h⟩

structure Request where
  offset : Operand
  count : Operand
  ties : Bool
  offsetFirst : Bool

def needed (tree : Advanced.Statement) : Bool :=
  (NamedArguments.rangeQuery? tree).any fun q => q.limit.isSome || q.offset.isSome

def written? (tree : Advanced.Statement) : Option Request := do
  let q ← NamedArguments.rangeQuery? tree
  guard (q.limit.isSome || q.offset.isSome)
  let ties := tree matches .query {body := .fetchWithTies _,..}
  -- A bare NULL in FETCH WITH TIES is rejected in transformLimitClause,
  -- before checking target width or evaluating any bound.
  let count ← if ties && q.limit == some .null then pure Operand.nullTies else read? q.limit
  return ⟨← read? q.offset,count,ties,q.offsetFirst⟩

inductive Stage where
  | binding | coercion | execution
  deriving BEq, DecidableEq

structure Failure where
  stage : Stage
  offset : Bool
  code : String
  deriving BEq, DecidableEq

def inRange (i : Int) : Bool := NamedArguments.Literal.fits i .int64

def checkValues (offset count : Int) : Option Failure :=
  if !inRange offset then some ⟨.coercion,true,"22003"⟩
  else if !inRange count then some ⟨.coercion,false,"22003"⟩
  else if offset < 0 then some ⟨.execution,true,"2201X"⟩
  else if count < 0 then some ⟨.execution,false,"2201W"⟩
  else none

def Admissible (n : Int) : Prop := 0 ≤ n ∧ n ≤ 9223372036854775807

theorem checkValues_iff (offset count : Int) :
    checkValues offset count = none ↔ Admissible offset ∧ Admissible count := by
  unfold checkValues Admissible
  split <;> repeat' split
  all_goals simp [inRange,NamedArguments.Literal.fits] at * <;> omega

/-- Unlike written clause order, binding always visits OFFSET first. -/
inductive Result (s : Source) : Operand → Operand → Type where
  | badOffset (code : String) (error : Denied s offset code) : Result s offset count
  | badCount (code : String) (error : Denied s count code) : Result s (.constant x) count
  | values (x y : Option Int) : Result s (.constant x) (.constant y)

def decide? (s : Source) : (o l : Operand) → Option (Result s o l)
  | .nullTies, _ => some (.badOffset _ .nullTies)
  | .constant _, .nullTies => some (.badCount _ .nullTies)
  | .expression t, _ => do
    let ⟨code,h⟩ ← deny? s t
    return .badOffset code h
  | .constant _, .expression t => do
    let ⟨code,h⟩ ← deny? s t
    return .badCount code h
  | .constant x, .constant y => some (.values x y)

def Result.failure : Result s o l → Option Failure
  | .badOffset code _ => some ⟨.binding,true,code⟩
  | .badCount code _ => some ⟨.binding,false,code⟩
  | .values x y => checkValues (x.getD 0) (y.getD 0)

theorem Result.agree (a b : Result s o l) : a.failure = b.failure := by
  cases a with
  | badOffset _ bad =>
    cases b with
    | badOffset _ b => simp [failure,bad.unique b]
    | badCount | values => cases bad
  | badCount _ bad =>
    cases b with
    | badOffset _ b => cases b
    | badCount _ b => simp [failure,bad.unique b]
    | values => cases bad
  | values =>
    cases b with
    | badOffset _ b | badCount _ b => cases b
    | values => rfl

/-- A bound must be absent, NULL or a nonnegative int8 after rounding.
NULL uses the zero offset or no count restriction respectively. -/
def Allowed (o : Operand) : Prop :=
  ∃ v, o = .constant v ∧ Admissible (v.getD 0)

theorem Result.correct (a : Result s o l) : a.failure = none ↔ Allowed o ∧ Allowed l := by
  cases a with
  | badOffset _ bad | badCount _ bad => cases bad <;> simp [failure,Allowed]
  | values => simp [failure,checkValues_iff,Allowed]

def Result.zero : Result s o l → Bool
  | .values _ y => y == some 0
  | _ => false

/-- Strict SQL set-returning functions are ineligible for function
range inlining. A set result also rules out scalar constant folding. -/
def canPrune (r : Routine) : Bool :=
  RangeFilters.canPrune r || (r.body.sql?.isSome && (effectiveResult r matches .setOf _) &&
    (functionBehavior r).toOption.any (·.strict))

/-- This condition only concerns demand for rows. Inlining or immutable
evaluation can still force a function in the planner. -/
def Result.skip (a : Result s o l) (r : Routine) : Bool :=
  a.failure.isNone && a.zero && canPrune r

theorem Result.skip_iff (a : Result s o l) (r : Routine) :
    a.skip r = true ↔ Allowed o ∧ l = .constant (some 0) ∧ canPrune r = true := by
  cases a with
  | badOffset _ bad | badCount _ bad => cases bad <;> simp [skip,failure,Allowed]
  | values x y =>
    simp [skip,zero,failure,checkValues_iff,Allowed]
    by_cases h : y = some 0 <;> simp [h,Admissible]

/-- Filter an already ordered list. The caller supplies equality on
the ORDER BY tuple when WITH TIES is present. -/
def rows (offset : Nat) (count : Option Nat) (peers : Option (α → α → Bool))
    (input : List α) : List α :=
  let rest := input.drop offset
  match count with
  | none => rest
  | some n =>
    let picked := rest.take n
    match peers, picked.getLast? with
    | some eq, some last => picked ++ (rest.drop n).takeWhile (eq last)
    | _, _ => picked

theorem Result.skip_empty (a : Result s (.constant x) (.constant y))
    (pruned : a.skip r = true) (peers : Option (α → α → Bool)) (input : List α) :
    rows (x.getD 0).toNat (y.map Int.toNat) peers input = [] := by
  have z := Operand.constant.inj ((a.skip_iff r).mp pruned).2.1
  subst y
  cases peers <;> simp [rows]

structure Certificate (tree : Advanced.Statement) (visible : Option Source) where
  projection : RangeProjection.Certificate tree visible
  projected : ∃ cols, Projects projection.scope projection.items cols
  request : Request
  written : written? tree = some request
  result : Result projection.scope request.offset request.count

def check? (p : RangeProjection.Certificate tree visible) : Option (Certificate tree visible) := do
  let .bound cols ok := p.result | none
  let some ⟨q,h⟩ := (written? tree).attach | none
  return ⟨p,⟨cols,ok⟩,q,h,← decide? p.scope q.offset q.count⟩

private theorem sameResult {q r : Request} (a : Result s q.offset q.count) (b : Result t r.offset r.count)
    (scope : s = t) (written : q = r) : a.failure = b.failure := by
  subst t r
  exact a.agree b

theorem Certificate.agree (a b : Certificate tree visible) :
    a.result.failure = b.result.failure :=
  sameResult a.result b.result (Option.some.inj (a.projection.seen.symm.trans b.projection.seen))
    (Option.some.inj (a.written.symm.trans b.written))

def Certificate.binding (c : Certificate tree visible) : Bool :=
  c.result.failure.any (·.stage == .binding)

def Certificate.issue (c : Certificate tree visible) : Option Diagnostic :=
  c.result.failure.map fun f =>
    let clause := if f.offset then "OFFSET" else "LIMIT/FETCH"
    ⟨"postgresql." ++ f.code,clause ++ match f.stage with
      | .binding => if f.code == "2201W" then " WITH TIES requires a non-null count"
        else " requires a bigint expression without local variables"
      | .coercion => " is outside the bigint range"
      | .execution => " cannot be negative"⟩

private def Result.bounds : Result s o l → List (String × Json)
  | .values x y => [("offset",toJson (x.getD 0)),("limit",toJson y)]
  | _ => []

def Certificate.report (c : Certificate tree visible) (r : Routine) : Json :=
  let base := [("withTies",toJson c.request.ties),("offsetFirst",toJson c.request.offsetFirst)]
  if let some f := c.result.failure then
    let stage := match f.stage with
      | .binding => "binding"
      | .coercion => "coercion"
      | .execution => "execution"
    Json.mkObj (base ++ [("stage",toJson stage),("sqlstate",toJson f.code),
      ("clause",toJson (if f.offset then "offset" else "limit"))])
  else
    let plan := if c.result.skip r then "empty" else if c.result.zero then "conditional" else "scan"
    Json.mkObj (base ++ [("stage",toJson "bound"),("plan",toJson plan)] ++ c.result.bounds)

end SQLean.RoutineContract.RangePagination
