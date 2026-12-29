import SQLean.RoutineContract.RangeOrder

/-! DISTINCT ON for an installed polymorphic function in FROM.
ORDER BY resolves first. DISTINCT ON assigns references to target
entries, including hidden expressions shared between both lists. -/
namespace SQLean.RoutineContract.RangeDistinctOn
open Advanced SelectContract RangeProjection RangeOrder
open Lean (Json toJson)

/-- SQL92 output references in ORDER BY can coerce bare NULL targets
before DISTINCT ON sees them. Assigning a DISTINCT ON reference does
not itself coerce that expression during the lookup pass. -/
def history (ks : List Key) : History := ks.foldl (fun seen k => k.advance seen) []

inductive Selects (c : Context) (seen : History) : List Advanced.Expr → List Key → Prop where
  | nil : Selects c seen [] []
  | cons (head : Bound c seen e k) (tail : Selects c seen es ks) :
      Selects c seen (e :: es) (k :: ks)

theorem Selects.unique (a : Selects c seen es ks) (b : Selects c seen es ys) :
    ks = ys := by
  induction a generalizing ys with
  | nil => cases b; rfl
  | cons head _ ih =>
    cases b with
    | cons other rest =>
      cases head.found.unique other.found
      rw [ih rest]

inductive Invalid (c : Context) (seen : History) : List Advanced.Expr → Nat → String → Prop where
  | here (bad : Denied c seen e code) : Invalid c seen (e :: es) 0 code
  | later (head : Bound c seen e k) (tail : Invalid c seen es i code) :
      Invalid c seen (e :: es) (i+1) code

theorem Invalid.excludes (bad : Invalid c seen es i code) : ¬ Selects c seen es ks := by
  intro ok
  induction bad generalizing ks with
  | here err => cases ok with | cons h _ => exact err.excludes h.found
  | later _ _ ih => cases ok with | cons _ rest => exact ih rest

theorem Invalid.first (a : Invalid c seen es i code) (b : Invalid c seen es j other) :
    i = j ∧ code = other := by
  induction a generalizing j with
  | here bad =>
    cases b with
    | here d => exact ⟨rfl,bad.unique d⟩
    | later h _ => exact False.elim (bad.excludes h.found)
  | later head _ ih =>
    cases b with
    | here bad => exact False.elim (bad.excludes head.found)
    | later _ rest => exact ⟨congrArg Nat.succ (ih rest).1,(ih rest).2⟩

inductive Binding (c : Context) (seen : History) (es : List Advanced.Expr) where
  | ok (ks : List Key) (proof : Selects c seen es ks)
  | error (i : Nat) (code : String) (proof : Invalid c seen es i code)

def bindOn? (c : Context) (seen : History) : (es : List Advanced.Expr) → Option (Binding c seen es)
  | [] => some (.ok [] .nil)
  | e :: es => do
    match ← RangeOrder.decide? c seen e with
    | .no code bad => return .error 0 code (.here bad)
    | .yes k head =>
      match ← bindOn? c seen es with
      | .ok ks ok => return .ok (k :: ks) (.cons head ok)
      | .error i code bad => return .error (i+1) code (.later head bad)

/-- After repeated ORDER BY references are removed, an ORDER BY
prefix may stop before consuming every requested DISTINCT ON key.
If another sort key occurs, every DISTINCT ON key must have already
appeared. Repeated references within DISTINCT ON count only once. -/
inductive Initial : List Nat → List Nat → Prop where
  | complete : Initial [] sorted
  | short : Initial wanted []
  | matchKey (inList : i ∈ wanted) (rest : Initial (wanted.filter (· != i)) sorted) :
      Initial wanted (i :: sorted)

def matchesOrder (wanted : List Nat) : List Nat → Bool
  | [] => true
  | i :: sorted => wanted.isEmpty ||
      (wanted.contains i && matchesOrder (wanted.filter (· != i)) sorted)

theorem matchesOrder_iff (wanted sorted : List Nat) :
    matchesOrder wanted sorted = true ↔ Initial wanted sorted := by
  induction sorted generalizing wanted with
  | nil => exact iff_of_true rfl .short
  | cons i sorted ih =>
    simp only [matchesOrder, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true,
      List.contains_iff_mem, ih]
    constructor
    · rintro (rfl | ⟨h,t⟩)
      · exact .complete
      · exact .matchKey h t
    · intro h
      cases h with
      | complete => exact Or.inl rfl
      | matchKey found rest => exact Or.inr ⟨found,rest⟩

theorem Initial.noGap (h : Initial wanted (i :: sorted)) (missing : i ∉ wanted) :
    wanted = [] := by
  cases h with
  | complete => rfl
  | matchKey found _ => exact False.elim (missing found)

/-- Hidden targets follow the visible targets, in order of first
occurrence in ORDER BY followed by DISTINCT ON. Explicit positions
and output labels retain their own target even if duplicated. The
SQL99 fallback chooses the first equal transformed expression. -/
def targets (c : Context) (sort onKeys : List Key) : List Origin :=
  c.origins ++ hiddenOrigins c (sort ++ onKeys)

theorem width (c : Context) (sort onKeys : List Key) :
    (targets c sort onKeys).length = c.output.length + hidden c (sort ++ onKeys) := by
  simp only [targets,List.length_append,c.aligned,hidden]

def ref (allTargets : List Origin) (k : Key) : Nat :=
  k.index.getD (allTargets.idxOf k.identity)

theorem ordinalRef (h : ResolvesKey c seen e k) (t : List Origin)
    (literal : sortSyntax e = .integer n) (positive : 0 < n)
    (atIndex : c.output[n.toNat - 1]? = some col) : ref t k = n.toNat - 1 := by
  simp only [ref, (h.ordinal literal positive atIndex).2.1, Option.getD_some]

/-- Every key used by a resolved certificate points inside the combined
target list. The same proof covers sort keys and DISTINCT ON keys. -/
theorem ref_in_bounds (h : ResolvesKey c seen e k) (member : k ∈ sort ++ onKeys)
    (known : uncertain (sort ++ onKeys) = 0) :
    ref (targets c sort onKeys) k < (targets c sort onKeys).length := by
  have pos := h.position
  unfold ref
  cases found : k.index with
  | some i =>
    rw [found] at pos
    simp only [Option.getD_some,width]
    exact Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)
  | none =>
    rw [found] at pos
    change k.site = .input at pos
    have safe := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp known) k member
    have id : k.identity ≠ .opaque := by
      intro eq
      exact safe (by rw [pos,eq]; rfl)
    simp only [Option.getD_none,List.idxOf_lt_length_iff,targets,List.mem_append]
    by_cases projected : k.identity ∈ c.origins
    · exact .inl projected
    · right
      rw [hiddenOrigins,List.mem_eraseDups,List.mem_filterMap]
      exact ⟨k,member,by simp [pos,id,projected]; rfl⟩

structure References where
  width : Nat
  sorted : List Nat
  wanted : List Nat

def references (c : Context) (sort onKeys : List Key) : References :=
  let t := targets c sort onKeys
  ⟨t.length,sort.map (ref t),onKeys.map (ref t)⟩

def References.sqlstate (r : References) : Option String :=
  if matchesOrder r.wanted r.sorted.eraseDups then
    if r.width ≤ 1664 then none else some "54011"
  else some "42P10"

theorem References.correct (r : References) :
    r.sqlstate = none ↔ Initial r.wanted r.sorted.eraseDups ∧ r.width ≤ 1664 := by
  unfold sqlstate
  by_cases h : matchesOrder r.wanted r.sorted.eraseDups = true
  · simp [h, (matchesOrder_iff _ _).mp h]
  · simp [h, ← matchesOrder_iff]

inductive Result (c : Context) (items : List Advanced.OrderBy) (es : List Advanced.Expr) where
  | badOrder (i : Nat) (code : String) (proof : Refused c [] items i code)
  | badKey (sort : List Key) (ordered : Orders c [] items sort)
      (i : Nat) (code : String) (proof : Invalid c (history sort) es i code)
  | resolved (sort onKeys : List Key) (ordered : Orders c [] items sort)
      (bound : Selects c (history sort) es onKeys) (known : uncertain (sort ++ onKeys) = 0)

def Result.sqlstate (r : Result c items es) : Option String :=
  match r with
  | .badOrder _ code _ | .badKey _ _ _ code _ => some code
  | .resolved sort onKeys .. => (references c sort onKeys).sqlstate

/-- The decision reflects the existence of a common binding of the
two lists satisfying the prefix condition and combined width limit. -/
theorem Result.correct (r : Result c items es) :
    r.sqlstate = none ↔ ∃ sort onKeys,
      Orders c [] items sort ∧ Selects c (history sort) es onKeys ∧
      Initial (references c sort onKeys).wanted (references c sort onKeys).sorted.eraseDups ∧
      c.output.length + hidden c (sort ++ onKeys) ≤ 1664 := by
  cases r with
  | badOrder i code bad =>
    refine iff_of_false (by simp [sqlstate]) ?_
    rintro ⟨_,_,ok,_⟩
    exact bad.excludes ok
  | badKey sort ord i code bad =>
    refine iff_of_false (by simp [sqlstate]) ?_
    rintro ⟨_,_,other,ok,_⟩
    cases ord.unique other
    exact bad.excludes ok
  | resolved sort onKeys ord ok _ =>
    rw [sqlstate,References.correct]
    have size : (references c sort onKeys).width = c.output.length + hidden c (sort ++ onKeys) :=
      width _ _ _
    rw [size]
    constructor
    · exact fun h => ⟨sort,onKeys,ord,ok,h⟩
    · rintro ⟨_,_,other,g,h⟩
      cases ord.unique other
      cases ok.unique g
      exact h

/-- Earlier phases have priority even if a later phase could also
reject. Any two certificates return exactly the same SQLSTATE. -/
theorem Result.agree (a b : Result c items es) : a.sqlstate = b.sqlstate := by
  cases a with
  | badOrder _ _ bad =>
    cases b with
    | badOrder _ _ other => simp [sqlstate,(bad.first other).2]
    | badKey _ ord _ _ _ | resolved _ _ ord _ _ => exact False.elim (bad.excludes ord)
  | badKey _ ord _ _ bad =>
    cases b with
    | badOrder _ _ other => exact False.elim (other.excludes ord)
    | badKey _ other _ _ next =>
      cases ord.unique other
      simp [sqlstate,(bad.first next).2]
    | resolved _ _ other keys _ =>
      cases ord.unique other
      exact False.elim (bad.excludes keys)
  | resolved _ _ ord keys _ =>
    cases b with
    | badOrder _ _ other => exact False.elim (other.excludes ord)
    | badKey _ other _ _ bad =>
      cases ord.unique other
      exact False.elim (bad.excludes keys)
    | resolved _ _ other next _ =>
      cases ord.unique other
      cases keys.unique next
      rfl

def checkLists? (c : Context) (items : List Advanced.OrderBy) (es : List Advanced.Expr) :
    Option (Result c items es) := do
  match ← RangeOrder.bind? c [] items with
  | .error i code bad => return .badOrder i code bad
  | .ok sort ord =>
    match ← bindOn? c (history sort) es with
    | .error i code bad => return .badKey sort ord i code bad
    | .ok onKeys ok =>
      if h : uncertain (sort ++ onKeys) = 0 then
        return .resolved sort onKeys ord ok h
      none

structure Certificate (tree : Advanced.Statement) (visible : Option Source) where
  projection : RangeProjection.Certificate tree visible
  cols : List OutputColumn
  proof : Projects projection.scope projection.items cols
  stock : (keys tree).all (·.direction.stock) = true
  nonempty : distinctKeys tree ≠ []
  result : Result (context tree proof) (keys tree) (distinctKeys tree)

def check? (p : RangeProjection.Certificate tree visible) : Option (Certificate tree visible) := do
  let .bound cols proof := p.result | none
  if written : distinctKeys tree ≠ [] then
    if h : (keys tree).all (·.direction.stock) then
      return ⟨p,cols,proof,h,written,← checkLists? (context tree proof) (keys tree) (distinctKeys tree)⟩
  none

private theorem sameResult (a : Result c items es) (b : Result d items es) (h : c = d) :
    a.sqlstate = b.sqlstate := by
  subst d
  exact a.agree b

theorem Certificate.agree (a b : Certificate tree visible) :
    a.result.sqlstate = b.result.sqlstate :=
  sameResult a.result b.result (RangeOrder.context_eq tree a.proof b.proof
    (Option.some.inj (a.projection.seen.symm.trans b.projection.seen))
    (Option.some.inj (a.projection.written.symm.trans b.projection.written)))

def Certificate.issue (cert : Certificate tree visible) : Option Diagnostic :=
  cert.result.sqlstate.map fun code => ⟨"postgresql." ++ code,match cert.result with
    | .badOrder .. => "Invalid function range ORDER BY key"
    | .badKey .. => "Invalid function range DISTINCT ON key"
    | .resolved .. => if code == "54011" then "Too many targets including hidden keys"
      else "DISTINCT ON expressions must match initial ORDER BY expressions"⟩

def Certificate.report (cert : Certificate tree visible) : Json :=
  let failed (stage : String) (i : Nat) (code : String) := Json.mkObj [
    ("stage",toJson stage),("keyIndex",toJson i),("sqlstate",toJson code)]
  match cert.result with
  | .badOrder i code _ => failed "order" i code
  | .badKey _ _ i code _ => failed "distinct" i code
  | .resolved sort onKeys .. =>
    let r := references (context tree cert.proof) sort onKeys
    let stage := match r.sqlstate with
      | none => "bound"
      | some "42P10" => "prefix"
      | _ => "width"
    Json.mkObj ([("stage",toJson stage),("width",toJson r.width),
      ("distinctTargets",toJson r.wanted),("orderTargets",toJson r.sorted)] ++
      r.sqlstate.toList.map fun code => ("sqlstate",toJson code))

end SQLean.RoutineContract.RangeDistinctOn
