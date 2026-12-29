import SQLean.PLpgSQL.InvocationFlow

/-! Operations on installed integer-array domain values. Empty arrays have
no dimensions. All other arrays in this profile have lower bound one and
one dimension. The scalar comparison operators are strict, whereas array
ordering, containment and search each have distinct rules for null cells. -/
namespace SQLean.PLpgSQL.DomainArrays
open Advanced
open InvocationFlow.Store (conjunction disjunction conjunction_spec disjunction_spec)

abbrev Cells := List (Option Int)
abbrev Datum := Option Cells

def position (needle : Option Int) (xs : Cells) : Option Int :=
  (xs.findIdx? (· == needle)).map (fun i => Int.ofNat i + 1)

theorem position_none (needle : Option Int) (xs : Cells) :
    position needle xs = none ↔ needle ∉ xs := by
  simp [position]
  exact ⟨fun h mem => h needle mem rfl, fun h _ mem e => h (e ▸ mem)⟩

/-- array_position uses IS NOT DISTINCT FROM, so a null needle does
find a null cell. Earlier equal cells take precedence over later ones. -/
theorem position_first (needle : Option Int) (xs ys : Cells) (h : needle ∉ xs) :
    position needle (xs ++ needle :: ys) = some (Int.ofNat xs.length + 1) := by
  have miss : xs.findIdx? (· == needle) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    intro x mem
    exact beq_eq_false_iff_ne.mpr (fun eq => h (eq ▸ mem))
  simp [position,List.findIdx?_cons,miss]

/-- The optional start index restricts the search, preserving original
one-based positions even when the requested start precedes the array. -/
def positionFrom (needle : Option Int) (start : Int) (xs : Cells) : Option Int :=
  let off := (start - 1).toNat
  (position needle (xs.drop off)).map (· + Int.ofNat off)

theorem position_from_first (needle : Option Int) (xs ys zs : Cells)
    (start : Int) (atStart : (start - 1).toNat = xs.length) (miss : needle ∉ ys) :
    positionFrom needle start (xs ++ (ys ++ needle :: zs)) =
      some (Int.ofNat (xs.length + ys.length) + 1) := by
  simp [positionFrom,atStart,position_first needle ys zs miss]
  omega

def positions (needle : Option Int) (xs : Cells) : Cells :=
  xs.zipIdx.filterMap fun (cell,i) => if needle == cell then some (some (Int.ofNat i + 1)) else none

theorem positions_iff (needle : Option Int) (xs : Cells) (i : Nat) :
    some (Int.ofNat i + 1) ∈ positions needle xs ↔ xs[i]? = some needle := by
  simp only [positions,List.mem_filterMap,Prod.exists]
  constructor
  · rintro ⟨x,j,mem,eq⟩
    split at eq
    · have : j = i := by simp at eq; omega
      simp_all [List.mk_mem_zipIdx_iff_getElem?]
    · contradiction
  · intro h
    exact ⟨needle,i,List.mk_mem_zipIdx_iff_getElem?.mpr h,by simp⟩

/-- A null is never a witness for overlap or containment. Multiplicities
do not matter. In particular a null element prevents self-containment. -/
def matchesCell (xs : Cells) : Option Int → Bool
  | none => false
  | some x => xs.contains (some x)

theorem contains_iff (xs ys : Cells) :
    ys.all (matchesCell xs) = true ↔ none ∉ ys ∧ ∀ i, some i ∈ ys → some i ∈ xs := by
  rw [List.all_eq_true]
  constructor
  · intro h
    refine ⟨fun mem => ?_, fun i mem => ?_⟩
    · simpa [matchesCell] using h none mem
    · simpa [matchesCell] using h (some i) mem
  · rintro ⟨noNull,sub⟩ (_|i) mem
    · exact (noNull mem).elim
    · simpa [matchesCell] using sub i mem

theorem overlaps_iff (xs ys : Cells) :
    ys.any (matchesCell xs) = true ↔ ∃ i, some i ∈ ys ∧ some i ∈ xs := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨_|i,mem,h⟩
    · simp [matchesCell] at h
    · exact ⟨i,mem,by simpa [matchesCell] using h⟩
  · rintro ⟨i,left,right⟩
    exact ⟨some i,left,by simpa [matchesCell] using right⟩

def cellLT : Option Int → Option Int → Bool
  | some a, some b => a < b
  | some _, none => true
  | none, _ => false

def less : Cells → Cells → Bool
  | [], [] => false
  | [], _::_ => true
  | _::_, [] => false
  | x::xs, y::ys => if x == y then less xs ys else cellLT x y

/-- Structural lexicographic order with nulls last. If all cells of
the shorter vector agree, the shorter one precedes the longer one. -/
theorem less_iff (xs ys : Cells) :
    less xs ys = true ↔ List.Lex (fun x y => cellLT x y = true) xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨by simp [less],fun h => by cases h⟩
    | cons y ys => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨by simp [less],fun h => by cases h⟩
    | cons y ys =>
      constructor
      · by_cases e : x = y
        · subst y
          intro h
          exact .cons ((ih ys).mp (by simpa [less] using h))
        · intro h
          exact .rel (by simpa [less,e] using h)
      · intro h
        cases h with
        | rel h =>
          have neq : x ≠ y := by
            rintro rfl
            cases x <;> simp [cellLT] at h
          simp [less,neq,h]
        | cons h => simp [less,ih,h]

inductive Operator where
  | compare (op : ComparisonOp)
  | contains (reverse : Bool)
  | overlap

def Operator.test : Operator → Cells → Cells → Bool
  | .compare .eq, x, y => x == y
  | .compare .ne, x, y => x != y
  | .compare .lt, x, y => less x y
  | .compare .gt, x, y => less y x
  | .compare .le, x, y => !less y x
  | .compare .ge, x, y => !less x y
  | .contains false, x, y => y.all (matchesCell x)
  | .contains true, x, y => x.all (matchesCell y)
  | .overlap, x, y => y.any (matchesCell x)

def Operator.eval (op : Operator) (xs ys : Datum) : Option Bool := do
  return op.test (← xs) (← ys)

theorem Operator.unknown (op : Operator) (xs ys : Datum) :
    op.eval xs ys = none ↔ xs = none ∨ ys = none := by
  cases xs <;> cases ys <;> simp [Operator.eval]

def quantified (q : ArrayQuantifier) (pred : Option Int → Option Bool) (xs : Cells) :=
  if q == .all then xs.foldr (fun x => conjunction (pred x)) (some true)
  else xs.foldr (fun x => disjunction (pred x)) (some false)

/-- ANY and SOME need one true comparison. False requires that every
comparison is false, including when the array contains no elements. -/
theorem any_spec (q : ArrayQuantifier) (notAll : q ≠ .all)
    (pred : Option Int → Option Bool) (xs : Cells) :
    (quantified q pred xs = some true ↔ ∃ x ∈ xs, pred x = some true) ∧
    (quantified q pred xs = some false ↔ ∀ x ∈ xs, pred x = some false) := by
  unfold quantified
  simp only [show (q == .all) = false by cases q <;> first | rfl | contradiction, Bool.false_eq_true,↓reduceIte]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, (disjunction_spec _ _).1, (disjunction_spec _ _).2, ih.1, ih.2]
    simp

theorem all_spec (pred : Option Int → Option Bool) (xs : Cells) :
    (quantified .all pred xs = some false ↔ ∃ x ∈ xs, pred x = some false) ∧
    (quantified .all pred xs = some true ↔ ∀ x ∈ xs, pred x = some true) := by
  unfold quantified
  simp only [show (ArrayQuantifier.all == .all) = true by rfl,↓reduceIte]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, (conjunction_spec _ _).1, (conjunction_spec _ _).2, ih.1, ih.2]
    simp

end SQLean.PLpgSQL.DomainArrays
