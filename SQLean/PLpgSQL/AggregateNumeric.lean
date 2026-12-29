import SQLean.PLpgSQL.CompositeNumeric

/-! Exact state input and lifting integer-only invocations into the
mixed arithmetic rules used by the ordered aggregate checker. -/
namespace SQLean.PLpgSQL.AggregateCalls
open Advanced CompositeNumeric
open Lean (Json toJson)

/-- Parse an unquoted decimal INITCOND field directly as signed units.
Keeping trailing zeros matters to NUMERIC division's display scale. -/
def initialNumber? (s : String) : Option Lean.JsonNumber := do
  let text := s.trimAscii.toString
  let neg := text.startsWith "-"
  let unsigned := if neg || text.startsWith "+" then (text.drop 1).toString else text
  -- PG16 accepts separators only *between* digits, also in the exponent.
  let chunks := unsigned.splitOn "_"
  guard (chunks.dropLast.all fun part => part.toList.getLast?.any Char.isDigit)
  guard (chunks.tail.all fun part => part.toList.head?.any Char.isDigit)
  let raw := String.join chunks
  guard (raw.toList.all Char.isDigit || SelectContract.decimalLexeme raw)
  let (coefficient, power) ← match raw.toLower.splitOn "e" with
    | [m] => some (m,0)
    | [m,e] => do
      let k ← (e.dropPrefix "+").toString.toInt?
      pure (m,k)
    | _ => none
  let step := power - Int.ofNat (((coefficient.splitOn ".")[1]?.getD "").length)
  guard (step.natAbs ≤ 38)
  let digits ← (coefficient.replace "." "").toNat?
  let m := digits * 10 ^ step.toNat
  guard (m < 10^38)
  return ⟨if neg then -Int.ofNat m else Int.ofNat m,(-step).toNat⟩

/-- INITCOND is a text input to the state type. Unlike an evaluated
argument it must be rounded to the destination scale *before* checking
precision. Blank fields denote SQL NULLs. -/
def initialDecimal (f : Format) (n : Lean.JsonNumber) : Decimal :=
  let s := f.scaleAt n.exponent
  ⟨roundRatio (n.mantissa * 10^s) (10^n.exponent),s⟩

theorem initial_magnitude (f : Format) (n : Lean.JsonNumber) :
    (initialDecimal f n).units.natAbs =
      nearest (n.mantissa * 10^(f.scaleAt n.exponent)).natAbs (10^n.exponent) := by
  simp [initialDecimal,roundRatio]
  split <;> simp

/-- The chosen magnitude is within half a stored unit. The strict
inequality on the lower side rules out rounding a tie toward zero. -/
theorem initial_rounding (f : Format) (n : Lean.JsonNumber) :
    let x := (n.mantissa * 10^(f.scaleAt n.exponent)).natAbs
    let d := 10^n.exponent
    let k := (initialDecimal f n).units.natAbs
    2*x < 2*(d*k) + d ∧ 2*(d*k) ≤ 2*x + d := by
  dsimp only
  rw [initial_magnitude]
  exact nearest_bounds _ _ (Nat.pow_pos (by decide))

def initialCell? (ty : SelectContract.ScalarType) (x : Json) : Option Cell := do
  if let .null := x then cell? ty .null else
  let .str s := x | none
  if s.isEmpty then cell? ty .null else
  match ty with
  | .numeric mods =>
    let f ← format? mods
    let v := initialDecimal f (← initialNumber? s)
    guard (f.fits v)
    return .number (.decimal f (some v))
  | .bool =>
    guard (s == "true" || s == "false")
    cell? ty (.bool (s == "true"))
  | _ =>
    let n ← s.toInt?
    guard (toString n == s)
    cell? ty (toJson n)

theorem initial_fixed (n : Lean.JsonNumber) (h : initialNumber? s = some n)
    (hs : s.isEmpty = false) (hw : format? mods = some (.fixed p scale)) :
    (initialCell? (.numeric mods) (.str s)).isSome ↔
      (initialDecimal (.fixed p scale) n).units.natAbs < 10^p := by
  simp [initialCell?,hs,hw,h,guard,Format.fits,initialDecimal,Format.scaleAt]
  split <;> rename_i fits
  · exact ⟨fun _ => of_decide_eq_true fits,fun _ => rfl⟩
  · exact ⟨fun impossible => by contradiction,fun good => False.elim (fits (decide_eq_true good))⟩

/-- Embed an integer-only field in a mixed state without changing the
integer operator widths. The extra attributes still participate in the
whole-row IS NULL test. -/
def wholeCell : CompositeTransfer.Cell → Cell
  | .number w v => .number (.whole w v)
  | other => .extra other

def wholeRow (row : CompositeTransfer.Row) : Row :=
  row.map fun kv => (kv.1,wholeCell kv.2)

theorem wholeRow_null (row : CompositeTransfer.Row) :
    allNull (wholeRow row) = CompositeTransfer.allNull row := by
  induction row with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨_,v⟩
    simp only [allNull,wholeRow,CompositeTransfer.allNull,List.map_cons,List.all_cons] at *
    rw [ih]
    cases v with
    | number _ x => cases x <;> rfl
    | _ => rfl

theorem wholeRow_lookup (row : CompositeTransfer.Row) (a : Name) :
    (wholeRow row).lookup a = (row.lookup a).map wholeCell := by
  induction row with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨k,_⟩
    simp only [wholeRow,List.map_cons,List.lookup_cons] at *
    cases h : a == k <;> simp [ih]

private theorem field_lookup {row : CompositeTransfer.Row}
    (names : (row.map Prod.fst).Nodup) (h : (a,v) ∈ row) : row.lookup a = some v := by
  induction row with
  | nil => contradiction
  | cons head tail ih =>
    rcases head with ⟨k,u⟩
    simp at names h
    rcases h with ⟨rfl,rfl⟩ | mem
    · simp
    have ne : a ≠ k := by
      rintro rfl
      exact names.1 _ mem
    simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ne,ih names.2 mem]

theorem wholeRow_store {row : CompositeTransfer.Row}
    (names : (row.map Prod.fst).Nodup)
    (first : row.lookup a = some (.number l u)) (second : row.lookup b = some (.number r v)) :
    wholeRow (CompositeTransfer.store row a b x y) =
      store (wholeRow row) a b (.whole l x) (.whole r y) := by
  simp only [wholeRow,CompositeTransfer.store,store,List.map_map]
  apply List.map_congr_left
  rintro ⟨k,w⟩ mem
  have found := field_lookup names mem
  by_cases ha : k = a
  · subst k
    cases Option.some.inj (found.symm.trans first)
    simp [wholeCell,CompositeTransfer.Cell.assign]
  by_cases hb : k = b
  · subst k
    cases Option.some.inj (found.symm.trans second)
    simp [wholeCell,CompositeTransfer.Cell.assign,ha]
  simp [ha,hb]

def wholeResult : CompositeTransfer.Result → Result
  | .state row => .state (row.map wholeRow)
  | .number x => .number x
  | .predicate x => .predicate x

theorem whole_accumulate {row : CompositeTransfer.Row}
    (names : (row.map Prod.fst).Nodup)
    (first : row.lookup a = some (.number l u)) (second : row.lookup b = some (.number r v)) :
    (CompositeTransfer.accumulate row a b l r u v n).map wholeResult =
      accumulate (wholeRow row) a b (.whole l u) (.whole r v) n := by
  cases n with
  | none => rfl
  | some z =>
    simp only [CompositeTransfer.accumulate,accumulate,Operand.step,wholeRow_null]
    cases fresh : CompositeTransfer.allNull row
    · cases CompositeArithmetic.increment l u z <;> cases CompositeArithmetic.increment r v 1 <;>
        simp [bind,Except.bind,Except.map,wholeResult,pure,Except.pure,wholeRow_store names first second]
    · cases CompositeArithmetic.convert l (some z) <;> cases CompositeArithmetic.convert r (some 1) <;>
        simp [bind,Except.bind,Except.map,wholeResult,pure,Except.pure,wholeRow_store names first second]

theorem whole_narrow (w : CompositeArithmetic.Width) (x : Option Int) :
    narrow (Operand.whole w x).value = CompositeArithmetic.convert .i4 x := by
  cases x with
  | none => rfl
  | some i =>
    have one : roundRatio i 1 = i := by
      cases i <;> simp [roundRatio,nearest,Nat.mod_one] <;> omega
    simp [narrow,Operand.value,Decimal.factor,one]

/-- Each former integer-only execution embeds into an execution of the
mixed arithmetic rules with the same NULLs, output and SQLSTATE. -/
theorem whole_execution {row : CompositeTransfer.Row}
    (names : (row.map Prod.fst).Nodup)
    (h : CompositeTransfer.Execution p row n out) :
    Execution p (wholeRow row) n (out.map wholeResult) := by
  cases h with
  | transition first second =>
    rw [whole_accumulate names first second]
    exact .transition (by rw [wholeRow_lookup,first]; rfl) (by rw [wholeRow_lookup,second]; rfl)
  | @divide ty a b _ l r u v first second =>
    have h := @Execution.divide ty a b (wholeRow row) (.whole l u) (.whole r v)
      (by rw [wholeRow_lookup,first]; rfl) (by rw [wholeRow_lookup,second]; rfl)
    simp only [Operand.quotient] at h
    cases q : CompositeArithmetic.divide l r u v <;> rw [q] at h <;> exact h
  | @narrow ty a _ u l first =>
    have h := @Execution.narrow ty a (wholeRow row) (.whole l u) (by rw [wholeRow_lookup,first]; rfl)
    rw [whole_narrow] at h
    cases q : CompositeArithmetic.convert .i4 u <;> rw [q] at h <;> exact h
  | @compare ty a k _ l u first =>
    have h := @Execution.compare ty a k (wholeRow row) (.whole l u)
      (by rw [wholeRow_lookup,first]; rfl)
    simpa [Except.map,wholeResult,greater,Operand.value,Decimal.factor,Function.comp_def] using h

end SQLean.PLpgSQL.AggregateCalls
