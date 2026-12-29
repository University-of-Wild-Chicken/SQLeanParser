import SQLean.SelectContract.StockOperators

/-! PostgreSQL integer operator widths, assignment and return conversion
for PL/pgSQL invocations on composite arguments. -/
namespace SQLean.PLpgSQL.CompositeArithmetic
open SelectContract

inductive Width where
  | i2 | i4 | i8
  deriving BEq, DecidableEq

def Width.scalar : Width → ScalarType
  | .i2 => .smallInt
  | .i4 => .int32
  | .i8 => .int64

def Width.limit : Width → Int
  | .i2 => 32768
  | .i4 => 2147483648
  | .i8 => 9223372036854775808

def promote : Width → Width → Width
  | .i8, _ | _, .i8 => .i8
  | .i4, _ | _, .i4 => .i4
  | .i2, .i2 => .i2

/-- These are exact per-operator overloads, independent of any assumptions
about which implicit coercions would be preferred. -/
theorem promote_stock (l r : Width) :
    let inputs := [l.scalar,r.scalar]
    let entry : FunctionOverload := ⟨inputs,(promote l r).scalar⟩
    (exactOperatorCatalog "+").filter (·.inputs == inputs) = [entry] ∧
    (exactOperatorCatalog "/").filter (·.inputs == inputs) = [entry] := by
  cases l <;> cases r <;> exact ⟨rfl,rfl⟩

theorem compare_stock (l : Width) :
    let inputs := [l.scalar,ScalarType.int32]
    (exactOperatorCatalog ">").filter (·.inputs == inputs) = [⟨inputs,.bool⟩] := by
  cases l <;> rfl

def Width.fits (w : Width) (x : Int) : Bool := -w.limit ≤ x && x < w.limit

theorem Width.widen (a b : Width) (h : a.fits x) : (promote a b).fits x := by
  have le : a.limit ≤ (promote a b).limit := by cases a <;> cases b <;> decide
  simp [fits] at *
  omega

def convert (w : Width) (x : Option Int) : Except String (Option Int) :=
  if x.all w.fits then .ok x else .error "22003"

theorem convert_ok : convert w x = .ok y ↔ x = y ∧ x.all w.fits := by
  unfold convert
  split <;> simp_all

/-- A state variable is never wider than the addition result. Thus the
operator and assignment succeed together exactly when the *stored* sum
fits. NULL + n remains NULL. -/
def increment (w : Width) (x : Option Int) (n : Int) : Except String (Option Int) :=
  convert (promote w .i4) (x.map (· + n)) >>= convert w

theorem increment_exact (w : Width) (x : Option Int) (n : Int) :
    increment w x n = convert w (x.map (· + n)) := by
  cases x with
  | none => rfl
  | some y =>
    by_cases h : (promote w .i4).fits (y+n) = true
    · simp [increment,convert,h,bind,Except.bind]
    · have bad : ¬w.fits (y+n) = true := fun ok => h (w.widen _ ok)
      simp [increment,convert,h,bad]
      rfl

/-- A NULL operand short-circuits even division by zero. The quotient
must fit both the operator output and the declared int4 result. -/
def divide (l r : Width) (a b : Option Int) : Except String (Option Int) := do
  let some x := a | return none
  let some y := b | return none
  if y == 0 then throw "22012"
  let q ← convert (promote l r) (some (x.tdiv y))
  convert .i4 q

theorem divide_null_zero (l r : Width) : divide l r none (some 0) = .ok none := rfl

theorem divide_zero (l r : Width) : divide l r (some x) (some 0) = .error "22012" := rfl

theorem divide_success (l r : Width) (x y : Int) :
    divide l r (some x) (some y) = .ok z ↔
    y ≠ 0 ∧ (promote l r).fits (x.tdiv y) ∧ Width.i4.fits (x.tdiv y) ∧
      z = some (x.tdiv y) := by
  by_cases hy : y = 0
  · subst y
    simp [divide_zero]
  by_cases a : (promote l r).fits (x.tdiv y) = true
  · by_cases b : Width.i4.fits (x.tdiv y) = true
    · simp [divide,convert,hy,a,b,bind,Except.bind]
      exact eq_comm
    · simp [divide,convert,hy,a,b,bind,Except.bind]
  · simp [divide,convert,hy,a,bind,Except.bind]

/-- Overflow cannot mask a zero denominator. Conversely, an int2
division can fail even when the final int4 conversion would succeed. -/
theorem divide_overflow (l r : Width) (x y : Int) :
    divide l r (some x) (some y) = .error "22003" ↔
    y ≠ 0 ∧ ¬ ((promote l r).fits (x.tdiv y) ∧ Width.i4.fits (x.tdiv y)) := by
  by_cases hy : y = 0
  · subst y
    simp [divide_zero]
  by_cases a : (promote l r).fits (x.tdiv y) = true <;>
    by_cases b : Width.i4.fits (x.tdiv y) = true <;>
    simp [divide,convert,hy,a,b,bind,Except.bind]

end SQLean.PLpgSQL.CompositeArithmetic
