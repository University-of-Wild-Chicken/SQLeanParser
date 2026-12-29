import SQLean.NumericSetting

/-! Numeric TimeZone settings in PostgreSQL 16.15. Decimal hours undergo
two binary64 roundings before truncation to integral seconds. Use exact
natural arithmetic so that the checker does not depend on host floats. -/
namespace SQLean.TimeZoneOffset
open SessionGucContract

def condition := "Numeric TimeZone input uses stock PostgreSQL 16.15, C decimal conversion and binary64 round-to-nearest-even. The fixed offset is truncated toward zero in seconds."

structure Magnitude where
  numerator : Nat
  denominator : Nat
  deriving Repr, DecidableEq

private def sign (s : String) : Bool × String :=
  (s.startsWith "-", if s.startsWith "-" || s.startsWith "+" then (s.drop 1).toString else s)

/-- Leave named zones, POSIX rules, intervals, non-decimal literals and
out-of-profile exponents unresolved. The limits keep every nonzero
operand normal and the converted seconds within signed 32-bit range. -/
def decimal? (text : String) : Option (Bool × Magnitude) := do
  let (negative,raw) := sign text.trimAsciiStart.toString
  let (base,exponent) ← match raw.toLower.splitOn "e" with
    | [base] => some (base,"0")
    | [base,power] => some (base,power)
    | _ => none
  let (decline,power) := sign exponent
  guard (power.length ≤ 4)
  let shift ← power.toNat?
  guard (shift ≤ 100)
  let (whole,frac) ← match base.splitOn "." with
    | [w] => some (w,"")
    | [w,f] => some (w,f)
    | _ => none
  let digits := whole ++ frac
  guard (!digits.isEmpty && digits.toList.all Char.isDigit && frac.length ≤ 100)
  let significant := (digits.dropWhile (· == '0')).toString
  guard (significant.length ≤ 128)
  let mantissa ← if significant.isEmpty then some 0 else significant.toNat?
  let n := if decline then mantissa else mantissa * 10^shift
  let d := 10^(frac.length + if decline then shift else 0)
  guard (n ≤ 500000 * d)
  return (negative,⟨n,d⟩)

/-- Choose the unit of the last binary place from the ratio's binary
exponent. Comparing against 2^52 distinguishes the two possible exponents
when subtracting the logarithms of numerator and denominator. -/
def Magnitude.scale (m : Magnitude) : Nat :=
  let first := 2 ^ (52 + m.denominator.log2 - m.numerator.log2)
  if m.numerator * first < m.denominator * 2^52 then first * 2 else first

/-- Before rounding a nonzero magnitude below 2^52 the scaled
significand has exactly 53 binary digits. The top endpoint can
be reached only by rounding up, carrying into the next exponent. -/
theorem Magnitude.normalized (m : Magnitude) (nz : m.numerator ≠ 0)
    (pos : m.denominator ≠ 0) (limit : m.numerator ≤ m.denominator * 2^52) :
    m.denominator * 2^52 ≤ m.numerator * m.scale ∧
    m.numerator * m.scale < m.denominator * 2^53 := by
  let n := m.numerator
  let d := m.denominator
  let first := 2 ^ (52 + d.log2 - n.log2)
  have dlo : 2 ^ d.log2 ≤ d := (Nat.le_log2 pos).mp (Nat.le_refl _)
  have dhi : d < 2 ^ (d.log2 + 1) := (Nat.log2_lt pos).mp (Nat.lt_succ_self _)
  have nlo : 2 ^ n.log2 ≤ n := (Nat.le_log2 nz).mp (Nat.le_refl _)
  have nhi : n < 2 ^ (n.log2 + 1) := (Nat.log2_lt nz).mp (Nat.lt_succ_self _)
  have delta : n.log2 ≤ 52 + d.log2 := by
    apply Nat.le_of_lt_succ
    apply (Nat.log2_lt nz).mpr
    rw [show (52 + d.log2).succ = d.log2 + 1 + 52 by omega,Nat.pow_add]
    exact Nat.lt_of_le_of_lt limit (Nat.mul_lt_mul_of_pos_right dhi (by decide))
  have product : 2 ^ n.log2 * first = 2 ^ d.log2 * 2^52 := by
    unfold first
    rw [← Nat.pow_add,← Nat.pow_add,show n.log2 + (52 + d.log2 - n.log2) = d.log2 + 52 by omega]
  have fp : first > 0 := Nat.pow_pos (by decide)
  have lo := Nat.mul_le_mul_right first nlo
  rw [product] at lo
  have hi := Nat.mul_lt_mul_of_pos_right nhi fp
  rw [Nat.pow_succ,Nat.mul_right_comm,product] at hi
  rw [Nat.pow_succ] at dhi
  change d * 2^52 ≤ n * (if n * first < d * 2^52 then first * 2 else first) ∧
    n * (if n * first < d * 2^52 then first * 2 else first) < d * 2^53
  split
  · rw [← Nat.mul_assoc]; omega
  · omega

def Magnitude.rounded (m : Magnitude) : Magnitude :=
  ⟨roundedBlocks (m.numerator * m.scale) m.denominator, m.scale⟩

theorem Magnitude.positive (m : Magnitude) : 0 < m.rounded.denominator := by
  simp only [rounded,scale]
  split
  · exact Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
  · exact Nat.pow_pos (by decide)

theorem Magnitude.nearest (m : Magnitude) (h : 0 < m.denominator) :
    2 * (m.denominator * m.rounded.numerator) ≤ 2 * (m.numerator * m.scale) + m.denominator ∧
    2 * (m.numerator * m.scale) ≤ 2 * (m.denominator * m.rounded.numerator) + m.denominator :=
  roundedBlocks_error _ _ h

theorem Magnitude.even (m : Magnitude)
    (tie : 2 * ((m.numerator * m.scale) % m.denominator) = m.denominator) :
    m.rounded.numerator % 2 = 0 := roundedBlocks_even _ _ tie

def Magnitude.product (m : Magnitude) : Magnitude :=
  ⟨m.rounded.numerator * 3600,m.rounded.denominator⟩

def Magnitude.seconds (m : Magnitude) : Nat :=
  m.product.rounded.numerator / m.product.rounded.denominator

theorem Magnitude.truncated (m : Magnitude) :
    m.seconds * m.product.rounded.denominator ≤ m.product.rounded.numerator ∧
    m.product.rounded.numerator < (m.seconds + 1) * m.product.rounded.denominator := by
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  exact (Nat.div_lt_iff_lt_mul m.product.positive).mp (Nat.lt_succ_self _)

private def two (n : Nat) := (if n < 10 then "0" else "") ++ toString n

/-- The bracketed abbreviation has the east-positive sign. The following
POSIX displacement has the opposite sign. Zero never keeps a minus sign. -/
def render (negative : Bool) (s : Nat) : String :=
  let west := negative && s != 0
  let hm := two (s / 3600) ++ (if s % 3600 == 0 then "" else ":" ++ two (s / 60 % 60))
  let hms := hm ++ (if s % 60 == 0 then "" else ":" ++ two (s % 60))
  (if west then "<-" else "<+") ++ hms ++ (if west then ">+" else ">-") ++ hms

def check (negative : Bool) (s : Nat) : Except String String :=
  if s < 168 * 3600 then .ok (render negative s) else .error "22023"

def read? (text : String) : Option (Except String String) := do
  let (negative,m) ← decimal? text
  return check negative m.seconds

theorem check_valid (negative : Bool) (s : Nat) :
    (check negative s).isOk = true ↔ s / 3600 ≤ 167 := by
  unfold check
  split
  · exact iff_of_true rfl (by omega)
  · exact iff_of_false (by decide) (by omega)

theorem check_rejected (negative : Bool) (s : Nat) :
    check negative s = .error "22023" ↔ 168 ≤ s / 3600 := by
  unfold check
  split <;> simp <;> omega

theorem fields (s : Nat) :
    3600 * (s / 3600) + 60 * (s / 60 % 60) + s % 60 = s ∧
    s / 60 % 60 < 60 ∧ s % 60 < 60 := by omega

end SQLean.TimeZoneOffset
