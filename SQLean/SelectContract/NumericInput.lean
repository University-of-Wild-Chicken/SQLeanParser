/-! PostgreSQL 16.15 numeric_in for unmodified NUMERIC. The spelling of
a decimal determines both its value and its display scale. PostgreSQL
rejects an excessive display scale even when the value is zero. -/
namespace SQLean.SelectContract.NumericInput

/-- Number classes in PostgreSQL's total order, including NaN. -/
inductive Kind where
  | negativeInfinity | negative | zero | positive | positiveInfinity | nan
  deriving Ord, Repr, BEq

/-- A nonzero finite number has an unsigned significand without leading
or trailing zeroes. power is the number of places before the decimal
point relative to that significand. No exponent expansion is needed. -/
structure Number where
  kind : Kind
  power : Int := 0
  digits : String := ""
  deriving Repr, BEq

private def magnitude (a b : Number) : Ordering :=
  if a.power == b.power then compare a.digits b.digits else compare a.power b.power

/-- If one significand is a proper prefix of another with the same
power, the extra digits include at least one nonzero digit. -/
def compareNumber (a b : Number) : Ordering :=
  match a.kind, b.kind with
  | .negative, .negative => magnitude b a
  | .positive, .positive => magnitude a b
  | _, _ => compare a.kind b.kind

private theorem magnitude_swap (a b : Number) : magnitude a b = (magnitude b a).swap := by
  unfold magnitude
  rw [BEq.comm (a := a.power)]
  split <;> exact Std.OrientedOrd.eq_swap

theorem compareNumber_swap (a b : Number) : compareNumber a b = (compareNumber b a).swap := by
  obtain ⟨ka, _, _⟩ := a
  obtain ⟨kb, _, _⟩ := b
  cases ka <;> cases kb <;> first | rfl | exact magnitude_swap _ _

theorem compareNumber_self (a : Number) : compareNumber a a = .eq :=
  Ordering.eq_eq_of_eq_swap (compareNumber_swap a a)

private abbrev Result (α : Type) := Except (Option String) α

private def syntaxError : Result α := .error (some "22P02")
private def overflow : Result α := .error (some "22003")

private def space (c : Char) : Bool :=
  c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)

private def unsigned (s : String) : String :=
  if s.startsWith "-" || s.startsWith "+" then (s.drop 1).toString else s

/-- A signed 16-bit base-10000 weight permits 131072 decimal places
before the point. A 14-bit field stores the nonnegative display scale. -/
private def finite (negative : Bool) (digits : String) (shift : Int) : Result Number := do
  if shift < -16383 then return ← overflow
  let significant := (digits.dropWhile (· == '0')).toString
  if significant.isEmpty then return { kind := .zero }
  let power := Int.ofNat significant.length + shift
  if power > 131072 then return ← overflow
  return { kind := if negative then .negative else .positive, power,
           digits := (significant.dropEndWhile (· == '0')).toString }

/-- The input routine checks INT_MAX / 2 as each exponent digit is
read. This error can precede trailing junk. The storage limits are
checked later, after the full token has passed its syntax checks. -/
private def exponent (s : String) : Result Int := do
  let mut value := 0
  let mut prevDigit := false
  for c in (unsigned s).toList do
    if c.isDigit then
      value := value * 10 + (c.toNat - '0'.toNat)
      if value > 1073741823 then return ← overflow
      prevDigit := true
    else if c == '_' && prevDigit then prevDigit := false
    else return ← syntaxError
  unless prevDigit do return ← syntaxError
  return if s.startsWith "-" then -Int.ofNat value else Int.ofNat value

private def decimal (negative : Bool) (s : String) : Result Number := do
  let mut digits := ""
  let mut fraction := 0
  let mut point := false
  let mut separator := false
  let mantissa := (s.takeWhile (· != 'e')).toString
  for c in mantissa.toList do
    if c.isDigit then
      digits := digits.push c
      if point then fraction := fraction + 1
      separator := false
    else if c == '.' && !point && !separator then point := true
    else if c == '_' && !separator && !digits.isEmpty && (!point || fraction > 0) then
      separator := true
    else return ← syntaxError
  if digits.isEmpty || separator then return ← syntaxError
  let e ← if mantissa.length == s.length then pure 0
          else exponent (s.drop (mantissa.length + 1)).toString
  finite negative digits (e - Int.ofNat fraction)

private def digit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else 16

/-- Divide and conquer avoids repeatedly dividing a very large radix
integer by ten. Thirteen splits suffice for 131072 digits in groups
of sixteen. The bit-length test skips large divisors for small inputs. -/
private def render : Nat → Nat → String
  | 0, n => toString n
  | k + 1, n =>
    if n < 10000000000000000 then toString n
    else
      let width := 16 * 2 ^ k
      if n.log2 < 3 * width then render k n
      else
        let divisor := 10 ^ width
        if n < divisor then render k n
        else
          let high := render k (n / divisor)
          let low := render k (n % divisor)
          high ++ String.ofList (List.replicate (width - low.length) '0') ++ low

private def tooLarge (n : Nat) : Bool :=
  n.log2 ≥ 3 * 131072 && n ≥ (10 : Nat) ^ 131072

/-- PostgreSQL accumulates groups whose base raised to the group size
fits a signed int64. It checks the weight when committing a group.
An underscore can follow a radix prefix, but must precede a digit. -/
private def radix (negative : Bool) (base : Nat) (s : String) : Result Number := do
  let mut total := 0
  let mut multiplier := 1
  let mut chunk := 0
  let mut separator := false
  let mut junk := false
  for c in s.toList do
    if c == '_' then
      if separator then return ← syntaxError
      separator := true
    else
      let d := digit c
      if d ≥ base then
        junk := true
        break
      if multiplier > 9223372036854775807 / base then
        total := total * multiplier + chunk
        if tooLarge total then return ← overflow
        multiplier := 1
        chunk := 0
      chunk := base * chunk + d
      multiplier := multiplier * base
      separator := false
  if separator || multiplier == 1 then return ← syntaxError
  let n := total * multiplier + chunk
  if tooLarge n then return ← overflow
  if junk then return ← syntaxError
  finite negative (render 13 n) 0

def read (raw : String) : Except (Option String) Number := do
  if raw.contains (Char.ofNat 0) then throw none
  let s := ((raw.dropWhile space).dropEndWhile space).toString.toLower
  let negative := s.startsWith "-"
  let u := unsigned s
  if s == "nan" then return { kind := .nan }
  if u == "inf" || u == "infinity" then
    return { kind := if negative then .negativeInfinity else .positiveInfinity }
  if u.startsWith "0x" then return ← radix negative 16 (u.drop 2).toString
  if u.startsWith "0o" then return ← radix negative 8 (u.drop 2).toString
  if u.startsWith "0b" then return ← radix negative 2 (u.drop 2).toString
  decimal negative u

end SQLean.SelectContract.NumericInput
