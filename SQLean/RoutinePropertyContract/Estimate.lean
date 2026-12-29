/-! Numeric conversion shared by routine options and session settings.
The arithmetic is independent of catalog lookup and the generated grammar. -/
namespace SQLean.RoutinePropertyContract

/-- A nonnegative PostgreSQL real, counted in units of the least
binary32 subnormal. Infinity can result from a positive overflow. -/
inductive Estimate where
  | finite (units : Nat)
  | infinity
  deriving Repr, BEq, DecidableEq, Inhabited

instance : OfNat Estimate n := ⟨.finite (n * 2^149)⟩
instance : Coe Nat Estimate := ⟨fun n => .finite (n * 2^149)⟩

namespace Estimate

/-- Exact round to nearest, breaking ties toward an even significand. -/
def nearest (n d : Nat) : Nat :=
  let q := n / d
  let r := 2 * (n % d)
  if d < r || (d == r && q % 2 == 1) then q+1 else q

private def shift (e : Int) : Nat := 2 ^ e.toNat

private def binade (n d : Nat) : Int :=
  let e := Int.ofNat n.log2 - Int.ofNat d.log2
  if n * shift (-e) < d * shift e then e - 1 else e

private def significand (n d : Nat) (e : Int) : Nat :=
  nearest (n * shift (-e)) (d * shift e)

/-- defGetNumeric returns a double. The finite positive values passed to
this intermediate stage are strictly inside the binary64 normal range. -/
def binary64 (n d : Nat) : Nat × Nat :=
  if n == 0 then (0,1) else
  let e := binade n d - 52
  (significand n d e * shift e,shift (-e))

def ofRatio (n d : Nat) : Estimate := Id.run do
  if n * 10^100 < d then return 0
  if n > d * 10^100 then return .infinity
  let (a,b) := binary64 n d
  let e := max (-149) (binade a b - 23)
  let u := significand a b e * shift (e+149)
  return if u < 2^277 then .finite u else .infinity

def positive : Estimate → Bool
  | .infinity => true
  | .finite u => u != 0 && u < 2^277 && ofRatio u (2^149) == .finite u

/-- Decimal tokens with bounded spelling and exponent size. The lexer
checks separator placement before handing a number to this contract. -/
def decimal (token : String) : Option (Nat × Nat) := do
  guard (token.utf8ByteSize ≤ 256)
  let (raw,exp) ← match token.toLower.splitOn "e" with
    | [m] => some (m, (0 : Int))
    | [m,e] => do
      let digits := if e.startsWith "+" || e.startsWith "-" then (e.drop 1).toString else e
      let v ← digits.toNat?
      let n := if e.startsWith "-" then -(Int.ofNat v) else Int.ofNat v
      guard (n.natAbs ≤ 512)
      pure (m,n)
    | _ => none
  let (whole,part) ← match raw.splitOn "." with
    | [m] => some (m,"")
    | [m,f] => some (m,f)
    | _ => none
  let m ← (whole ++ part).toNat?
  let power := exp - Int.ofNat part.length
  return (m * 10^power.toNat,10^(-power).toNat)

private def digits (base : Nat) (s : String) : Option Nat := do
  guard (!s.isEmpty)
  let mut n := 0
  for ch in s.toList do
    let v ← if ch.isDigit then some (ch.toNat - '0'.toNat)
      else if 'a' ≤ ch && ch ≤ 'f' then some (ch.toNat - 'a'.toNat + 10) else none
    guard (v < base)
    n := n * base + v
  return n

/-- scan.l emits an Integer for integral tokens in the signed int32
range. Otherwise defGetNumeric uses floatVal, whose atof conversion
consumes only the numeric prefix before a separator. The input here is
a numeric token already recognized by the PostgreSQL grammar. -/
private def tokenValue (raw : String) : Option (Nat × Nat) := do
  guard (raw.utf8ByteSize ≤ 256)
  let token := raw.toLower
  let first := (token.splitOn "_").headD ""
  let base := if token.startsWith "0x" then 16 else if token.startsWith "0o" then 8
    else if token.startsWith "0b" then 2 else 10
  if base != 10 then
    let n ← digits base ((token.drop 2).toString.replace "_" "")
    if n ≤ 2147483647 then return (n,1)
    -- The C floating conversion accepts hexadecimal but stops after
    -- the leading zero of an octal or binary prefixed number.
    if base != 16 || first == "0x" then return (0,1)
    return (← digits 16 (first.drop 2).toString,1)
  if let some n := (token.replace "_" "").toNat? then
    if n ≤ 2147483647 then return (n,1)
  decimal first

/-- Negative inputs and inputs that round to zero have the same SQLSTATE. -/
def parse (literal : String) : Option Estimate := do
  let raw := if literal.startsWith "-" || literal.startsWith "+" then (literal.drop 1).toString else literal
  let (n,d) ← tokenValue raw
  return if literal.startsWith "-" then 0 else ofRatio n d

end Estimate

/-- Millisecond GUCs first round to the next smaller named unit.
The microsecond conversion factor is not exact in binary64, so each
multiply and divide has its own binary64 rounding step. -/
def milliseconds (unit : String) (n d : Nat) : Option Nat := do
  let us := Estimate.binary64 1 1000
  let (factor,next) ← match unit with
    | "" => some ((1,1),none)
    | "us" => some (us,none)
    | "ms" => some ((1,1),some us)
    | "s" => some ((1000,1),some (1,1))
    | "min" => some ((60000,1),some (1000,1))
    | "h" => some ((3600000,1),some (60000,1))
    | "d" => some ((86400000,1),some (3600000,1))
    | _ => none
  let (a,b) := Estimate.binary64 n d
  let (x,y) := Estimate.binary64 (a * factor.1) (b * factor.2)
  let some (p,q) := next | return Estimate.nearest x y
  let (u,v) := Estimate.binary64 (x * q) (y * p)
  let (r,s) := Estimate.binary64 (Estimate.nearest u v * p) q
  return Estimate.nearest r s

end SQLean.RoutinePropertyContract
