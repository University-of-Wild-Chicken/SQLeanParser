/-! PostgreSQL 16.15 float4in_internal and float8in_internal, for plain
string input under the C locale on glibc. We only need to decide whether
conversion succeeds, including the two rounding boundaries. -/
namespace SQLean.SelectContract.FloatInput

private def space (c : Char) : Bool :=
  c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)

private def digit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else 16

/-- Some glibc revisions leave ERANGE set when strtoull overflows on
the numeric prefix of a NaN payload. PostgreSQL's fallback then consumes
only the initial unsigned NaN, leaving the parentheses as trailing junk.
Signed NaNs skip that fallback. Defer the version-dependent case. -/
private def payloadOverflow (payload : String) : Bool := Id.run do
  let hex := payload.startsWith "0x"
  let base := if hex then 16 else if payload.startsWith "0" then 8 else 10
  let mut n := 0
  for c in (payload.drop (if hex then 2 else 0)).toString.toList do
    let d := digit c
    if d ≥ base then break
    n := n * base + d
    if n > 18446744073709551615 then return true
  return false

/-- Return the exponent of the longest valid prefix and whether junk
remains. A dangling exponent marker leaves the mantissa intact. The cap
is larger than any shift the mantissa could offset. -/
private def exponent (suffix : List Char) (hex : Bool) (cap : Nat) : Int × Bool := Id.run do
  let c :: cs := suffix | return (0, false)
  if c != (if hex then 'p' else 'e') then return (0, true)
  let negative := cs.head? == some '-'
  let ds := if negative || cs.head? == some '+' then cs.drop 1 else cs
  let mut n := 0
  for d in ds do
    if !d.isDigit then return (if negative then -Int.ofNat n else Int.ofNat n, true)
    n := min cap (n * 10 + digit d)
  return (if negative then -Int.ofNat n else Int.ofNat n, ds.isEmpty)

/-- The exact midpoints between zero and the smallest subnormal, and
between the largest finite value and the next power of two. Both ties
round away from the finite nonzero interval. PostgreSQL accepts a
nonzero subnormal result even if the library reports ERANGE. -/
private def limits (single : Bool) : Nat × Nat :=
  if single then (2 ^ 150, 2 ^ 128 - 2 ^ 103)
  else (2 ^ 1075, 2 ^ 1024 - 2 ^ 970)

/-- Compare the absolute value with 1 / lowerDen and upper, keeping
only a bounded prefix of the significant digits. The decimal midpoints
have at most 1075 significant digits (the lower is 5^1075 / 10^1075).
The binary midpoints need at most 54 bits, covered by 15 hex digits
even if the first has just one bit. A discarded tail can therefore
only change acceptance when it breaks an exact tie at the lower end. -/
private def inRange (single hex : Bool) (digits : List Char) (shift : Int) : Bool := Id.run do
  let ds := digits.dropWhile (· == '0')
  if ds.isEmpty then return true
  let kept := ds.take (if hex then 15 else 1075)
  let places := if hex then 4 else 1
  let power := shift + Int.ofNat ((ds.length - kept.length) * places)
  if power > 1024 || power < -1075 - Int.ofNat (kept.length * places) then return false
  let base := if hex then 2 else 10
  let mantissa := kept.foldl (fun n d => n * (if hex then 16 else 10) + digit d) 0
  let numerator := mantissa * base ^ power.toNat
  let denominator := base ^ (-power).toNat
  let (lowerDen, upper) := limits single
  match compare (numerator * lowerDen) denominator with
  | .lt => return false
  | .eq => return (ds.drop kept.length).any (· != '0')
  | .gt => return numerator < upper * denominator

private def invalid : Except (Option String) Unit := .error (some "22P02")

def read (single : Bool) (raw : String) : Except (Option String) Unit := do
  if raw.contains (Char.ofNat 0) then throw none
  let s := ((raw.dropWhile space).dropEndWhile space).toString.toLower
  let signed := s.startsWith "+" || s.startsWith "-"
  let u := if signed then (s.drop 1).toString else s
  if u == "inf" || u == "infinity" || u == "nan" then return ()
  if u.startsWith "nan(" && u.endsWith ")" then
    let payload := ((u.drop 4).dropEnd 1).toString
    unless payload.toList.all (fun c => c.isAlphanum || c == '_') do return ← invalid
    if !signed && payloadOverflow payload then throw none
    return ()
  let hex := u.startsWith "0x"
  let chars := (if hex then (u.drop 2).toString else u).toList
  let isDigit := fun c => digit c < (if hex then 16 else 10)
  let whole := chars.takeWhile isDigit
  let (fraction, suffix) := match chars.drop whole.length with
    | '.' :: tail =>
      let ds := tail.takeWhile isDigit
      (ds, tail.drop ds.length)
    | rest => ([], rest)
  let digits := whole ++ fraction
  if digits.isEmpty then return ← invalid
  let places := if hex then 4 else 1
  let (exp, junk) := exponent suffix hex (digits.length * places + 1076)
  -- PostgreSQL checks for range errors before checking the unconsumed suffix.
  unless inRange single hex digits (exp - Int.ofNat (fraction.length * places)) do
    throw (some "22003")
  if junk then return ← invalid
  return ()

end SQLean.SelectContract.FloatInput
