/-! Exact binary64 rounding used by PostgreSQL date/time conversion. -/
namespace SQLean.SelectContract.TimeFraction

/-- Round to nearest, ties to even, as for strtod and rint. -/
def roundEven (n d : Nat) : Nat :=
  let q := n / d
  let twice := 2 * (n % d)
  if twice > d || (twice == d && q % 2 == 1) then q + 1 else q

/-- Exact rational representation of a nonnegative binary64 result. The
input parser below only needs normal values smaller than 2^52 (date/time fields
fit the input workspace and interval fields have limited exponents). Choose the binary place
that leaves 53 significant bits, then round once at that place. -/
def binary (n d : Nat) : Nat × Nat :=
  if n == 0 then (0,1) else
  let scale := 2 ^ (52 + d.log2 - n.log2)
  let scale := if n * scale < d * 2^52 then scale * 2 else scale
  (roundEven (n * scale) d, scale)

/-- ParseFractionalSecond rounds twice in binary64 (decimal conversion
and multiplication) before rounding to the nearest microsecond. -/
def clockMicros (fraction : String) : Nat :=
  let (n,d) := binary (fraction.toNat?.getD 0) (10 ^ fraction.length)
  let (scaled,den) := binary (n * 1000000) d
  roundEven scaled den

/-- Fractional Julian days use the same binary64 conversion and product
as a fractional second. The implicit cast to Timestamp before dt2time
truncates that product towards zero. -/
def dayMicros (fraction : String) : Nat :=
  let (n,d) := binary (fraction.toNat?.getD 0) (10 ^ fraction.length)
  let (scaled,den) := binary (n * 86400000000) d
  scaled / den

end SQLean.SelectContract.TimeFraction
