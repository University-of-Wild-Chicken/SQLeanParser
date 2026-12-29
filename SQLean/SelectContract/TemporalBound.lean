import SQLean.SelectContract.DateTimeFields
import SQLean.SelectContract.TimeFraction

/-! Date and timestamp input, including range endpoints, under the
stock PostgreSQL 16 MDY profile. Field errors precede calendar validation.
A local timestamptz or a zone requiring external rules can stay undecided. -/
namespace SQLean.SelectContract.TemporalBound
open DateTimeFields

private abbrev Check (α : Type) := Except (Option String) α
private def bad : Check α := .error (some "22007")
private def overflow : Check α := .error (some "22008")

inductive Value where
  | past
  | finite (value : Int)
  | future
  deriving BEq, Ord, Repr

private def leap (y : Int) := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

/-- Day zero is AD 1-01-01. Euclidean division also covers astronomical
years zero and below, starting at 1 BC. -/
private def dayIndex (y : Int) (m d : Nat) : Int :=
  let p := y - 1
  let before : Int := [0,31,59,90,120,151,181,212,243,273,304,334][m-1]?.getD 0
  365 * p + p / 4 - p / 100 + p / 400 + before + d - 1 +
    (if m > 2 && leap y then 1 else 0)

def dateSuccessor : Value → Option String
  | .finite n => if n == dayIndex 5874897 12 31 then some "22008" else none
  | _ => none

private inductive Label where
  | time
  | julian
  | other
  deriving BEq

private structure Parts where
  year : Option Nat := none
  month : Option Nat := none
  day : Option Nat := none
  ordinal : Option Nat := none
  shortYear : Bool := false
  textMonth : Bool := false
  bc : Option Bool := none
  pm : Option Bool := none
  weekday : Bool := false
  wall : Option Nat := none
  hour : Nat := 0
  east : Option Int := none
  dynamic : Bool := false
  label : Option Label := none
  julian : Option Nat := none
  special : Option Value := none

private def Parts.complete (p : Parts) :=
  p.year.isSome && p.month.isSome && p.day.isSome

private def Parts.hasDate (p : Parts) :=
  p.year.isSome || p.month.isSome || p.day.isSome

private def Parts.withClock (p : Parts) (hour n : Nat) : Check Parts :=
  if p.wall.isSome then bad else .ok { p with wall := some n, hour, label := none }

private def Parts.withZone (p : Parts) (z : Int) (dynamic := false) : Check Parts :=
  if p.east.isSome then bad else .ok { p with east := some z, dynamic }

private def monthNumber (s : String) : Option Nat := do
  if s == "sept" then return 9
  let months := ["january","february","march","april","may","june",
    "july","august","september","october","november","december"]
  let i ← months.findIdx? fun m => m == s || (m.take 3).toString == s
  return i + 1

private def digits (cs : List Char) : Nat × List Char :=
  let (ns, tail) := cs.span Char.isDigit
  ((String.ofList ns).toNat?.getD 0, tail)

private def intField (s : String) : Check Nat := do
  let some n := s.toNat? | return ← bad
  if n > 2147483647 then return ← overflow
  return n

private def timeOfDay (h m s us : Nat) := ((h * 60 + m) * 60 + s) * 1000000 + us

private def clock (micros : String → Nat) (s : String) : Check (Nat × Nat) := do
  let (h, tail) := digits s.toList
  if h > 9223372036854775807 then return ← overflow
  let ':' :: rest := tail | return ← bad
  let (m, tail) := digits rest
  if m > 2147483647 then return ← overflow
  let (h, m, sec, tail) := match tail with
    | ':' :: more => let (n, r) := digits more; (h, m, n, r)
    | '.' :: _ => (0, h, m, tail) -- mm:ss.f
    | _ => (h, m, 0, tail)
  if sec > 2147483647 then return ← overflow
  let us ← match tail with
    | [] => pure 0
    | '.' :: frac => do
      unless frac.all Char.isDigit do return ← bad
      pure (micros (String.ofList frac))
    | _ => bad
  let value := timeOfDay h m sec us
  if m ≥ 60 || sec > 60 || value > 86400000000 then return ← overflow
  return (h, value)

private def zoneComponent (cs : List Char) : Nat × List Char :=
  match cs with
  | '-' :: rest =>
    if rest.head?.any Char.isDigit then
      let (n, tail) := digits rest
      -- A negative component overflows the displacement, except for -0.
      (if n == 0 then 0 else 60, tail)
    else (0, cs)
  | _ => digits cs

/-- Signed numeric offsets are east of UTC. Check the displacement
before rejecting trailing characters, as DecodeTimezone does. -/
private def zone (cs : List Char) : Check Int := do
  let sign :: rest := cs | return ← bad
  let (n, tail) := digits rest
  let (h, m, sec, tail) := match tail with
    | ':' :: more =>
      let (mm, r) := zoneComponent more
      match r with
      | ':' :: last => let (ss, t) := zoneComponent last; (n, mm, ss, t)
      | _ => (n, mm, 0, r)
    | [] => if rest.length > 2 then (n / 100, n % 100, 0, []) else (n, 0, 0, [])
    | _ => (n, 0, 0, tail)
  if h > 15 || m ≥ 60 || sec ≥ 60 then throw (some "22009")
  unless tail.isEmpty do return ← bad
  return (if sign == '-' then -1 else 1) * Int.ofNat ((h * 60 + m) * 60 + sec)

/-- Concatenated hhmm or hhmmss follows DecodeNumberField, which
does not apply DecodeTime's component checks. -/
private def compactClock (micros : String → Nat) (p : Parts) (s : String) : Check Parts := do
  let whole := (s.takeWhile (· != '.')).toString
  unless whole.length == 4 || whole.length == 6 do return ← bad
  unless whole.toList.all Char.isDigit do throw none
  let frac := (s.drop (whole.length + 1)).toString
  unless frac.toList.all Char.isDigit do throw none
  let pair := fun (i : Nat) => ((whole.drop i).take 2).toString.toNat?.getD 0
  p.withClock (pair 0) (timeOfDay (pair 0) (pair 2) (pair 4) (micros frac))

private def component (p : Parts) (text : Bool) (s : String) : Check Parts := do
  let n ← intField s
  if p.year.isSome && p.month.isNone && s.length == 3 && n ≥ 1 && n ≤ 366 then
    return { p with ordinal := some n, month := some 1, day := some 1 }
  let year := { p with year := some n, shortYear := s.length ≤ 2 }
  match p.year, p.month, p.day with
  | none, none, none => return if s.length ≥ 3 then year else { p with month := some n }
  | some _, none, none => return { p with month := some n }
  | none, some _, none =>
    return if text && s.length ≥ 3 then year else { p with day := some n }
  | some y, some _, none =>
    if text && s.length ≥ 3 && p.shortYear then return { year with day := some y }
    return { p with day := some n }
  | none, some _, some _ => return year
  | _, _, _ => bad

/-- DecodeDate consumes one delimiter after each run, then skips any
additional separators before the next field. Textual months go first. -/
private def splitDate (s : String) : Check (List String) := do
  let mut rest := s.toList
  let mut acc := []
  for _ in [:25] do
    if rest.isEmpty then break
    let cs := rest.dropWhile (!·.isAlphanum)
    let c :: _ := cs | return ← bad
    let (part, more) := cs.span (if c.isDigit then Char.isDigit else Char.isAlpha)
    acc := String.ofList part :: acc
    rest := more.drop 1
  return acc.reverse

private def date (p : Parts) (s : String) : Check Parts := do
  let parts ← splitDate s
  let mut q := p
  let mut text := false
  for part in parts do
    if part.toList.head?.any Char.isAlpha then
      let some m := monthNumber part | return ← bad
      if q.month.isSome then return ← bad
      q := { q with month := some m }
      text := true
  for part in parts do
    if part.toList.head?.any Char.isDigit then q ← component q text part
  unless q.complete && q.wall.isNone && q.bc.isNone && q.pm.isNone && !q.weekday do return ← bad
  return q

/-- An integral Julian day supplies only the date. An attached negative
offset occupies the time and zone fields too. A fractional day supplies
the clock, even when the written fraction is zero. -/
private def julian (p : Parts) (s : String) (attached : Bool) : Check Parts := do
  let (n, tail) := digits s.toList
  if n > 2147483647 then return ← overflow
  let q := { p with
    label := none, julian := some n, year := some 1, month := some 1, day := some 1 }
  let q ← if attached then do
      unless tail.head?.any (fun c => c == '+' || c == '-') do return ← bad
      let z ← zone tail
      (← q.withClock 0 0).withZone z
    else if let '.' :: frac := tail then
      let us := TimeFraction.dayMicros (String.ofList frac)
      q.withClock (us / 3600000000) us
    else pure q
  if p.hasDate then return ← bad
  return q

private def number (micros : String → Nat) (p : Parts) (s : String) : Check Parts := do
  let whole := (s.takeWhile (· != '.')).toString
  if p.label == some .julian then return ← julian p s false
  if p.label.isSome then
    if (whole.toNat?.getD 0) > 2147483647 then return ← overflow
    if p.label != some .time then return ← bad
    return ← compactClock micros p s
  if s.contains '.' && !p.hasDate then return ← date p s
  if s.contains '.' && whole.length > 2 then return ← compactClock micros p s
  if s.length ≥ 6 && (!p.hasDate || p.wall.isNone) then
    if s.contains '.' || p.complete then return ← compactClock micros p s
    if p.hasDate then return ← bad
    -- DecodeNumberField reads the unsigned prefix with atoi. The pinned
    -- LP64 glibc saturates strtol at LONG_MAX and narrows to signed int.
    -- Nonpositive long-form years fail in ValidateDate, after zone scanning.
    let yearDigits := (s.dropEnd 4).toString.toNat?.getD 0
    let low := min yearDigits 9223372036854775807 % 4294967296
    let yr := if low > 2147483647 then 0 else low
    return { p with
      year := some yr, shortYear := s.length == 6,
      month := ((s.takeEnd 4).take 2).toString.toNat?, day := (s.takeEnd 2).toString.toNat? }
  if s.contains '.' then
    if whole.isEmpty || p.complete then return ← bad
    throw none
  if p.complete then
    let _ ← intField s
    return ← compactClock micros p s
  component p p.textMonth s

private def zoneNameChar (c : Char) := !c.isDigit && c != '+' && c != '-'

private def posixPart (cs : List Char) (limit : Nat) : Check (Nat × List Char) := do
  let (n, tail) := digits cs
  unless cs.head?.any Char.isDigit && n ≤ limit do throw (some "22023")
  return (n, tail)

private def posixOffset (cs : List Char) : Check (Int × List Char) := do
  let sign : Int := if cs.head? == some '-' then 1 else -1
  let (h, tail) ← posixPart (if cs.head?.any (fun c => c == '+' || c == '-') then cs.drop 1 else cs) 167
  let (m, tail) ← match tail with
    | ':' :: rest => posixPart rest 59
    | _ => pure (0, tail)
  let (sec, tail) ← match tail with
    | ':' :: rest => posixPart rest 60
    | _ => pure (0, tail)
  return (sign * Int.ofNat (h * 3600 + m * 60 + sec), tail)

/-- An alphabetic field with punctuation or digits after a date can be
a POSIX zone. Its sign convention is west of UTC. IANA names and actual
DST resolution need the zone database. -/
private def namedZone (p : Parts) (s : String) : Check Parts := do
  if s.contains '/' || s.contains '_' || s.length > 48 then throw none
  let (east, tail) ← posixOffset (s.toList.dropWhile zoneNameChar)
  if tail.isEmpty then return ← p.withZone east
  unless tail.head?.any zoneNameChar do throw (some "22023")
  let offset := tail.dropWhile zoneNameChar
  unless offset.isEmpty do
    let (_, rest) ← posixOffset offset
    unless rest.isEmpty do throw (some "22023")
  p.withZone east true

private def dateField (micros : String → Nat) (p : Parts) (s : String) : Check Parts := do
  if p.label == some .julian then return ← julian p s true
  if p.label == some .other then return ← bad
  unless p.label.isSome || (p.month.isSome && p.day.isSome) do return ← date p s
  if !p.label.isSome && !s.toList.head?.any Char.isDigit then return ← namedZone p s
  if p.wall.isSome then return ← bad
  let (time, offset) := s.toList.span (· != '-')
  let east ← zone offset
  let q ← compactClock micros p (String.ofList time)
  q.withZone east

/-- Fixed offsets in seconds east of UTC from the PostgreSQL 16.15
Default abbreviation set. An abbreviation takes precedence over a
similarly named zone. The integration test checks each offset and
its two neighbouring seconds against the native input routine. -/
private def fixedZone (s : String) : Option Int := Id.run do
  if ["hst","taht"].contains s then return some (-36000)
  if s == "mart" then return some (-34200)
  if ["akst","gamt"].contains s then return some (-32400)
  if ["akdt","pst"].contains s then return some (-28800)
  if ["mst","pdt"].contains s then return some (-25200)
  if ["cst","galt","mdt"].contains s then return some (-21600)
  if ["act","cdt","cot","est","pet"].contains s then return some (-18000)
  if ["amt","ast","bot","edt"].contains s then return some (-14400)
  if ["nft","nst"].contains s then return some (-12600)
  if ["adt","bra","brt","clst","gft","pmst","pyst","uyt","wgt"].contains s then return some (-10800)
  if s == "ndt" then return some (-9000)
  if ["brst","fnt","pmdt","uyst","wgst"].contains s then return some (-7200)
  if ["azot","egt","fnst"].contains s then return some (-3600)
  if ["azost","egst","gmt","uct","ut","utc","wet","z","zulu"].contains s then return some 0
  if ["bst","cet","met","mez","wat","wetdst"].contains s then return some 3600
  if ["bdst","cest","cetdst","eet","ist","mest","mesz","metdst","sast"].contains s then return some 7200
  if ["eat","eest","eetdst","fet","idt"].contains s then return some 10800
  if s == "irt" then return some 12600
  if ["msd","mut","ret","sct"].contains s then return some 14400
  if s == "aft" then return some 16200
  if ["must","mvt","pkt","tft","tjt","uzt"].contains s then return some 18000
  if s == "npt" then return some 20700
  if ["almt","bdt","btt","kgst","pkst","uzst","xjt","yekst"].contains s then return some 21600
  if s == "mmt" then return some 23400
  if ["almst","cxt","ict","wast"].contains s then return some 25200
  if ["awst","bnt","bort","cct","hkt","myt","pht","wadt"].contains s then return some 28800
  if s == "acwst" then return some 31500
  if ["awsst","jayt","jst","kst","pwt","ulast","wdt"].contains s then return some 32400
  if ["acst","cast"].contains s then return some 34200
  if ["aest","chut","ddut","kdt","ligt","mpt","pgt","trut","yapt"].contains s then return some 36000
  if ["acdt","acsst","cadt","lhst","sadt"].contains s then return some 37800
  if ["aedt","aesst","pont","vut"].contains s then return some 39600
  if ["fjt","gilt","mht","nzst","nzt","tvt","wakt","wft"].contains s then return some 43200
  if s == "chast" then return some 45900
  if ["fjst","nzdt","tot"].contains s then return some 46800
  if s == "chadt" then return some 49500
  return none

/-- Historic abbreviations and zone names without punctuation. -/
private def externalZone (s : String) : Bool :=
  ["amst","anast","anat","arst","art","azst","azt","ckt","clt","davt",
   "easst","east","factory","fkst","fkt","gest","get","gyt","iot","irkst",
   "irkt","kgt","kost","krast","krat","lhdt","lint","lkt","localtime","magst",
   "magt","mawt","msk","novst","novt","nut","omsst","omst","petst","pett",
   "posixrules","pyt","sgt","tkt","tmt","ulat","vet","vlast","vlat","volt",
   "yakst","yakt","yekt"].contains s

private def word (p : Parts) (s : String) : Check Parts := do
  if s == "at" || s == "on" then return p
  if s == "t" then
    unless p.complete && !p.label.isSome do return ← bad
    return { p with label := some .time }
  if s == "ad" || s == "bc" then
    if p.bc.isSome then return ← bad
    return { p with bc := some (s == "bc") }
  if s == "am" || s == "pm" then
    if p.pm.isSome then return ← bad
    return { p with pm := some (s == "pm") }
  if ["sun","sunday","mon","monday","tue","tues","tuesday","wed","weds","wednesday",
      "thu","thur","thurs","thursday","fri","friday","sat","saturday"].contains s then
    if p.weekday then return ← bad
    return { p with weekday := true }
  if let some m := monthNumber s then
    let q := { p with month := some m, textMonth := true }
    let some n := p.month | return q
    if p.textMonth || p.day.isSome || n == 0 || n > 31 then return ← bad
    return { q with day := some n }
  if let some z := fixedZone s then return ← p.withZone z
  if s == "allballs" then
    let q ← (← p.withClock 0 0).withZone 0
    return { q with label := p.label }
  if ["infinity","+infinity","-infinity","epoch"].contains s then
    if p.hasDate || p.wall.isSome || p.east.isSome then return ← bad
    let val := if s == "epoch" then Value.finite (dayIndex 1970 1 1)
      else if s == "-infinity" then .past else .future
    return { p with
      special := some val, year := some 1, month := some 1,
      day := some 1, wall := some 0, east := some 0 }
  if ["now","yesterday","today","tomorrow","dst"].contains s then throw none
  if ["j","jd","julian"].contains s then
    if p.label.isSome then return ← bad
    return { p with label := some .julian }
  if ["d","dow","doy","h","isodow","isoyear","m","mm","s","y"].contains s then
    if p.label.isSome then return ← bad
    return { p with label := some .other }
  if externalZone s then return ← p.withZone 0 true
  bad

private def decode (micros : String → Nat) (p : Parts) : Field → Check Parts
  | .date s => dateField micros p s
  | .time s => do
    if p.label.isSome && p.label != some .time then return ← bad
    let (hour, us) ← clock micros s
    p.withClock hour us
  | .zone s => do p.withZone (← zone s.toList)
  | .number s => number micros p s
  | .string s | .special s => word p s

/-- ValidateDate converts an ordinal date through date2j and j2date.
The January year shift and Julian day use signed 32-bit arithmetic.
j2date then uses unsigned 32-bit additions, including its century
correction. A negative Julian day can therefore map back into range. -/
private def ordinalDate (year : Int) (ordinal : Nat) : Int × Nat × Nat :=
  let word : Int := 4294967296
  let y := (year + 4799 + 2147483648) % word - 2147483648
  let century := y.tdiv 100
  let jd := 365 * y - 32167 + y.tdiv 4 - century + century.tdiv 4 +
    (7834 * 14 / 256 : Int) + Int.ofNat ordinal
  let j := ((jd + 32044) % word).toNat
  let centuries := j / 146097
  let extra := j % 146097 * 4 + 3
  let shifted := (j + 60 + centuries * 3 + extra / 146097) % 4294967296
  let day := shifted % 1461
  let part := day * 4 / 1461
  let civilYear := Int.ofNat (shifted / 1461 * 4 + part) - 4800
  let index := (if part == 0 then (day + 306) % 366 else (day + 305) % 365) + 123
  let month := index * 2141 / 65536
  (civilYear, (month + 10) % 12 + 1, index - 7834 * month / 256)

private def calendar (p : Parts) : Check Int := do
  let n := p.year.getD 1
  let m := p.month.getD 1
  let d := p.day.getD 1
  let bc := p.bc == some true
  if n == 0 && (bc || !p.shortYear) then return ← overflow
  let y : Int := if bc then 1 - Int.ofNat n else if p.shortYear then
      Int.ofNat (n + if n < 70 then 2000 else 1900) else Int.ofNat n
  -- ValidateDate checks the converted fields. The unsigned correction
  -- can produce February 29 of a non-leap century for an extreme BC date.
  let (y, m, d) := match p.ordinal with
    | some ordinal => ordinalDate y ordinal
    | none => (y, m, d)
  let days := [31,if leap y then 29 else 28,31,30,31,30,31,31,30,31,30,31]
  if m == 0 || m > 12 || d == 0 || d > days[m-1]?.getD 0 then return ← overflow
  if p.pm.isSome && p.hour > 12 then return ← overflow
  unless p.complete do return ← bad
  if let some j := p.julian then return dayIndex (-4713) 11 24 + Int.ofNat j
  return dayIndex y m d

private def wallTime (p : Parts) : Int :=
  let wall := Int.ofNat (p.wall.getD 0)
  if p.pm == some true && p.hour < 12 then wall + 43200000000
  else if p.pm == some false && p.hour == 12 then wall - 43200000000
  else wall

/-- Stock numeric, civil and POSIX zone offsets are all within eight
days. POSIX offsets may have up to 167 hours, 59 minutes and 60 seconds,
with a further hour for default daylight saving time. -/
def offsetMargin : Int := 8 * 86400000000

/-- Unknown session offsets are kept separate from exact instants.
A scalar can be valid for every offset, yet its ordering relative to
another bound can depend on the session. -/
inductive Bound where
  | exact (value : Value)
  | localTime (wall : Int)
  deriving Repr

private def compareFinite (x y radius : Int) : Check Ordering := do
  if x + radius < y then return .lt
  if y + radius < x then return .gt
  throw none

def order : Bound → Bound → Check Ordering
  | .exact x, .exact y => .ok (compare x y)
  | .localTime x, .localTime y => compareFinite x y (2 * offsetMargin)
  | .exact (.finite x), .localTime y
  | .localTime x, .exact (.finite y) => compareFinite x y offsetMargin
  | .exact .past, _ | _, .exact .future => .ok .lt
  | .exact .future, _ | _, .exact .past => .ok .gt

/-- A strict order returned for two local walls survives every allowed
pair of independent UTC corrections, including different DST offsets. -/
theorem localOrder_lt (a b x y : Int) (hx : x ≤ offsetMargin) (hy : -offsetMargin ≤ y)
    (h : order (.localTime a) (.localTime b) = .ok .lt) : a + x < b + y := by
  simp [order, compareFinite] at h
  split at h
  · omega
  · split at h <;> cases h

theorem localOrder_gt (a b x y : Int) (hx : -offsetMargin ≤ x) (hy : y ≤ offsetMargin)
    (h : order (.localTime a) (.localTime b) = .ok .gt) : a + x > b + y := by
  simp [order, compareFinite] at h
  split at h
  · cases h
  · split at h
    · omega
    · cases h

private def finish (dateOnly zoned assumeUTC : Bool) (p : Parts) : Check Bound := do
  if p.label.isSome then return ← bad
  if let some special := p.special then
    if let .finite d := special then return .exact (.finite (if dateOnly then d else d * 86400000000))
    return .exact special
  let day ← calendar p
  let first := dayIndex (-4713) 11 24
  if dateOnly then
    if day < first || day ≥ dayIndex 5874898 1 1 then return ← overflow
    return .exact (.finite day)
  if day < dayIndex (-4713) 11 1 || day ≥ dayIndex 5874898 1 1 then return ← overflow
  let wall := day * 86400000000 + wallTime p
  if day < dayIndex 2000 1 1 - 1 && wall > dayIndex 2000 1 1 * 86400000000 then return ← overflow
  let lo := first * 86400000000
  let hi := dayIndex 294277 1 1 * 86400000000
  if zoned && ((p.east.isNone && !assumeUTC) || p.dynamic) then
    if wall + offsetMargin < lo || wall - offsetMargin ≥ hi then return ← overflow
    if wall - offsetMargin < lo || wall + offsetMargin ≥ hi then throw none
    return .localTime wall
  let value := wall - (if zoned then p.east.getD 0 * 1000000 else 0)
  if value < lo || value ≥ hi then return ← overflow
  return .exact (.finite value)

def readBound (micros : String → Nat) (dateOnly zoned : Bool) (raw : String)
    (assumeUTC := false) : Check Bound := do
  let fields ← scanFor (!dateOnly) raw
  let p ← fields.foldlM (decode micros) {}
  finish dateOnly zoned assumeUTC p

/-- Exact endpoint input, including signed microsecond ordering. -/
def read (micros : String → Nat) (dateOnly zoned : Bool) (raw : String) : Check Value := do
  let .exact result ← readBound micros dateOnly zoned raw | throw none
  return result

end SQLean.SelectContract.TemporalBound
