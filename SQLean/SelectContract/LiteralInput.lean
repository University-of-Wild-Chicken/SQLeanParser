import SQLean.SelectContract.FloatInput
import SQLean.SelectContract.NumericInput
import SQLean.SelectContract.TemporalBound
import SQLean.SelectContract.RangeLiteral
import SQLean.SelectContract.TsQueryInput
import SQLean.SelectContract.Profile
import SQLean.SelectContract.JsonPathInput

/-! PostgreSQL resolves an unknown string constant by calling the target input
function during analysis. These rules apply to the decoded literal spelling.
Typed TEXT expressions instead have a runtime cast. The stock profile admits
only the represented input formats, and distinguishes an unrepresented format
from a known error. -/
namespace SQLean.SelectContract.LiteralInput

inductive Outcome where
  | accepted
  | refused (sqlstate : String)
  | outside
  deriving BEq, DecidableEq, Repr

private def syntaxError := Outcome.refused "22P02"

private def digit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then c.toLower.toNat - 'a'.toNat + 10
  else 16

private def unsigned (s : String) :=
  if s.startsWith "+" || s.startsWith "-" then (s.drop 1).toString else s

private def inputSpace (c : Char) : Bool :=
  c.isWhitespace || c.toNat == 11 || c.toNat == 12

private def trimInput (s : String) : String :=
  ((s.dropWhile inputSpace).dropEndWhile inputSpace).toString

/-- Integer input permits a single underscore between digits and after a radix
prefix. The negative range has one extra representable value. -/
def integerValue (raw : String) (bits : Nat) : Except String Int := Id.run do
  let s := trimInput raw
  let (base,characters) := match (unsigned s).toLower.toList with
    | '0' :: 'x' :: chars => (16,chars)
    | '0' :: 'o' :: chars => (8,chars)
    | '0' :: 'b' :: chars => (2,chars)
    | chars => (10,chars)
  let mut separator := base == 10
  let mut value := 0
  let bound := 2 ^ (bits - 1)
  for c in characters do
    if c == '_' && !separator then
      separator := true
    else
      let d := digit c
      if d ≥ base then return .error "22P02"
      -- PostgreSQL tests the prefix before multiplying. A final digit
      -- can leave the value just out of range, with trailing junk still
      -- taking precedence over the final signed range test.
      if value > bound / base then return .error "22003"
      value := base * value + d
      separator := false
  if separator || characters.isEmpty then return .error "22P02"
  if value > bound || (value == bound && !s.startsWith "-") then return .error "22003"
  return .ok (if s.startsWith "-" then -Int.ofNat value else Int.ofNat value)

/-- Keep analysis and parameter evaluation on the same input conversion. -/
private def integer (raw : String) (bits : Nat) : Outcome :=
  match integerValue raw bits with
  | .ok _ => .accepted
  | .error state => .refused state

def boolean (raw : String) : Bool :=
  let s := (trimInput raw).toLower
  !s.isEmpty && (["true","false","yes","no"].any (·.startsWith s) || ["0","1","on","of","off"].contains s)

def booleanValue (raw : String) : Option Bool := do
  guard (boolean raw)
  let s := (trimInput raw).toLower
  return "true".startsWith s || "yes".startsWith s || ["1","on"].contains s

theorem booleanValue_supported (s : String) : (booleanValue s).isSome = boolean s := by
  cases h : boolean s <;> simp [booleanValue,h,guard]

/-- uuid_in permits braces and an optional hyphen after each pair of bytes. -/
private def uuid (s : String) : Bool := Id.run do
  let digits := if s.startsWith "{" && s.endsWith "}" then ((s.drop 1).dropEnd 1).toString else s
  let mut count := 0
  let mut separator := false
  for c in digits.toList do
    if c == '-' && count > 0 && count % 4 == 0 && !separator then
      separator := true
    else
      unless digit c < 16 do return false
      count := count + 1
      separator := false
  return count == 32 && !separator

private def byteaEscape : List Char → Bool
  | [] => true
  | '\\' :: '\\' :: rest => byteaEscape rest
  | '\\' :: a :: b :: c :: rest => digit a < 4 && digit b < 8 && digit c < 8 && byteaEscape rest
  | '\\' :: _ => false
  | _ :: rest => byteaEscape rest

private def byteaHex : List Char → Bool
  | [] => true
  | ' ' :: rest | '\n' :: rest | '\r' :: rest | '\t' :: rest => byteaHex rest
  | a :: b :: rest => digit a < 16 && digit b < 16 && byteaHex rest
  | _ => false

private def bytea (s : String) : Outcome :=
  match s.toList with
  | '\\' :: 'x' :: rest => if byteaHex rest then .accepted else .refused "22023"
  | chars => if byteaEscape chars then .accepted else syntaxError

/-- PostgreSQL 16 checks the unpacked decimal exponent against
INT_MAX / 2, then stores a 14-bit display scale and a signed 16-bit
base-10000 weight. Leading zeroes do not count toward the weight.
Even an all-zero mantissa retains its requested fractional scale.
The caller has already checked the unsigned decimal token grammar. -/
def numericFits (raw : String) : Bool := Id.run do
  let parts := raw.toLower.splitOn "e"
  let suffix := parts[1]?.getD ""
  let exponent := (unsigned suffix).toList.foldl
    (fun n c => min 1073741824 (10 * n + digit c)) 0
  if exponent > 1073741823 then return false
  let shift := if suffix.startsWith "-" then -Int.ofNat exponent else Int.ofNat exponent
  let significand := (parts.headD "").splitOn "."
  let whole := significand.headD ""
  let fraction := significand[1]?.getD ""
  if Int.ofNat fraction.length - shift > 16383 then return false
  let digits := whole.toList ++ fraction.toList
  let zeros := (digits.takeWhile (· == '0')).length
  return zeros == digits.length || Int.ofNat whole.length + shift - Int.ofNat zeros ≤ 131072

private def converted : Except (Option String) α → Outcome
  | .ok _ => .accepted
  | .error (some code) => .refused code
  | .error none => .outside

private def fixedDigits (s : String) (width : Nat) := s.length == width && s.toList.all Char.isDigit

private def monthNumber (s : String) : Option Nat := do
  if let some n := s.toNat? then return n
  let names := ["january","february","march","april","may","june","july","august","september","october","november","december"]
  let index ← names.findIdx? (fun month => s == month || s == (month.take 3).toString)
  return index + 1

/-- Calendar dates in the stock ISO, MDY session. Only an initial long year
sets YMD order. In two-digit years AD, 70 starts the previous century. -/
private def calendarFields (s : String) (bc : Bool) : Option (Nat × Nat × Nat) := do
  let (y,m,d) ← if fixedDigits s 8 || fixedDigits s 6 then
      pure ((s.dropEnd 4).toString,((s.dropEnd 2).takeEnd 2).toString,(s.takeEnd 2).toString)
    else do
      let sep ← ["-","/","."," "].find? (s.contains ·)
      let [a,b,c] := (if sep == " " then s.replace ", " " " else s).splitOn sep | none
      -- Six digits in a separate field are decoded as a concatenated
      -- date or clock, even when they would fit the year slot.
      guard (sep != " " || [a,c].all fun v => v.length < 6 || v.toNat?.isNone)
      if a.length ≥ 4 && a.toNat?.isSome then
        if sep == " " && c.toNat?.isNone then pure (a,c,b) else pure (a,b,c)
      else if b.toNat?.isNone then
        guard (a.toNat?.any (· ≤ 31))
        pure (c,b,a)
      else pure (c,a,b)
  guard (y.length == 2 || (y.length ≥ 4 && y.length ≤ 7))
  guard ((m.length ≤ 2 || m.toNat?.isNone) && d.length ≤ 2)
  let year ← y.toNat?
  let year := if y.length == 2 && !bc then year + (if year < 70 then 2000 else 1900) else year
  return (year,← monthNumber m,← d.toNat?)

private def calendar (s : String) (bc : Bool) (timestamp : Bool) : Outcome := Id.run do
  if !bc && s.startsWith "j" && (s.drop 1).toString.toNat?.any (· < 100000000) then return .accepted
  if !bc then
    if let [year,ordinal] := s.splitOn "." then
      if fixedDigits year 4 && fixedDigits ordinal 3 && year.toNat?.any (· > 0) &&
          ordinal.toNat?.any (fun n => 0 < n && n ≤ 365) then return .accepted
  let some (year,month,day) := calendarFields s bc | return .outside
  if year == 0 || month == 0 || month > 12 then return .refused "22008"
  if bc && (year > 4714 || (year == 4714 && month * 100 + day < 1124)) then return .refused "22008"
  if !bc && year > (if timestamp then 294276 else 5874897) then return .refused "22008"
  let leapYear := if bc then year - 1 else year
  let leap := leapYear % 4 == 0 && (leapYear % 100 != 0 || leapYear % 400 == 0)
  let maximum := if month == 2 then (if leap then 29 else 28) else if [4,6,9,11].contains month then 30 else 31
  if day == 0 || day > maximum then return .refused "22008"
  return .accepted

private abbrev intervalRoundEven := TimeFraction.roundEven
private abbrev intervalBinary := TimeFraction.binary
private abbrev clockMicros := TimeFraction.clockMicros

private def clock (s : String) : Outcome := Id.run do
  let [hh,mm,ss] := (match s.splitOn ":" with
    | [h,m] => [h,m,"00"]
    | [t] =>
      let before := (t.splitOn ".").headD ""
      if before.length == 6 || fixedDigits t 4 then
        [(t.take 2).toString,((t.drop 2).take 2).toString,if t.length == 4 then "00" else (t.drop 4).toString]
      else []
    | parts => parts) | return .outside
  let some h := hh.toNat? | return .outside
  let some m := mm.toNat? | return .outside
  let [whole,frac] := (match ss.splitOn "." with | [w] => [w,"0"] | parts => parts) | return .outside
  let some seconds := whole.toNat? | return .outside
  unless hh.length ≤ 2 && mm.length ≤ 2 &&
    whole.length ≤ 2 && !frac.isEmpty && frac.length ≤ 9 && frac.toList.all Char.isDigit do return .outside
  -- Seconds may be exactly 60. A fractional leap second is legal
  -- only when the resulting time still lies within the day.
  let overflow := (h * 3600 + m * 60 + seconds) * 1000000 + clockMicros frac > 86400000000
  if m ≥ 60 || seconds > 60 || decide overflow then
    return .refused "22008"
  return .accepted

/-- Success at the limits of timestamptz is determined after the
zone displacement. The lower instant is inclusive, the upper exclusive.
All quantities are seconds. Subsecond fractions that cannot round up
may be dropped because both thresholds and offsets are integral. -/
def atLimit (lower : Bool) (days wall east : Int) : Bool :=
  let delta := days * 86400 + wall - east
  if lower then decide (0 ≤ delta) else decide (delta < 0)

theorem crossesBoundary (days wall east : Int) :
    atLimit true days wall east = true ↔ ¬ atLimit false days wall east = true := by
  simp [atLimit]

private def wallSeconds (s : String) : Option Int := do
  let [h,m,t] := s.splitOn ":" | none
  guard ([h,m,t].all (fixedDigits · 2) && clock s == .accepted)
  return Int.ofNat ((← h.toNat?) * 3600 + (← m.toNat?) * 60 + (← t.toNat?))

private def displacement (v : String) : Option Int := do
  if v == "pst" then return -28800
  if v == "pdt" then return -25200
  if v == "utc" || v == "gmt" then return 0
  guard (v.startsWith "+" || v.startsWith "-")
  let [h,m] := (match (v.drop 1).toString.splitOn ":" with
    | [h] => [h,"00"]
    | hm => hm) | none
  guard (fixedDigits h 2 && fixedDigits m 2)
  let hours ← h.toNat?
  let mins ← m.toNat?
  guard (hours < 16 && mins < 60)
  let seconds := Int.ofNat (hours * 3600 + mins * 60)
  return if v.startsWith "-" then -seconds else seconds

private def limitDay (day : String) (bc : Bool) : Option (Bool × Int) :=
  match bc, day with
  | true, "4714-11-23" => some (true,-1)
  | true, "4714-11-24" => some (true,0)
  | false, "294276-12-31" => some (false,-1)
  | false, "294277-01-01" => some (false,0)
  | _,_ => none

/-- Stock zone offsets in seconds east of UTC on the two pairs of
boundary dates only. Historical local mean times are not minute-aligned.
The native probe checks both sides of each cutoff for each name. -/
private def limitOffset (lower : Bool) (zone : String) : Option Int :=
  match zone with
  | "msk" => some 10800
  | "europe/moscow" => some (if lower then 9017 else 10800)
  | "europe/prague" => some (if lower then 3464 else 3600)
  | "europe/helsinki" => some (if lower then 5989 else 7200)
  | "america/new_york" => some (if lower then -17762 else -18000)
  | "america/los_angeles" => some (if lower then -28378 else -28800)
  | _ => displacement zone

private def boundary (day t : String) (bc : Bool) : Option Outcome := do
  let (lower,days) ← limitDay day bc
  let compact := !(t.take 6).toString.contains ":"
  let width := if compact then 6 else 8
  let raw := (t.take width).toString
  let tail := (t.drop width).toString
  let frac := if tail.startsWith "." then
      ((tail.drop 1).toString.takeWhile Char.isDigit).toString else ""
  guard (!tail.startsWith "." || (!frac.isEmpty && frac.length ≤ 9))
  let suffix := if frac.isEmpty then tail else (tail.drop (1 + frac.length)).toString
  guard (suffix.startsWith " " || suffix.startsWith "+" || suffix.startsWith "-")
  -- A negative zone following a compact field may be part of a date token.
  guard (!(compact && suffix.startsWith "-" && suffix.contains ":" && frac.isEmpty))
  let offset ← limitOffset lower suffix.trimAsciiStart.toString
  let hhmmss ← if compact then do
      guard (fixedDigits raw 6)
      pure ((raw.take 2).toString ++ ":" ++ ((raw.drop 2).take 2).toString ++ ":" ++
        (raw.takeEnd 2).toString)
    else pure raw
  let wall ← wallSeconds hhmmss
  if !frac.isEmpty && clock (hhmmss ++ "." ++ frac) == .refused "22008" then return .refused "22008"
  return if atLimit lower days (wall + Int.ofNat (clockMicros frac / 1000000)) offset then .accepted else .refused "22008"

/-- Only the stock UTC context may settle a calendar-boundary case that
remained uncertain with a variable session offset. Explicit zones are
handled by the same decoder in both contexts. -/
def utcTimestampLimit (input : String) : Option Outcome := do
  guard (converted (TemporalBound.readBound clockMicros false true input) == .outside)
  let answer := converted (TemporalBound.readBound clockMicros false true input true)
  guard (answer != .outside)
  return answer

private def datedZone (s : String) : Bool :=
  ["america/new_york","america/los_angeles","europe/helsinki","europe/moscow","europe/prague","msk"].contains s

/-- Restrict abbreviation-plus-offset input to the verified POSIX form.
Only acceptance is claimed here. Its offset convention differs from ISO. -/
private def abbreviationZone (s : String) : Bool := Id.run do
  if datedZone s || (displacement s).isSome then return true
  unless ["pst","gmt"].contains (s.take 3).toString do return false
  let tail := (s.drop 3).toString
  if tail.length == 2 && (tail.startsWith "+" || tail.startsWith "-") then
    return fixedDigits (tail.drop 1).toString 1
  return (tail.startsWith "+" || tail.startsWith "-") && (displacement tail).isSome

private def weekdayForm (s : String) : Option Outcome := do
  let (day,mon,d,time,y,z,bc) ← match s.splitOn " " with
    | [w,m,d,t,z,y] => some (w,m,d,t,y,z,false)
    | [w,m,d,t,y,z,"bc"] => some (w,m,d,t,y,z,true)
    | _ => none
  guard (["mon","tue","wed","thu","fri","sat","sun"].contains day &&
    mon.length == 3 && mon.toNat?.isNone && fixedDigits d 2 && fixedDigits y 4)
  let month ← monthNumber mon
  let date := y ++ "-" ++ (if month < 10 then "0" else "") ++ toString month ++ "-" ++ d
  if bc then boundary date (time ++ " " ++ z) true
  else
    guard (y.toNat?.any (· ≥ 1900) && abbreviationZone z)
    let valid := calendar date false true
    if fixedDigits time 6 && valid == .accepted && clock time == .accepted then
      -- With the year still missing this token is read as another date.
      return .refused "22007"
    guard (time.contains ":" || (time.contains "." && fixedDigits (time.take 6).toString 6))
    return if valid != .accepted then valid else clock time

private def timePart (s : String) (hasDate : Bool) : Outcome := Id.run do
  if s == "allballs" then return .accepted
  let raw := (s.dropPrefix "t").toString
  if raw.endsWith "z" then return clock (raw.dropEnd 1).toString
  if let [time,zone] := raw.splitOn " " then
    if ["utc","gmt","pst","pdt","est","cst","mst","msk"].contains zone ||
        (hasDate && datedZone zone) then return clock time
  match (raw.replace "-" "+").splitOn "+" with
  | [t] => return clock t
  | [t,zone] =>
    let [hh,mm] := (match zone.splitOn ":" with
      | [h] => if fixedDigits h 4 then [(h.take 2).toString,(h.drop 2).toString] else [h,"00"]
      | parts => parts) | return .outside
    unless hh.length ≤ 2 && hh.toNat?.isSome && fixedDigits mm 2 do return .outside
    let result := clock t.trimAsciiEnd.toString
    -- A minus after a compact clock can make the entire field a date token.
    let compactNegativeZone := raw.contains "-" && (fixedDigits t 4 || fixedDigits t 6)
    if compactNegativeZone && zone.contains ":" then
      if raw.startsWith (t ++ "-") && result == .accepted &&
          (displacement ("-" ++ zone)).isSome then return .refused "22007"
      return .outside
    if hh.toNat?.any (· > 15) || mm.toNat?.any (· ≥ 60) then
      -- A colon-separated clock validates its minute and second fields
      -- before a later numeric timezone. Compact fields can be delayed.
      if result == .refused "22008" then
        let parts := t.trimAsciiEnd.toString.splitOn ":"
        let minute := parts[1]?.bind String.toNat?
        let second := parts[2]?.bind fun ss => ((ss.splitOn ".").headD "").toNat?
        if minute.any (· ≥ 60) || second.any (· > 60) then return result
        if !hasDate && fixedDigits t 6 then return .refused "22009"
      if result != .accepted then return .outside
      return .refused "22009"
    if compactNegativeZone && s.startsWith "t" && !hasDate then return .refused "22007"
    return result
  | _ => return .outside

/-- Whole timestamp keywords consume the date, time and zone fields
together. Adding a second date or clock reuses an occupied field. -/
private def duplicateTemporalField (s : String) : Bool := Id.run do
  let fields := (s.splitOn " ").filter (!·.isEmpty)
  let whole := ["now","epoch","infinity","+infinity","-infinity"]
  let field := fun (t : String) => whole.contains t ||
    ["today","tomorrow","yesterday"].contains t ||
    (t.toList.head?.any Char.isDigit && (calendarFields t false).isSome) ||
    (t.contains ":" && clock t == .accepted)
  match fields with
  | [a,b] => return (whole.contains a && field b) || (whole.contains b && field a)
  | day :: "j" :: rest =>
    if day == "j" then return rest.length == 1 && rest.all (fixedDigits · 7)
    return !rest.isEmpty && rest.all (· == "j") && (calendarFields day false).isSome
  | _ => return false

private def temporal (s : String) (ty : ScalarType) : Outcome := Id.run do
  let raw := s.trimAscii.toString.toLower
  let timeOnly := ty matches .time _ | .timeTZ _
  let relative := ["today","tomorrow","yesterday"]
  if !timeOnly then
    let zoned := ty matches .timestampTZ _
    let decoded := converted (TemporalBound.readBound clockMicros (ty == .date) zoned s)
    if decoded != .outside then return decoded
    -- A deferred local offset near a limit must stay conditional.
    -- Only revisit forms that need relative dates or named zone rules.
    let words := raw.splitOn " "
    unless words.any (fun w => w == "now" || w == "dst" || relative.contains w || datedZone w) do
      return .outside
    if relative.contains raw then return .accepted
  if raw == "now" || (timeOnly && raw == "allballs") then return .accepted
  if raw.isEmpty || raw.toList.all Char.isAlpha || raw.startsWith "not " || raw.startsWith "not-" then return .refused "22007"
  if !timeOnly then
    if ty matches .timestampTZ _ then
      if let some result := weekdayForm raw then return result
    if duplicateTemporalField raw then return .refused "22007"
    if let [day,time,"met","dst"] := raw.splitOn " " then
      if day.length == 10 && day.contains "-" && calendar day false true == .accepted &&
          clock time == .accepted then return .accepted
  if timeOnly then
    if raw.startsWith "t" then
      let short := ((raw.drop 1).toString.replace "-" "+").splitOn "+"
      match short with
      | [h] => if fixedDigits h 2 then return .refused "22007"
      | [h,zone] =>
        if fixedDigits h 2 && fixedDigits zone 2 && zone.toNat?.any (· ≤ 15) then
          return .refused "22007"
      | _ => pure ()
    if let [time,zone] := raw.splitOn " " then
      if zone != "msk" && datedZone zone then
        match clock (time.dropPrefix "t").toString with
        | .accepted => return .refused "22007"
        | .refused e => return .refused e
        | .outside => pure ()
    let result := timePart raw false
    if result != .outside then return result
  let bc := raw.endsWith " bc"
  let text := if bc || raw.endsWith " ad" then (raw.dropEnd 3).toString else raw
  if !timeOnly then
    let result := calendar text bc (ty != .date)
    if result != .outside then return result
    -- A separate zone token can qualify a calendar date at midnight.
    if let [date,zone] := text.splitOn " " then
      if ["utc","gmt"].contains zone then return calendar date bc (ty != .date)
  let [day,t] := (match text.splitOn " " with
    | [date,time,zone] => [date,time ++ " " ++ zone]
    | [_] => if timeOnly then [] else text.splitOn "t"
    | parts => parts) | return .outside
  let clockText := ((t.replace "-" "+").splitOn "+").headD ""
  let compact := !clockText.contains ":"
  if !timeOnly && !bc then
    if relative.contains day then
      let r := timePart t true
      if compact && r == .refused "22008" then return .outside
      return r
    if relative.contains t then
      if fixedDigits day 6 then return .refused "22007"
      return timePart day true
  if timeOnly then
    let namedZone := (t.splitOn " ").getLast?.any fun z => z != "msk" && datedZone z
    if day.toNat?.isSome || (t.startsWith "t" && !namedZone) then return .outside
    if compact && timePart t true == .refused "22007" &&
        calendar day false false == .accepted then return .refused "22007"
    if !namedZone && compact && calendar day false false == .accepted &&
        ((day.splitOn "-").length == 3) then
      let compactField := (clockText.splitOn " ").headD ""
      let whole := (compactField.splitOn ".").headD ""
      if fixedDigits whole 6 && timePart t true == .accepted &&
          !(t.contains "-" && fixedDigits clockText 6) then
        -- DecodeTimeOnly admits an initial date only if the next
        -- field is a colon clock or the last field is a date token.
        return .refused "22007"
    if !namedZone && !day.startsWith "j" &&
        ((day.splitOn ".").length == 2 ||
         (compact && !(t.contains "-" && (fixedDigits clockText 4 || fixedDigits clockText 6)))) then
      return .outside
  if ty matches .timestampTZ _ then
    if let some result := boundary day t bc then return result
  let date := calendar day bc (ty != .date)
  let wallTime := timePart t true
  -- Even the adjacent out-of-range local day can shift back into
  -- range. Never reject it on the calendar check alone.
  if ty matches .timestampTZ _ then
    if (limitDay day bc).isSome then
      if compact && wallTime == .refused "22008" then return .outside
      if wallTime == .accepted then return .outside
      return wallTime
  if date != .accepted then
    if date != .outside && wallTime == .refused "22009" then return wallTime
    if wallTime == .outside then return .outside
    return date
  if !timeOnly && compact && wallTime == .refused "22008" then return .outside
  if day.startsWith "294276" then
    -- At the upper boundary, an offset or a carry into the next day
    -- can overflow. An explicit UTC clock before midnight cannot.
    let utc := t.endsWith " utc"
    let wall := (t.dropSuffix " utc").toString
    if !bc && (utc || ty == .timestamp []) && (day.splitOn "-").length == 3 &&
        wall.length == 8 && (wall.splitOn ":").all (fixedDigits · 2) &&
        !wall.startsWith "24:" && wall != "23:59:60" && clock wall == .accepted then return .accepted
    return .outside
  if bc && day.startsWith "4714" then
    -- The calendar guard has already excluded days before Julian day
    -- zero. An unzoned wall clock cannot shift the result backwards.
    if ty == .timestamp [] && (day.splitOn "-").length == 3 &&
        t.length == 8 && (t.splitOn ":").all (fixedDigits · 2) then return wallTime
    return .outside
  return wallTime

private def intervalUnit (s : String) : Option (Nat × Int) :=
  match s with
  | "mil" | "mils" | "millennia" | "millennium" | "millenniums" => some (0,12000)
  | "c" | "cent" | "century" | "centuries" => some (1,1200)
  | "dec" | "decs" | "decade" | "decades" => some (2,120)
  | "y" | "yr" | "yrs" | "year" | "years" => some (3,12)
  | "mon" | "mons" | "month" | "months" => some (4,1)
  | "w" | "week" | "weeks" => some (5,7)
  | "d" | "day" | "days" => some (6,1)
  | "h" | "hr" | "hrs" | "hour" | "hours" => some (7,3600000000)
  | "m" | "min" | "mins" | "minute" | "minutes" => some (8,60000000)
  | "s" | "sec" | "secs" | "second" | "seconds" => some (9,1000000)
  | "ms" | "msec" | "msecond" | "mseconds" | "msecs" | "millisecond" | "milliseconds" => some (10,1000)
  | "us" | "usec" | "usecond" | "useconds" | "usecs" | "microsecond" | "microseconds" => some (11,1)
  | _ => none

/-- A decimal fraction scaled like AdjustFractMicroseconds. Its conversion
to an integer rounds exact half-microseconds toward zero. -/
private def intervalMicros (n d scale : Nat) : Nat :=
  let (a,b) := intervalBinary (n * scale) d
  a / b + (if 2 * (a % b) > b then 1 else 0)

/-- Keep signed magnitude and fraction separate. ISO reads the entire
decimal through strtod, whereas ordinary fields read the integer with
strtoi64 and only the fraction with strtod. A clock owns the entire time
mask even when some fields were omitted. -/
private structure IntervalField where
  unit : Nat
  factor : Int
  sign : Int
  whole : Nat
  fraction : Nat := 0
  denominator : Nat := 1
  isClock : Bool := false

private def intervalField (iso : Bool) (word unit : String) : Option IntervalField := do
  let (kind, factor) ← intervalUnit unit
  guard (!iso || !word.startsWith "+")
  let (mantissa,exponent) ← match (unsigned word).toLower.splitOn "e" with
    | [m] => some (m, (0 : Int))
    | [m,e] => do
      guard (iso && !e.startsWith "+-")
      let power ← (e.dropPrefix "+").toString.toInt?
      guard (power.natAbs ≤ 100)
      pure (m,power)
    | _ => none
  let (a,b) ← match mantissa.splitOn "." with
    | [a] => some (a,"")
    | [a,b] => some (a,b)
    | _ => none
  guard (!a.isEmpty || (iso && !b.isEmpty))
  let whole ← if a.isEmpty then some 0 else a.toNat?
  let frac ← if b.isEmpty then some 0 else b.toNat?
  let sign : Int := if word.startsWith "-" then -1 else 1
  let scale := 10^b.length
  if !iso then
    let (n,d) := intervalBinary frac scale
    return {unit := kind, factor, sign, whole, fraction := n, denominator := d}
  let numerator := (whole * scale + frac) * 10^exponent.toNat
  let denominator := scale * 10^(-exponent).toNat
  guard (numerator ≤ 1000000000000001 * denominator)
  let (n,d) := intervalBinary numerator denominator
  guard (n ≤ 1000000000000000 * d)
  return {unit := kind, factor, sign, whole := n / d, fraction := n % d, denominator := d}

/-- Decode one side of the ISO date/time separator. A trailing number
without a designator uses the basic or extended alternative syntax. -/
private def isoIntervalPart (time : Bool) (s : String) : Option (List IntervalField) := do
  let mut fields := []
  let mut number := ""
  for ch in s.toList do
    if ch.isDigit || ['-','+','.',':','e','E'].contains ch then
      number := number.push ch
    else
      let unit ← match time, ch with
        | false, 'Y' => some "year"
        | false, 'M' => some "month"
        | false, 'W' => some "week"
        | false, 'D' => some "day"
        | true, 'H' => some "hour"
        | true, 'M' => some "minute"
        | true, 'S' => some "second"
        | _, _ => none
      fields := (← intervalField true number unit) :: fields
      number := ""
  if number.isEmpty then return fields.reverse
  guard fields.isEmpty
  let units := if time then ["hour","minute","second"] else ["year","month","day"]
  let chunks := if time then number.splitOn ":" else
    match (number.dropPrefix "-").toString.splitOn "-" with
    | first :: rest => (if number.startsWith "-" then "-" ++ first else first) :: rest
    | [] => []
  guard (!chunks.isEmpty && chunks.length ≤ 3)
  let width := ((unsigned number).toList.takeWhile Char.isDigit).length
  if chunks.length == 1 && width == (if time then 6 else 8) then
    let f ← intervalField true number (if time then "second" else "day")
    let values := [f.whole / 10000, f.whole / 100 % 100, f.whole % 100]
    for (unit, whole) in units.zip values do
      let (kind, factor) ← intervalUnit unit
      fields := {unit := kind, factor, sign := f.sign, whole} :: fields
    -- DecodeISO8601Interval scales a basic time's fraction by one.
    return fields.reverse ++ [{f with whole := 0, unit := if time then 11 else 6, factor := 1}]
  (chunks.zip units).mapM fun (value,unit) => intervalField true value unit

private def isoIntervalFields (raw : String) : Option (List IntervalField) := do
  let data := (raw.drop 1).toString
  if !data.isEmpty && data.toList.all (· == 'T') then return []
  match data.splitOn "T" with
  | [date] => do
    guard (!date.isEmpty)
    isoIntervalPart false date
  | [date,time] => return (← isoIntervalPart false date) ++ (← isoIntervalPart true time)
  | _ => none

private def fitsInterval (n : Int) (bound : Int) := -bound ≤ n && n < bound

private def intervalLastUnit : ScalarType → String
  | .intervalRange .year _ => "year"
  | .intervalRange .month _ | .intervalRange .yearToMonth _ => "month"
  | .intervalRange .day _ => "day"
  | .intervalRange .hour _ | .intervalRange .dayToHour _ => "hour"
  | .intervalRange .minute _ | .intervalRange .hourToMinute _ | .intervalRange .dayToMinute _ => "minute"
  | _ => "second"

/-- DecodeTimeForInterval accumulates a positive int64 before applying
a leading sign. A failed signed clock falls through to the numeric token
parser, where the colon is invalid. -/
private def intervalClock (ty : ScalarType) (word : String) : Except Outcome IntervalField := do
  let raw := unsigned word
  let parts := raw.splitOn ":"
  let some first := (parts.headD "").toNat? | throw .outside
  if first > 9223372036854775807 then
    if word.startsWith "-" && first == 9223372036854775808 then throw (.refused "22007")
    throw (.refused "22015")
  let [hh,mm,ss] := (match parts with
    | [h,m] => if m.contains "." || (ty matches .intervalRange .minuteToSecond _) then
        ["0",h,m] else [h,m,"0"]
    | parts => parts) | throw .outside
  let some h := hh.toNat? | throw .outside
  let signed := word != raw
  let overflow := Outcome.refused (if signed then "22007" else "22015")
  if let [a,b] := mm.splitOn "." then
    if a.toNat?.any (· < 2147483648) && b.toList.all Char.isDigit then throw (.refused "22007")
  let some m := mm.toNat? | throw .outside
  let [sec,frac] := (match ss.splitOn "." with
    | [s] => [s,""]
    | parts => parts) | throw .outside
  let some seconds := sec.toNat? | throw .outside
  let some fraction := if frac.isEmpty then some 0 else frac.toNat? | throw .outside
  if m ≥ 60 || seconds > 60 then throw overflow
  let (n,d) := intervalBinary fraction (10^frac.length)
  let (a,b) := intervalBinary (n * 1000000) d
  let micros := ((h * 60 + m) * 60 + seconds) * 1000000 + intervalRoundEven a b
  if micros > 9223372036854775807 then throw overflow
  let sign : Int := if word.startsWith "-" then -1 else 1
  return {unit := 11, factor := 1, sign, whole := micros, isClock := true}

/-- ParseDateTime separates units from numeric tokens and starts a new
field after an unsigned decimal. Thus "1.5:02:03" has a day and a clock,
while "1:02.5:03" is a single malformed clock. -/
private def intervalWords (s : String) : Option (List String) := do
  let mut words := []
  let mut sign := ""
  for tok in (s.toLower.splitOn " ").filter (!·.isEmpty) do
    if tok == "@" && sign.isEmpty then continue
    guard (sign.isEmpty || tok.toList.head?.any Char.isDigit)
    if tok == "-" || tok == "+" then
      sign := tok
      continue
    let word := sign ++ tok
    sign := ""
    let chars := word.toList
    let value := String.ofList (chars.takeWhile (!·.isAlpha))
    let suffix := (word.drop value.length).toString
    -- Reject unrepresented tokenizations before considering an overflow
    -- farther to the right. ParseDateTime runs before DecodeInterval.
    guard (suffix.isEmpty || (intervalUnit suffix).isSome)
    if !value.isEmpty then
      let body := (unsigned value).toList
      guard (body.head?.any Char.isDigit && body.all (fun c => c.isDigit || ['-',':','.'].contains c))
    if !value.isEmpty && !suffix.isEmpty then
      guard (!value.endsWith "." || word.startsWith "-" || word.startsWith "+")
      words := suffix :: value :: words
    else if let [d,m,sec] := word.splitOn ":" then
      if let [a,b] := d.splitOn "." then
        guard (a.toNat?.isSome && b.toNat?.isSome && m.toNat?.isSome)
        words := (m ++ ":" ++ sec) :: d :: words
      else words := word :: words
    else words := word :: words
  guard (sign.isEmpty && !words.isEmpty && words.length ≤ 24)
  return words

private def ordinaryIntervalFields (ty : ScalarType) (s : String) (ago : Bool) :
    Except Outcome (List IntervalField) := do
  let some words := intervalWords s | throw .outside
  let mut fields := []
  let mut unit := intervalLastUnit ty
  let mut pending := false
  for word in words do
    if (intervalUnit word).isSome then
      if pending then throw .outside
      unit := word
      pending := true
      continue
    if word.contains ":" then
      if pending then throw .outside
      match intervalClock ty word with
      | .ok f => fields := f :: fields
      | .error e => throw (if fields.isEmpty then e else .outside)
      unit := "day"
    else if let [y,m] := (unsigned word).splitOn "-" then
      let some year := y.toNat? | throw .outside
      let some month := m.toNat? | throw .outside
      if month ≥ 12 then throw (if fields.isEmpty then .refused "22015" else .outside)
      let sign : Int := if word.startsWith "-" then -1 else 1
      fields := {unit := 4, factor := 1, sign, whole := year * 12 + month} :: fields
      unit := "month"
    else
      let some f := intervalField false word unit | throw .outside
      -- AGO supplies no default unit to a preceding bare number.
      if ago && !pending && fields.isEmpty then
        if !fitsInterval (f.sign * Int.ofNat f.whole) 9223372036854775808 then throw (.refused "22015")
        throw (.refused "22007")
      fields := f :: fields
      if f.unit == 7 then unit := "day"
    pending := false
  if pending then throw .outside
  return fields.reverse

/-- PostgreSQL 16 datetime.c decodes ordinary fields right to left and ISO
designators left to right. Its temporary years, months and days are int32,
the time is int64. Only the final interval combines years with months. -/
private def explicitInterval (raw : String) (ty : ScalarType) : Option Outcome := do
  guard (raw.utf8ByteSize ≤ 100)
  let iso := raw.startsWith "P"
  let ago := raw.toLower.endsWith " ago"
  let mut fields := []
  if iso then
    -- No digit before or after the first decimal point. ParseDateTime
    -- cannot treat the single P-prefixed token as an ordinary interval.
    if raw.startsWith "P." && !(raw.toList[2]?).any Char.isDigit &&
        raw.toList.all (fun c => c.isAlphanum || ['.',':','-','+'].contains c) then
      return .refused "22007"
    fields ← isoIntervalFields raw
  else
    let text := if ago then (raw.dropEnd 4).toString else raw
    match ordinaryIntervalFields ty text ago with
    | .ok values => fields := values
    | .error .outside => none
    | .error e => return e
  let mut years : Int := 0
  let mut months : Int := 0
  let mut days : Int := 0
  let mut micros : Int := 0
  let mut seen : List Nat := []
  let overflow := Outcome.refused "22015"
  for f in fields do
    let value := f.sign * Int.ofNat f.whole
    let n := f.fraction
    let d := f.denominator
    let unit := f.unit
    let scale := f.factor
    let mut extra : Int := 0
    if unit < 4 then
      let y := value * (scale / 12)
      if !fitsInterval y 2147483648 then return overflow
      years := years + y
      let (a,b) := intervalBinary (n * (scale.toNat / 12)) d
      let (a,b) := intervalBinary (a * 12) b
      months := months + f.sign * Int.ofNat (intervalRoundEven a b)
    else if unit < 7 then
      if unit == 4 then
        months := months + value
        if !fitsInterval value 2147483648 then return overflow
      else
        let wholeDays := value * scale
        if !fitsInterval wholeDays 2147483648 then return overflow
        days := days + wholeDays
        if !fitsInterval days 2147483648 then return overflow
      let (a,b) := if unit == 6 then (n,d) else
        intervalBinary (n * (if unit == 4 then 30 else scale.toNat)) d
      if unit != 6 then days := days + f.sign * Int.ofNat (a / b)
      let fraction := if unit == 6 then a else a % b
      extra := f.sign * Int.ofNat (intervalMicros fraction b 86400000000)
    else
      let delta := value * scale
      if !fitsInterval delta 9223372036854775808 then return overflow
      micros := if f.isClock then delta else micros + delta
      if !fitsInterval micros 9223372036854775808 then return overflow
      extra := f.sign * Int.ofNat (intervalMicros n d scale.toNat)
    micros := micros + extra
    if !fitsInterval years 2147483648 || !fitsInterval months 2147483648 ||
        !fitsInterval days 2147483648 || !fitsInterval micros 9223372036854775808 then return overflow
    if !iso then
      let mask := if f.isClock then [7,8,9,10,11] else if unit == 9 && n != 0 then [9,10,11] else [unit]
      if mask.any seen.contains then return .refused "22007"
      seen := mask ++ seen
  if ago && (years == -2147483648 || months == -2147483648 || days == -2147483648 ||
      micros == -9223372036854775808) then return overflow
  let total := years * 12 + months
  -- The interval_in final conversion uses datetime_field_overflow,
  -- whereas the preceding DecodeInterval additions use interval overflow.
  if !fitsInterval (if ago then -total else total) 2147483648 then return .refused "22008"
  return .accepted

private def interval (s : String) (ty : ScalarType) : Outcome := Id.run do
  let raw := s.trimAscii.toString
  if raw.startsWith "P" && s != raw then
    -- The ISO fallback parses the original string and skips no whitespace.
    if explicitInterval raw ty == some .accepted then return .refused "22007"
    return .outside
  if let some result := explicitInterval raw ty then return result
  if raw.toList.all (fun c => c.isAlpha || c == '-' || c.isWhitespace) then
    return .refused "22007"
  return .outside

private def jsonSpace (c : Char) := [' ','\t','\n','\r'].contains c

/-- JSON keeps Unicode escapes as written. JSONB converts them, and so needs
a surrogate-pair check and cannot store an escaped NUL. -/
private def quotedJson (binary : Bool) (pending : Bool) : List Char → Except Outcome (List Char)
  | '\\' :: 'u' :: a :: b :: c :: d :: rest => do
    unless [a,b,c,d].all (digit · < 16) do throw syntaxError
    let code := ((digit a * 16 + digit b) * 16 + digit c) * 16 + digit d
    if binary then
      if code == 0 then throw (.refused "22P05")
      if pending != (code ≥ 0xdc00 && code ≤ 0xdfff) then throw syntaxError
    quotedJson binary (binary && code ≥ 0xd800 && code ≤ 0xdbff) rest
  | '\\' :: c :: rest => do
    unless !pending && ['"','\\','/','b','f','n','r','t'].contains c do throw syntaxError
    quotedJson binary false rest
  | '"' :: rest => if pending then .error syntaxError else .ok rest
  | c :: rest => if pending || c.toNat < 32 then .error syntaxError else quotedJson binary false rest
  | [] => .error syntaxError

private def jsonNumber (binary : Bool) (chars : List Char) : Except Outcome (List Char) := do
  let mantissa := if chars.head? == some '-' then chars.drop 1 else chars
  let digits := mantissa.takeWhile Char.isDigit
  if digits.isEmpty || (digits.head? == some '0' && digits.length > 1) then throw syntaxError
  let mut rest := mantissa.dropWhile Char.isDigit
  let mut places := 0
  if rest.head? == some '.' then
    rest := rest.drop 1
    places := (rest.takeWhile Char.isDigit).length
    if places == 0 then throw syntaxError
    rest := rest.dropWhile Char.isDigit
  if rest.head?.any (·.toLower == 'e') then
    rest := rest.drop 1
    if rest.head?.any (fun c => c == '-' || c == '+') then rest := rest.drop 1
    let exp := rest.takeWhile Char.isDigit
    if exp.isEmpty then throw syntaxError
    -- With at most 100000 integral digits below, a four-digit exponent
    -- cannot exceed NUMERIC's 131072 integral digits. Reserve sufficient
    -- fractional scale even for a negative exponent.
    if binary && (exp.length > 4 || (exp.length == 4 && places > 6384)) then throw .outside
    rest := rest.dropWhile Char.isDigit
  if binary && (digits.length > 100000 || places > 10000) then throw .outside
  return rest

private inductive JsonStep where
  | value | entry (object : Bool) | separator (object : Bool)

/-- A stack of expected tokens distinguishes the first (possibly empty) list
from the nonempty tail after a comma. Depth exhaustion defers the input. -/
private def jsonSteps (binary : Bool) : Nat → List JsonStep → List Char → Outcome
  | 0,_,_ => .outside
  | fuel+1,steps,source => Id.run do
    let chars := source.dropWhile jsonSpace
    let step :: tail := steps | return if chars.isEmpty then .accepted else syntaxError
    match step,chars with
    | .value,'n' :: 'u' :: 'l' :: 'l' :: rest
    | .value,'t' :: 'r' :: 'u' :: 'e' :: rest
    | .value,'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => return jsonSteps binary fuel tail rest
    | .value,'"' :: rest =>
      match quotedJson binary false rest with
      | .ok rest => return jsonSteps binary fuel tail rest
      | .error e => return e
    | .value,c :: rest =>
      if c == '{' || c == '[' then
        let object := c == '{'
        let inner := rest.dropWhile jsonSpace
        if inner.head? == some (if object then '}' else ']') then return jsonSteps binary fuel tail (inner.drop 1)
        return jsonSteps binary fuel (.entry object :: tail) inner
      match jsonNumber binary chars with
      | .ok rest => return jsonSteps binary fuel tail rest
      | .error e => return e
    | .entry true,'"' :: rest =>
      match quotedJson binary false rest with
      | .error e => return e
      | .ok afterKey =>
        let ':' :: value := afterKey.dropWhile jsonSpace | return syntaxError
        return jsonSteps binary fuel (.value :: .separator true :: tail) value
    | .entry false,_ => return jsonSteps binary fuel (.value :: .separator false :: tail) chars
    | .separator object,',' :: rest => return jsonSteps binary fuel (.entry object :: tail) rest
    | .separator true,'}' :: rest | .separator false,']' :: rest => return jsonSteps binary fuel tail rest
    | _,_ => return syntaxError

def bitDigits (s : String) : Bool :=
  let binary := fun (c : Char) => c == '0' || c == '1'
  match s.toList with
  | 'x' :: rest | 'X' :: rest => rest.all (fun c => c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f'))
  | 'b' :: rest | 'B' :: rest => rest.all binary
  | cs => cs.all binary

/-- Names installed by the stock PostgreSQL 16 initdb. Only simple unquoted
names are recognized here. Dictionary or configuration names visible through a
different search path require a catalog witness. -/
def stockSearchLanguages : List String :=
  ["arabic","armenian","basque","catalan","danish","dutch","english","finnish","french",
   "german","greek","hindi","hungarian","indonesian","irish","italian","lithuanian","nepali",
   "norwegian","portuguese","romanian","russian","serbian","spanish","swedish","tamil",
   "turkish","yiddish"]

private def searchObject (dictionary : Bool) (s : String) : Outcome :=
  let name := (s.toLower.dropPrefix "pg_catalog.").toString
  if name == "simple" || stockSearchLanguages.any (fun lang =>
      name == if dictionary then lang ++ "_stem" else lang) then .accepted
  else .outside

private def rangeInteger (bits : Nat) (s : String) : RangeLiteral.Check Int :=
  (integerValue s bits).mapError some

private def intBounds (bits : Nat) :=
  RangeLiteral.evaluate (rangeInteger bits) compare
    (fun n => if n == (2 : Int) ^ (bits - 1) - 1 then some "22003" else none)

/-- Endpoints are converted left to right even if one has no session-
independent UTC instant. A missing opposite bound requires no ordering,
and two identical inputs have identical offsets within one statement. -/
private def zonedBounds (span : RangeLiteral.Bounds) : RangeLiteral.Check Unit := do
  let read := fun s => TemporalBound.readBound clockMicros false true s
  let lo ← span.lower.mapM read
  let hi ← span.upper.mapM read
  let (some x, some y) := (lo, hi) | return ()
  let order ← if span.lower == span.upper then pure .eq else TemporalBound.order x y
  RangeLiteral.validate order span.leftInclusive span.rightInclusive none none

private def rangeValue (ty : ScalarType) (raw : String) : Outcome := Id.run do
  let some single := ty.singleRange? | return .outside
  let check : RangeLiteral.Bounds → RangeLiteral.Check Unit ← match single with
    | .catalogAtom .int4range => pure (intBounds 32)
    | .catalogAtom .int8range => pure (intBounds 64)
    | .catalogAtom .numrange =>
      pure (RangeLiteral.evaluate NumericInput.read NumericInput.compareNumber (fun _ => none))
    | .catalogAtom .daterange =>
      pure (RangeLiteral.evaluate (TemporalBound.read clockMicros true false) compare
        TemporalBound.dateSuccessor)
    | .catalogAtom .tstzrange => pure zonedBounds
    | .catalogAtom .tsrange =>
      pure (RangeLiteral.evaluate (TemporalBound.read clockMicros false false) compare (fun _ => none))
    | _ => return .outside
  return match RangeLiteral.run ty.rangeSubtype?.isNone raw check with
  | .ok () => .accepted
  | .error (some code) => .refused code
  | .error none => .outside

private def searchSyntax : Option (Except String Unit) → Outcome
  | some (.ok ()) => .accepted
  | some (.error code) => .refused code
  | none => .outside

/-- The vector input routines scan decimal members separated by spaces.
Neither uses PostgreSQL's brace-delimited array grammar. A negative OID fits
when its sign-extended value is representable as a signed 32-bit integer. -/
private def vectorInput (oid : Bool) (raw : String) : Outcome := Id.run do
  if raw.utf8ByteSize > 4096 then return .outside
  for word in raw.splitOn " " do
    if word.isEmpty then continue
    let s := unsigned word
    if s.isEmpty || !s.toList.all Char.isDigit then return .outside
    let some n := s.toNat? | return .outside
    let limit := if word.startsWith "-" then (if oid then 2147483648 else 32768)
      else (if oid then 4294967295 else 32767)
    if n > limit then return .refused "22003"
  return .accepted

private def hexGroup (s : String) (lo hi : Nat) : Bool :=
  lo ≤ s.length && s.length ≤ hi && s.toList.all (fun c => digit c < 16)

private def inetV4 (s : String) : Bool := Id.run do
  let ip :: suffix := s.splitOn "/" | return false
  let octets := ip.splitOn "."
  unless octets.length == 4 && octets.all (fun n => n.length ≤ 3 &&
      (n.length == 1 || !n.startsWith "0") && n.toNat?.any (· < 256)) do return false
  return match suffix with
  | [] => true
  | [mask] => mask.length ≤ 2 && mask.toNat?.any (· ≤ 32)
  | _ => false

/-- Representable decimal amounts in the pinned C locale. Other currencies,
grouping and values near the rounding boundary need further input rules. -/
private def decimalMoney (s : String) : Bool :=
  let digits := (unsigned s).splitOn "."
  match digits with
  | [whole] => whole.length ≤ 16 && whole.toNat?.isSome
  | [whole,frac] => whole.length ≤ 16 && whole.toNat?.isSome && frac.length ≤ 2 && frac.toNat?.isSome
  | _ => false

/-- Scalar oidin uses base-zero conversion. In particular a leading
zero selects octal. Binary prefixes and wraparound near ULONG_MAX
depend on the C library and machine word size. Leave those forms open. -/
private def objectId (raw : String) : Outcome := Id.run do
  if raw.utf8ByteSize > 4096 then return .outside
  let s := trimInput raw
  let (base, digits) := match (unsigned s).toLower.toList with
    | '0' :: 'x' :: rest => (16, rest)
    | '0' :: 'b' :: _ => (2, [])
    | '0' :: rest => (8, '0' :: rest)
    | rest => (10, rest)
  if base == 2 then return .outside
  if digits.isEmpty then return syntaxError
  let mut n := 0
  for c in digits do
    let d := digit c
    if d ≥ base then
      if n > 4294967295 then return .outside
      return syntaxError
    n := n * base + d
    if n > 18446744073709551615 then return .refused "22003"
  if n ≥ 18446744069414584321 then return .outside
  if n > (if s.startsWith "-" then 2147483648 else 4294967295) then return .refused "22003"
  return .accepted

private def scalar (ty : ScalarType) (s : String) : Outcome :=
  match ty with
  | .catalogAtom .oid => objectId s
  | .catalogAtom .xid8 =>
    -- xid8in reads a base-zero uint64. A leading zero could mean octal.
    if s == "0" then .accepted
    else if s.startsWith "0" || s.length > 100 then .outside
    else match s.toNat? with
      | some n => if n < 18446744073709551616 then .accepted else .refused "22003"
      | none => .outside
  | .catalogAtom .int2vector => vectorInput false s
  | .catalogAtom .oidvector => vectorInput true s
  | .catalogAtom .internalChar => .accepted
  | .catalogAtom .pgLsn => match s.splitOn "/" with
    | [hi,lo] => if hexGroup hi 1 8 && hexGroup lo 1 8 then .accepted else .outside
    | _ => .outside
  | .catalogAtom .macaddr | .catalogAtom .macaddr8 =>
    let groups := s.splitOn ":"
    if (groups.length == 6 || (ty == .catalogAtom .macaddr8 && groups.length == 8)) &&
       groups.all (fun part => hexGroup part 2 2) then .accepted else .outside
  | .catalogAtom .inet => if inetV4 s then .accepted else .outside
  | .catalogAtom .money => if decimalMoney s then .accepted else .outside
  | .catalogAtom .regtype =>
    if ["varchar","bpchar","int2","int4","int8","int4range","text","bool","oid"].contains s
    then .accepted else .outside
  | .catalogAtom .jsonpath => if JsonPathInput.accepted s then .accepted else .outside
  | .catalogAtom .tsquery => searchSyntax (TsQueryInput.check s)
  | .catalogAtom .tsvector => searchSyntax (TsQueryInput.vector s)
  | .catalogAtom .regconfig => searchObject false s
  | .catalogAtom .regdictionary => searchObject true s
  | .smallInt => integer s 16 | .int32 => integer s 32 | .int64 => integer s 64
  | .bit _ | .varbit _ => if bitDigits s then .accepted else syntaxError
  | .uuid => if uuid s then .accepted else syntaxError
  | .bool => if boolean s then .accepted else syntaxError
  | .real | .doublePrecision => converted (FloatInput.read (ty == .real) s)
  | .numeric _ | .negativeScaleNumeric .. => converted (NumericInput.read s)
  | .date | .time _ | .timeTZ _ | .timestamp _ | .timestampTZ _ => temporal s ty
  | .interval _ | .intervalRange .. => interval s ty
  | .json | .jsonb => jsonSteps (ty == .jsonb) 4096 [.value] s.toList
  | .bytea => bytea s
  | .text | .name | .varchar _ | .char _ => .accepted
  | _ => if ty.singleRange?.isSome then rangeValue ty s else .outside

private def quotedField : List Char → List Char → Except Outcome (String × List Char)
  | [],_ => .error syntaxError
  | '"' :: rest,acc => .ok (String.ofList acc.reverse,rest.dropWhile inputSpace)
  | '\\' :: c :: rest,acc => quotedField rest (c :: acc)
  | c :: rest,acc => quotedField rest (c :: acc)

/-- In a text array, escaped delimiters are scalar data. In particular
an escaped opening brace cannot begin a subarray. -/
private def escapedTextTail : List Char → Except Outcome (List Char)
  | [] => .error syntaxError
  | '\\' :: _ :: rest => escapedTextTail rest
  | ',' :: rest => .ok (',' :: rest)
  | '}' :: rest => .ok ('}' :: rest)
  | '{' :: _ | '"' :: _ => .error syntaxError
  | _ :: rest => escapedTextTail rest

private def arrayField (ty : ScalarType) (input : List Char) : Except Outcome (List Char) := do
  let (s,rest) ← match input with
    | '"' :: chars => quotedField chars []
    | _ => do
      let chars := input.takeWhile fun c => c != ',' && c != '}'
      if chars.contains '\\' then
        if ty == .text then return ← escapedTextTail input
        throw .outside
      if chars.isEmpty || chars.contains '{' || chars.contains '"' then throw syntaxError
      let text := trimInput (String.ofList chars)
      if text.toLower == "null" then return input.drop chars.length
      pure (text,input.drop chars.length)
  match scalar ty.unmodified s with
  | .accepted => return rest
  | other => throw other

/-- Each nested list contributes its extent. Comparing sibling shapes rejects
mixed levels and ragged arrays before issuing any array certificate. -/
private def arrayList (ty : ScalarType) : Nat → List Char → Except Outcome (List Nat × List Char)
  | 0,_ => .error .outside
  | depth+1,input => do
    let mut shape := none
    let mut rest := input.dropWhile inputSpace
    if rest.head? == some '}' then
      if depth != 5 then throw syntaxError
      return ([],rest.drop 1)
    for i in [:input.length] do
      let (dims,tail) ← match rest with
        | '{' :: chars => arrayList ty depth chars
        | _ => do pure ([], ← arrayField ty rest)
      -- PostgreSQL 16 can accept unequal ranks when both children are
      -- subarrays. Do not issue a refutation for those nested shapes.
      if let some (prior : List Nat) := shape then
        if !prior.isEmpty && !dims.isEmpty && prior.length != dims.length then throw .outside
        if prior != dims then throw syntaxError
      shape := some dims
      match tail.dropWhile inputSpace with
      | ',' :: more => rest := more.dropWhile inputSpace
      | '}' :: more => return ((i+1) :: dims,more)
      | _ => throw syntaxError
    throw syntaxError

private def dimension (s : String) : Option Nat := do
  guard (s.startsWith "[" && s.endsWith "]")
  let [lo,hi] := ((s.drop 1).dropEnd 1).toString.splitOn ":" | none
  let a ← lo.toInt?
  let b ← hi.toInt?
  guard (-2147483648 < a && a ≤ b && b < 2147483647)
  return (b-a+1).toNat

private def array (ty : ScalarType) (s : String) : Outcome := Id.run do
  let raw := trimInput s
  let mut expected := []
  let mut body := raw
  if raw.startsWith "[" then
    let [bounds,data] := raw.splitOn "=" | return .outside
    let some dims := ((bounds.replace "][" "] [").splitOn " ").mapM dimension | return .outside
    expected := dims
    body := trimInput data
  let '{' :: chars := body.toList | return syntaxError
  match arrayList ty 6 chars with
  | .ok (shape,[]) => return if expected.isEmpty || shape == expected then .accepted else syntaxError
  | .ok _ => return syntaxError
  | .error result => return result

def classify (ty : ScalarType) (s : String) : Outcome :=
  match ty with
  | .array t => array t s
  | _ => scalar ty s

end SQLean.SelectContract.LiteralInput
