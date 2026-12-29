import SQLean.RoutinePropertyContract.Estimate
import SQLean.TimeZoneOffset
import SQLean.SystemConfigContract.Spec
import SQLean.ClientEncoding

namespace SQLean.SessionGucContract
open Advanced

def profileName := "sqlean-pg16-session-settings-v0.1"

/-- GUC's effective display value together with the source-rank condition
tested by ResetAllOptions. Transactional SET and SET LOCAL may have different
effective, commit and rollback values. -/
structure Value where
  display : String
  overridden : Bool
  deriving Repr, BEq, Inhabited

structure Entry where
  name : String
  context : String
  /-- A registered extension-string is a user string without check,
  assign or display hooks. Its list flag controls raw input flattening. -/
  vartype : String
  min : Int
  max : Int
  unit : String
  enums : List String
  listInput : Bool
  listQuote : Bool
  showAll : Bool
  resetAll : Bool
  readRestricted : Bool
  description : Option String
  current : Value
  onCommit : Value
  onRollback : Value
  reset : Value
  deriving Repr, BEq, Inhabited

structure Role where
  name : String
  superuser : Bool
  readAllSettings : Bool
  /-- Roles reachable through PostgreSQL 16 SET-option membership. -/
  settable : List String
  parameterGrants : List String
  /-- Unquoted, lowercase configuration names installed in pg_catalog and accessible to this role. -/
  catalogTextSearch : List String
  deriving Repr, BEq, Inhabited

/-- An exact observation for one operating-system locale category.
An unobserved spelling stays outside the supported input domain. -/
structure LocaleFact where
  setting : String
  spelling : String
  installed : Bool
  deriving Repr, BEq, Inhabited

/-- Catalog and backend facts needed by SET check hooks. The access-method
and tablespace inventories are complete. Locale observations can be partial.
A zero stack limit denotes an unavailable observation. -/
structure HookCatalog where
  tableMethods : List String
  indexMethods : List String
  tablespaces : List String
  locales : List LocaleFact
  stackLimitBytes : Nat
  tempBuffersUsed : Bool
  deriving Repr, BEq, Inhabited

private def localeSetting (n : String) := ["lc_numeric","lc_time","lc_messages","lc_monetary"].contains n
def identifierList (n : String) := ["output_plugin_libraries","session_preload_libraries"].contains n
private def keywordList (n : String) := ["restrict_nonsystem_relation_kind","createrole_self_grant"].contains n

def HookCatalog.legal (h : HookCatalog) (entries : List Entry) : Bool :=
  let methods := h.tableMethods ++ h.indexMethods
  methods.Nodup && h.tablespaces.Nodup &&
  (methods ++ h.tablespaces).all (fun n => !n.isEmpty && n.utf8ByteSize < 64 && !n.toList.contains '\u0000') &&
  (h.locales.map (fun l => (l.setting,l.spelling))).Nodup &&
  h.locales.all (fun l => localeSetting l.setting && !l.spelling.isEmpty && !l.spelling.toList.contains '\u0000') &&
  entries.all (fun e =>
    let n := e.name.toLower
    if identifierList n then e.listInput && e.listQuote
    else if keywordList n then e.listInput && !e.listQuote
    else true)

structure State where
  /-- idle, active (outermost transaction), or failed. -/
  phase : String
  snapshotTaken : Bool
  recovery : Bool
  authenticated : String
  roles : List Role
  entries : List Entry
  allSettings : Bool
  closedNames : List String
  reservedPrefixes : List String
  /-- pg_get_keywords rows whose categories differ from UNRESERVED_KEYWORD. -/
  quoteKeywords : List String
  timeZones : List String
  /-- Optional so a legacy snapshot neither acquires implicit host facts
  nor gains an extra key when serialized as the next session state. -/
  hooks? : Option HookCatalog := none
  deriving Repr, BEq, Inhabited

def legal (s : State) : Bool :=
  (s.hooks?.all (fun h => h.legal s.entries)) &&
  ["idle","active","failed"].contains s.phase && (s.roles.map (·.name)).Nodup &&
  (s.roles.map (·.name)).contains s.authenticated && (s.entries.map (·.name.toLower)).Nodup &&
  s.entries.all (fun e => !e.name.isEmpty && ["user","superuser","internal","postmaster","sighup","backend","superuser-backend"].contains e.context &&
    (e.vartype != "extension-string" || (e.context == "user" && !e.listQuote &&
      e.unit.isEmpty && e.enums.isEmpty && !e.readRestricted)) &&
    !e.reset.overridden && (s.phase != "idle" || (e.onCommit == e.current && e.onRollback == e.current))) &&
  (s.phase != "idle" || !s.snapshotTaken) &&
  s.entries.any (fun e => e.name == "role" && (e.current.display == "none" || (s.roles.map (·.name)).contains e.current.display)) &&
  s.entries.any (fun e => e.name == "session_authorization" && (s.roles.map (·.name)).contains e.current.display) &&
  s.roles.all (fun r => r.settable.all (s.roles.map (·.name)).contains)

inductive Issue where | sql (code : String) | outside deriving Repr, BEq
abbrev Result := Except Issue
private def require (p : Bool) (code : String) : Result Unit := unless p do throw (.sql code)
private def within (p : Bool) : Result Unit := unless p do throw .outside
private def known : Option α → Result α | some x => pure x | none => throw .outside

private def entry (s : State) (name : String) :=
  let key := match name.toLower with
    | "sort_mem" => "work_mem" | "vacuum_mem" => "maintenance_work_mem" | n => n
  s.entries.find? (fun e => e.name.toLower == key)
private def role (s : State) (name : String) := s.roles.find? (·.name == name)
private def sessionRole (s : State) := ((entry s "session_authorization").map (·.current.display)).getD s.authenticated
private def actor (s : State) : Result Role := do
  let acting := ((entry s "role").map (·.current.display)).getD "none"
  known (role s (if acting == "none" then sessionRole s else acting))

private def replace (s : State) (e : Entry) : State :=
  {s with entries := s.entries.map (fun x => if x.name == e.name then e else x)}

private def write (s : State) (e : Entry) (v : Value) (scope : GucScope) : State :=
  if s.phase == "idle" then
    if scope == .localScope then s else replace s {e with current := v,onCommit := v,onRollback := v}
  else replace s {e with current := v,onCommit := if scope == .localScope then e.onCommit else v}

private def canRead (a : Role) (e : Entry) :=
  !e.readRestricted || a.superuser || a.readAllSettings

private def canSet (a : Role) (e : Entry) : Result Unit := do
  require (e.context == "user" || e.context == "superuser") "55P02"
  require (e.context != "superuser" || a.superuser || a.parameterGrants.contains e.name.toLower) "42501"

private def simpleIdent (s : String) : Bool := match s.toList with
  | [] => false
  | c :: cs => (c.isLower || c == '_') && cs.all (fun x => x.isLower || x.isDigit || x == '_')

private def quoteIdent (s : State) (name : String) : String :=
  let quoteAll := ((entry s "quote_all_identifiers").map (·.current.display)).getD "off" == "on"
  if !quoteAll && simpleIdent name && !s.quoteKeywords.contains name then name else "\"" ++ name.replace "\"" "\"\"" ++ "\""

private def flatten (s : State) (e : Entry) (xs : List ConfigValue) : Result String := do
  require (xs.length == 1 || e.listInput) "22023"
  return String.intercalate ", " (xs.map fun
    | .text t => if e.listQuote then quoteIdent s t else t
    | v => SystemConfigContract.spelling v)

/-- A partial DateStyle assignment inherits each missing component from the
current image. German supplies DMY only when no explicit order is given. -/
structure DateChange where
  style : Option String
  order : Option String
  deriving Repr, DecidableEq

def DateChange.render (p : DateChange) (base order : String) :=
  p.style.getD base ++ ", " ++ p.order.getD order

private def parseDateChange (v : String) : Result DateChange := do
  let mut style : Option String := none
  let mut ordering : Option String := none
  for part in v.splitOn "," do
    let key := part.trimAscii.toString.toLower
    let next := [("iso","ISO"),("sql","SQL"),("postgres","Postgres"),("german","German")].lookup key
    let ord := [("mdy","MDY"),("dmy","DMY"),("ymd","YMD"),("us","MDY"),("european","DMY")].lookup key
    if let some t := next then
      require (style.all (· == t)) "22023"
      style := some t
    else if let some t := ord then
      require (ordering.all (· == t)) "22023"
      ordering := some t
    else
      -- Legacy DateStyle words, abbreviations and "default" have additional
      -- merging rules. Leave those spellings outside this closed normalizer.
      throw .outside
  return ⟨style,ordering.or (if style == some "German" then some "DMY" else none)⟩

private def dateStyle (e : Entry) (v : String) : Result String := do
  let [base,order] := e.current.display.splitOn ", " | throw .outside
  return (← parseDateChange v).render base order

/-- Render a kB setting after either integral or fractional unit conversion. -/
def memoryDisplay (amount : Nat) : String := Id.run do
  if amount == 0 then return "0"
  for (unit,factor) in ([("TB",1073741824),("GB",1048576),("MB",1024)] : List (String × Nat)) do
    if amount % factor == 0 then return toString (amount / factor) ++ unit
  return toString amount ++ "kB"

def integerDisplay (lo hi n : Int) (display : String) : Result String :=
  if lo ≤ n ∧ n ≤ hi then .ok display else .error (.sql "22023")

theorem integerDisplay_ok (lo hi n : Int) (display : String) :
    integerDisplay lo hi n display = .ok display ↔ lo ≤ n ∧ n ≤ hi := by
  simp [integerDisplay]

private def numericInput (lo hi : Int) (unit : String) (v : String) : Result String := do
  if (unit.isEmpty || lo ≥ 0) && v.startsWith "-" then
    let signed ← known v.toInt?
    within (toString signed == v)
    return ← integerDisplay lo hi signed v
  let chars := v.toList
  let digits := chars.takeWhile Char.isDigit
  let some n := (String.ofList digits).toNat? | throw .outside
  within (toString n == String.ofList digits)
  let suffix := String.ofList (chars.drop digits.length)
  if unit == "kB" || unit == "8kB" then
    -- Bare numbers count catalog units. A memory suffix is rounded to the
    -- nearest block, with half-block ties going to the even block count.
    let block := if unit == "8kB" then 8 else 1
    let some scale := ([("",block),("kB",1),("MB",1024),("GB",1048576),("TB",1073741824)] : List (String × Nat)).lookup suffix | throw .outside
    let amount := n * scale
    let units := roundedBlocks amount block
    return ← integerDisplay lo hi units (memoryDisplay (units * block))
  within (unit.isEmpty && suffix.isEmpty)
  integerDisplay lo hi n (toString n)

private def numericSetting (e : Entry) := numericInput e.min e.max e.unit

/-- PG16 reports vacuum delays in the largest integral time unit. Restrict
the decimal profile to whole microseconds, avoiding binary display rounding. -/
private def vacuumInput (v : String) : Result String := do
  let (scale,raw) := if v.endsWith "us" then (1, (v.dropEnd 2).toString)
    else if v.endsWith "ms" then (1000, (v.dropEnd 2).toString)
    else if v.endsWith "s" then (1000000, (v.dropEnd 1).toString)
    else (1000,v)
  let (whole,fraction) ← match raw.splitOn "." with
    | [n] => pure (n,0)
    | [n,tail] => do
      within (scale == 1000 && tail.length ≤ 3)
      let f ← known tail.toNat?
      pure (n,f * 10 ^ (3-tail.length))
    | _ => throw .outside
  let n ← known whole.toNat?
  let us := n * scale + fraction
  require (us ≤ 100000) "22023"
  if us == 0 then return "0"
  if us % 1000 == 0 then return toString (us / 1000) ++ "ms"
  return toString us ++ "us"

private def vacuumDelay (e : Entry) (v : String) : Result String := do
  within (e.unit == "ms" && e.min == 0 && e.max == 100)
  vacuumInput v

private def integerNames (n : String) :=
  ["work_mem","maintenance_work_mem","from_collapse_limit","extra_float_digits",
   "default_statistics_target","geqo_threshold","gin_fuzzy_search_limit","scram_iterations",
   "max_parallel_workers","max_parallel_maintenance_workers","max_parallel_workers_per_gather",
   "min_parallel_table_scan_size","min_parallel_index_scan_size","wal_skip_threshold",
   "vacuum_freeze_min_age","vacuum_multixact_freeze_min_age"].contains n

private def costNames (n : String) :=
  ["parallel_setup_cost","parallel_tuple_cost","seq_page_cost","random_page_cost","cpu_tuple_cost",
   "jit_above_cost","hash_mem_multiplier"].contains n

/-- Bounded decimal magnitudes for the timeout reader. Stay inside
the binary64 normal range, including multiplication by milliseconds per day
or microseconds per millisecond. Conversion uses exact integer ratios. -/
private def boundedDecimal (raw : String) : Result (Nat × Nat) := do
  let (n,d) ← known (RoutinePropertyContract.Estimate.decimal raw)
  within (n ≤ 10^300 && d ≤ 10^300)
  return (n,d)

/-- The hexadecimal significand consumes a trailing d or e before unit
lookup. In particular, 0x1d means 29, not one day. -/
private def hexDigits (s : String) : Option Nat := do
  guard (!s.isEmpty && s.utf8ByteSize ≤ 256)
  let mut n := 0
  for c in s.toLower.toList do
    let digit ← if c.isDigit then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
      else none
    n := 16*n + digit
  return n

/-- Quoted real GUCs go through strtod. A hexadecimal fractional
digit shifts the binary point by four places. The p exponent is decimal. -/
def realRatio (token : String) : Option (Nat × Nat) := do
  guard (token.utf8ByteSize ≤ 256)
  let raw := token.toLower
  unless raw.startsWith "0x" do return ← RoutinePropertyContract.Estimate.decimal token
  let (mantissa,exp) ← match (raw.drop 2).toString.splitOn "p" with
    | [m] => some (m,(0 : Int))
    | [m,e] => do
      let x ← (if e.startsWith "+" then (e.drop 1).toString else e).toInt?
      guard (x.natAbs ≤ 2048 && !e.startsWith "+-")
      pure (m,x)
    | _ => none
  let (w,f) ← match mantissa.splitOn "." with
    | [w] => some (w,"")
    | [w,f] => some (w,f)
    | _ => none
  let n ← hexDigits (w ++ f)
  let power := exp - 4 * Int.ofNat f.length
  return (n * 2^power.toNat,2^(-power).toNat)

/-- Exact subnormals can be read without range errors. At the two
normal-range boundaries keep borderline, inexact conversions outside
the contract rather than guessing how libc signals underflow. -/
private def costRatio (raw : String) : Result (Nat × Nat) := do
  let (n,d) ← known (realRatio raw)
  if n == 0 then return (0,1)
  require (n < d * 2^1024) "22023"
  within (n ≤ d * (2^53-1) * 2^971)
  if n * 2^1022 < d then
    let scaled := n * 2^1074
    if scaled % d != 0 then
      within (scaled < d * (2^52-1))
      throw (.sql "22023")
  return (n,d)

private def decimalPoint (digits : String) (point : Int) : String :=
  let whole := if point ≤ 0 then "0" else (digits.take point.toNat).toString
  let zeros := String.ofList (List.replicate (-point).toNat '0')
  let tail := zeros ++ (digits.drop point.toNat).toString
  let frac := (tail.dropEndWhile (· == '0')).toString
  if frac.isEmpty then whole else whole ++ "." ++ frac

/-- pg_settings uses %g with six significant digits. First round the input
to binary64, then round that ratio to six decimal digits, ties to even.
A carry can change which side of the fixed/exponential boundary is used. -/
private def plannerCost (v : String) : Result String := do
  let raw := v.trimAscii.toString
  let neg := raw.startsWith "-"
  let token := if neg || raw.startsWith "+" then (raw.drop 1).toString else raw
  let (n,d) ← costRatio token
  if n == 0 then return if neg then "-0" else "0"
  require (!neg) "22023"
  let (a,b) := RoutinePropertyContract.Estimate.binary64 n d
  let delta := Int.ofNat (toString a).length - Int.ofNat (toString b).length
  let order := if a * 10^(-delta).toNat < b * 10^delta.toNat then delta - 1 else delta
  let shift := 5 - order
  let mantissa := RoutinePropertyContract.Estimate.nearest (a * 10^shift.toNat) (b * 10^(-shift).toNat)
  let (digits,e) := if mantissa == 1000000 then ("100000",order+1) else (toString mantissa,order)
  within (digits.length == 6)
  if -4 ≤ e && e < 6 then return decimalPoint digits (e+1)
  let sign := if e < 0 then "e-" else "e+"
  let pad := if e.natAbs < 10 then "0" else ""
  return decimalPoint digits 1 ++ sign ++ pad ++ toString e.natAbs

private def costInput (lo : Int) (hi : Option Int) (v : String) : Result String := do
  require (v.toLower != "nan") "22023"
  if lo == 0 && hi.isNone then return ← plannerCost v
  let raw ← match v.splitOn "." with
    | [n] => pure n
    | [n,f] => do
      within (!f.isEmpty && f.toList.all (· == '0'))
      pure n
    | _ => throw .outside
  let n ← known raw.toInt?
  within (raw == toString n && n.natAbs ≤ 999999)
  require (lo ≤ n && hi.all (fun bound => decide (n ≤ bound))) "22023"
  return raw

private def catalogCost (e : Entry) (v : String) : Result String := do
  within e.unit.isEmpty
  costInput e.min (if e.name.toLower == "hash_mem_multiplier" then some e.max else none) v

private def numericZone (v : String) : Result String := do
  let outcome ← known (TimeZoneOffset.read? v)
  outcome.mapError Issue.sql

private def timeZone (s : State) (v : String) : Result String := do
  if let some z := s.timeZones.find? (fun n => n.toLower == v.toLower) then return z
  numericZone v

private def intervalZone (s : String) (field : Option (ZoneIntervalField × Option ZoneIntervalField)) : Result String := do
  let digits := if s.startsWith "-" || s.startsWith "+" then (s.drop 1).toString else s
  let minutes ← match digits.splitOn ":" with
    | [h,m] => do
      let hh ← known h.toNat?
      let mm ← known m.toNat?
      within (mm < 60 && field != some (.minute,none))
      pure (60 * hh + (if field == some (.hour,none) then 0 else mm))
    | [v] => do
      let n ← known v.toNat?
      if field == some (.minute,none) || field == some (.hour,some .minute) then pure n
      else if field == some (.hour,none) then pure (60*n)
      else throw .outside
    | _ => throw .outside
  within (minutes < 16*60)
  return TimeZoneOffset.render (s.startsWith "-") (minutes * 60)

private def boolNames (n : String) := (n.startsWith "enable_" && !n.contains '.') ||
  ["geqo","jit","plpgsql.check_asserts","check_function_bodies","escape_string_warning",
   "standard_conforming_strings","default_transaction_read_only","default_transaction_deferrable",
   "transaction_read_only","transaction_deferrable","quote_all_identifiers","parallel_leader_participation",
   "row_security","track_counts","track_io_timing","allow_system_table_mods","allow_in_place_tablespaces",
   "lo_compat_privileges","plpgsql.print_strict_params","default_with_oids"].contains n

private def enumNames (n : String) := ["backslash_quote","bytea_output","xmloption","stats_fetch_consistency",
  "default_transaction_isolation","transaction_isolation","session_replication_role","plan_cache_mode",
  "constraint_exclusion","client_min_messages","intervalstyle","xmlbinary","debug_parallel_query",
  "compute_query_id","synchronous_commit","icu_validation_level","default_toast_compression",
  "password_encryption","track_functions","plpgsql.variable_conflict"].contains n

private def checkRole (s : State) (setting value : String) : Result String := do
  within (value.utf8ByteSize ≤ 63)
  if setting == "role" && value == "none" then return "none"
  let some target := role s value | throw (.sql "22023")
  let session ← known (role s (sessionRole s))
  let login ← known (role s s.authenticated)
  if setting == "role" then
    require (session.superuser || target.name == session.name || session.settable.contains target.name) "42501"
  else require (login.superuser || login.name == target.name) "42501"
  return target.name

/-- Host-dependent hooks apply only at the first statement of the pinned
bootstrap session. The general supplied-catalog transition does not assume
its access methods, tablespaces, stack limit or prior buffer activity. -/
inductive Site where
  | supplied
  | bootstrap
  deriving BEq, DecidableEq

/-- PG reports the greatest integral time unit and zero without a unit. -/
private def timeoutDisplay (ms : Nat) : String := Id.run do
  if ms == 0 then return "0"
  for (unit,factor) in ([("d",86400000),("h",3600000),("min",60000),("s",1000)] : List (String × Nat)) do
    if ms % factor == 0 then return toString (ms / factor) ++ unit
  return toString ms ++ "ms"

/-- parse_int starts with base-zero strtol. A hexadecimal point
restarts the conversion as a real. A p without a preceding point is
part of the unit suffix, not an exponent in this integer reader. -/
private def hexTimeout (raw : String) : Result (Nat × Nat × String) := do
  let (digits,rest) := (raw.drop 2).toString.toList.span fun c =>
    c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f')
  let n ← known (hexDigits (String.ofList digits))
  within (n ≤ 2^63-1)
  let tail := String.ofList rest
  if tail.startsWith "." then
    let (fraction,more) := rest.tail.span fun c =>
      c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f')
    let mut suffix := String.ofList more
    if suffix.toLower.startsWith "p" then
      let e := (suffix.drop 1).toString
      let e := if e.startsWith "-" || e.startsWith "+" then (e.drop 1).toString else e
      let (power,unit) := e.toList.span Char.isDigit
      within (!power.isEmpty)
      suffix := String.ofList unit
    let (m,d) ← known (realRatio (raw.dropEnd suffix.length).toString)
    within (fraction.length ≤ 64 && m ≤ 10^300 && d ≤ 10^300)
    return (m,d,suffix.trimAscii.toString)
  require (!tail.toLower.startsWith "p") "22023"
  return (n,1,tail.trimAscii.toString)

private def timeoutInput (v : String) (minimum : Nat := 0) : Result String := do
  let raw := v.trimAscii.toString
  let negative := raw.startsWith "-"
  let unsigned := if negative || raw.startsWith "+" then (raw.drop 1).toString else raw
  let (n,d,suffix) ← if unsigned.toLower.startsWith "0x" then hexTimeout unsigned else do
    let suffix := String.ofList (raw.toList.reverse.takeWhile Char.isAlpha).reverse
    let num := (raw.dropEnd suffix.length).trimAscii.toString
    let token := if negative || num.startsWith "+" then (num.drop 1).toString else num
    let (digits,tail) := token.toList.span Char.isDigit
    -- parse_int starts with base-zero strtol. If no digit was consumed,
    -- only an initial dot can restart the scan as a floating number.
    within (!digits.isEmpty || v.startsWith ".")
    let octal := digits.length > 1 && digits.head? == some '0'
    within (!octal || digits.length ≤ 10)
    require (!octal || digits.all (· ≤ '7')) "22023"
    -- A decimal point or exponent sends the original token to strtod.
    let (n,d) ← if octal && tail.isEmpty then
        pure (digits.foldl (fun a c => 8*a + (c.toNat - '0'.toNat)) 0,1)
      else boundedDecimal token
    pure (n,d,suffix)
  let ms ← known (RoutinePropertyContract.milliseconds suffix n d)
  require ((!negative || ms == 0) && minimum ≤ ms && ms ≤ 2147483647) "22023"
  return timeoutDisplay ms

private def timeoutValue (e : Entry) (v : String) : Result String := do
  let minimum : Nat := if e.name.toLower == "deadlock_timeout" then 1 else 0
  within (e.vartype == "integer" && e.unit == "ms" && e.min == minimum && e.max == 2147483647)
  timeoutInput v minimum

/-- DecodeInterval scans fields from right to left. An underscore
separates a recognized unit word from a following number. With an
unqualified interval that number has already been read as seconds
before the word changes the unit of any preceding field. -/
private def separatedSecondOffset (s : String) : Option String := do
  let [word,digits] := s.splitOn "_" | none
  guard (["year","month","day","hour","minute","second"].contains word.toLower &&
    !digits.isEmpty && digits.length ≤ 2 && digits.toList.all Char.isDigit)
  let n ← digits.toNat?
  guard (n < 60)
  return TimeZoneOffset.render false n

private def bootstrapValue (e : Entry) (n v : String) : Option (Result String) := Id.run do
  if ["statement_timeout","lock_timeout","deadlock_timeout"].contains n then return some (timeoutValue e v)
  if n == "timezone_abbreviations" && v == "Default" then return some (.ok v)
  if n == "client_encoding" then return some ((ClientEncoding.check v).mapError Issue.sql)
  if n == "default_table_access_method" then
    if v == "heap" then return some (.ok v)
    if ["btree","hash","gist","gin","spgist","brin"].contains v then return some (.error (.sql "55000"))
    return some (.error (.sql "22023"))
  if n == "default_tablespace" then
    return some (if ["","pg_default","pg_global"].contains v then .ok v else .error (.sql "22023"))
  if ["lc_numeric","lc_messages","lc_time"].contains n then
    if ["C","POSIX"].contains v then return some (.ok v)
    if v == "tr_TR" then return some (.error (.sql "22023"))
  if n == "restrict_nonsystem_relation_kind" && ["","view","foreign-table"].contains v then return some (.ok v)
  if n == "createrole_self_grant" && ["","set","inherit","set, inherit","inherit, set"].contains v then
    return some (.ok v)
  if ["output_plugin_libraries","session_preload_libraries"].contains n && simpleIdent v then return some (.ok v)
  if n == "session_preload_libraries" && !v.isEmpty &&
      v.toList.all (fun c => c.toNat < 128 && (c.isAlphanum || c == '-' || c == '_')) then return some (.ok v)
  if n == "max_stack_depth" && ["100kB","128kB","256kB","1MB","2MB"].contains v then return some (.ok v)
  if ["temp_buffers","wal_skip_threshold","debug_discard_caches"].contains n then
    let compact := match v.splitOn " " with
      | [num,unit] => if num.toNat?.isSome && ["kB","MB","GB","TB"].contains unit then num ++ unit else v
      | _ => v
    return some (numericSetting e compact)
  return none

private def compactMemory (v : String) : String :=
  match v.splitOn " " with
  | [num,unit] => if num.toNat?.isSome && ["kB","MB","GB","TB"].contains unit then num ++ unit else v
  | _ => v

/-- Convert a normalized memory display back to kilobytes. The SQL input
has already passed numericSetting, including range and rounding checks. -/
private def displayKB (display : String) : Option Nat := do
  let chars := display.toList
  let digits := chars.takeWhile Char.isDigit
  let amount ← (String.ofList digits).toNat?
  let suffix := String.ofList (chars.drop digits.length)
  let factor ← ([("kB",1),("MB",1024),("GB",1048576),("TB",1073741824)] : List (String × Nat)).lookup suffix
  return amount * factor

/-- The only accepted list elements contain neither a comma nor a quote.
Thus a quoted comma or doubled quote can never occur in a successful parse.
Trim scanner whitespace outside each element and preserve the original display. -/
private def trimKeyword (v : String) : String :=
  let space := fun (c : Char) => [9,10,12,13,32].contains c.toNat
  String.ofList (((v.toList.dropWhile space).reverse.dropWhile space).reverse)

private def keywords (n v : String) : Result String := do
  let allowed := if n == "createrole_self_grant" then ["set","inherit"] else ["view","foreign-table"]
  within (v.toList.all (fun c => 0 < c.toNat && c.toNat < 128))
  if (trimKeyword v).isEmpty then return v
  require ((v.splitOn ",").all fun part =>
    let token := (trimKeyword part).toLower
    allowed.any (fun k => token == k || token == "\"" ++ k ++ "\"")) "22023"
  return v

/-- A PostgreSQL AM name identifies either a table AM, an index AM,
or no row in pg_am. Catalog validity excludes overlapping inventories. -/
def HookCatalog.resolveMethod (h : HookCatalog) (name : String) : Result String :=
  if h.indexMethods.contains name then .error (.sql "55000")
  else if h.tableMethods.contains name then .ok name
  else .error (.sql "22023")

theorem HookCatalog.indexMethod (h : HookCatalog) (name : String)
    (found : h.indexMethods.contains name = true) :
    h.resolveMethod name = .error (.sql "55000") := by
  rw [resolveMethod,found] <;> rfl

theorem HookCatalog.tableMethod (h : HookCatalog) (name : String)
    (table : h.tableMethods.contains name = true) (index : h.indexMethods.contains name = false) :
    h.resolveMethod name = .ok name := by
  rw [resolveMethod,table,index] <;> rfl

theorem HookCatalog.missingMethod (h : HookCatalog) (name : String)
    (table : h.tableMethods.contains name = false) (index : h.indexMethods.contains name = false) :
    h.resolveMethod name = .error (.sql "22023") := by
  rw [resolveMethod,table,index] <;> rfl

/-- Resolve only facts actually supplied for this backend. The names and
values come from the command and the typed catalog, never from the initial
database profile. SQLSTATE 55000 distinguishes an index method from an
unknown table access method. -/
def suppliedHook (h : HookCatalog) (e : Entry) (v : String) : Result String := do
  let n := e.name.toLower
  if n == "default_table_access_method" then
    within (e.vartype == "string" && v.utf8ByteSize < 64)
    return ← h.resolveMethod v
  if n == "default_tablespace" then
    within (e.vartype == "string" && v.utf8ByteSize < 64)
    require (v.isEmpty || h.tablespaces.contains v) "22023"
    return v
  if localeSetting n then
    within (e.vartype == "string")
    let fact ← known (h.locales.find? (fun f => f.setting == n && f.spelling == v))
    require fact.installed "22023"
    return v
  if keywordList n && e.vartype == "string" then return ← keywords n v
  if identifierList n && e.vartype == "string" then
    within (v.toList.all (fun c => c.toNat ≥ 32 && c.toNat < 127))
    return v
  within (e.vartype == "integer")
  if n == "debug_discard_caches" && e.unit.isEmpty then
    let raw := (compactMemory v).toList
    let digits := raw.takeWhile Char.isDigit
    let suffix := String.ofList (raw.drop digits.length)
    if !digits.isEmpty && ["kB","MB","GB","TB"].contains suffix then throw (.sql "22023")
    return ← numericSetting e v
  if ["max_stack_depth","temp_buffers","wal_skip_threshold"].contains n then
    if let some amount := v.toInt? then
      if toString amount == v then require (e.min ≤ amount && amount ≤ e.max) "22023"
  if n == "temp_buffers" && e.unit == "8kB" then
    let display ← numericSetting e (compactMemory v)
    require (!h.tempBuffersUsed || display == e.current.display) "22023"
    return display
  if n == "wal_skip_threshold" && e.unit == "kB" then return ← numericSetting e (compactMemory v)
  if n == "max_stack_depth" && e.unit == "kB" then
    let display ← numericSetting e (compactMemory v)
    let kb ← known (displayKB display)
    within (h.stackLimitBytes > 0)
    -- PostgreSQL reserves 512 KiB for a stack frame beyond the check.
    require ((kb + 512) * 1024 ≤ h.stackLimitBytes) "22023"
    return display
  throw .outside

private def applicationName (v : String) : Result String := do
  within (v.utf8ByteSize ≤ 63 && v.toList.all (fun c => 32 ≤ c.toNat && c.toNat < 127))
  return v

private def booleanValue (n v : String) : Result String := do
  if GucContract.accepts v true then
    require (n != "default_with_oids") "0A000"
    return "on"
  if GucContract.accepts v false then return "off"
  throw (.sql "22023")

private def enumValue (n : String) (values : List String) (v : String) : Result String := do
  let some out := GucContract.enumDisplay? n values v | throw (.sql "22023")
  return out

private def normalize (site : Site) (s : State) (e : Entry) (v : String) : Result String := do
  let n := e.name.toLower
  if site == .bootstrap then
    if let some result := bootstrapValue e n v then return ← result
  if site == .supplied then
    if let some h := s.hooks? then
      match suppliedHook h e v with
      | .error .outside => pure ()
      | .error issue => throw issue
      | .ok display => return display
  if n == "role" || n == "session_authorization" then return ← checkRole s n v
  if n == "datestyle" then return ← dateStyle e v
  if n == "timezone" then return ← timeZone s v
  if n == "default_text_search_config" then
    let name ← match v.splitOn "." with
      | ["pg_catalog",name] => pure name
      | [name] => do
        let path ← known (entry s "search_path")
        within (!path.current.display.toLower.contains "pg_catalog")
        pure name
      | _ => throw .outside
    let a ← actor s
    within (simpleIdent name && a.catalogTextSearch.contains name && !s.quoteKeywords.contains name)
    return "pg_catalog." ++ name
  if n == "client_encoding" then
    within ((entry s "server_encoding").all (·.current.display == "UTF8"))
    within (["utf8","utf-8","unicode"].contains v.toLower && e.reset.display == "UTF8")
    return "UTF8"
  if n == "search_path" then return v
  if n == "application_name" then return ← applicationName v
  if e.vartype == "extension-string" then return v
  if e.vartype == "placeholder" && GucContract.customName n then return v
  if e.vartype == "string" && ["plpgsql.extra_errors","plpgsql.extra_warnings"].contains n then
    within (["all","none","shadowed_variables","too_many_rows","strict_multi_assignment"].contains v.toLower)
    return v
  if e.vartype == "bool" && boolNames n then return ← booleanValue n v
  if e.vartype == "enum" && enumNames n then return ← enumValue n e.enums v
  -- Builds without prefetch reject nonzero values in the check hook. A
  -- nonzero observed setting or reset value witnesses prefetch support.
  if n == "effective_io_concurrency" && e.vartype == "integer" then
    let display ← numericSetting e v
    within (display == "0" || [e.current.display,e.reset.display].any (fun s => s.toNat?.any (· > 0)))
    return display
  if e.vartype == "integer" && integerNames n then
    return ← numericSetting e v
  if e.vartype == "real" && costNames n then return ← catalogCost e v
  if e.vartype == "real" && n == "vacuum_cost_delay" then return ← vacuumDelay e v
  throw .outside

private def checkTransaction (s : State) (e : Entry) (v : String) : Result Unit := do
  if ["transaction_isolation","transaction_read_only","transaction_deferrable"].contains e.name.toLower then
    if e.name.toLower == "transaction_isolation" && e.current.display != v then
      require (!s.snapshotTaken) "25001"
      require (!s.recovery || v != "serializable") "0A000"
    if e.name.toLower == "transaction_read_only" && v == "off" && e.current.display == "on" then
      require (!s.snapshotTaken) "25001"
      require (!s.recovery) "0A000"
    if e.name.toLower == "transaction_deferrable" then
      require (!s.snapshotTaken) "25001"

private def isolatedName (n : String) := ["transaction_isolation","transaction_read_only","transaction_deferrable"].contains n

/-- The role and session authorization GUCs form a pair. SET LOCAL can
make their immediate and committed images diverge independently. -/
private def identityAt (s : State) (image : Entry → Value) : Result Role := do
  let auth ← known (entry s "session_authorization")
  let acting ← known (entry s "role")
  let session ← known (role s (image auth).display)
  let name := (image acting).display
  if name == "none" then return session
  known (role s name)

private def superuserValue (r : Role) : Value :=
  ⟨if r.superuser then "on" else "off",false⟩

/-- A supplied outer transaction includes the three independently
observable identity images, with no subtransaction or security definer. -/
private def checkIdentities (s : State) : Result Unit := do
  for n in ["session_authorization","role"] do
    let e ← known (entry s n)
    within (e.context == "user" && e.vartype == "string" && !e.listInput && !e.listQuote)
  for image in [Entry.current,Entry.onCommit,Entry.onRollback] do
    let r ← identityAt s image
    if let some su := entry s "is_superuser" then
      within (su.context == "internal" && su.vartype == "bool" && (image su).display == (superuserValue r).display)

/-- Current authorization for consumers of session settings. Validate the
commit and rollback identities too, even when only the immediate one is used. -/
def authorization? (s : State) : Option (Role × String) := do
  guard (legal s && s.phase != "failed" && !s.recovery)
  let .ok () := checkIdentities s | none
  let .ok current := identityAt s Entry.current | none
  return (current,sessionRole s)

private def applyValue (s : State) (e : Entry) (val : Value) (scope : GucScope) : Result State := do
  let n := e.name.toLower
  checkTransaction s e val.display
  -- The local-buffer lock also applies to RESET and RESET ALL.
  if n == "temp_buffers" && s.hooks?.any (·.tempBuffersUsed) then
    require (e.current.display == val.display) "22023"
  if isolatedName n && s.phase == "idle" then return s
  let mut out := write s e val (if isolatedName n then .localScope else scope)
  if n.startsWith "default_transaction_" && isolatedName (n.drop 8).toString then
    within (!s.recovery)
    if let some tx := entry out (n.drop 8).toString then
      let effective ← known (entry out n)
      let image := fun (v : Value) => Value.mk v.display false
      out := replace out {tx with
        current := if s.phase == "idle" then image effective.current else tx.current
        onCommit := image effective.onCommit, onRollback := image effective.onRollback}
  if n == "session_authorization" then
    let roleEntry ← known (entry out "role")
    out := write out roleEntry (if val.overridden then ⟨"none",true⟩ else roleEntry.reset) scope
  if n == "role" || n == "session_authorization" then
    let current ← actor out
    if let some su := entry out "is_superuser" then
      if s.phase == "active" then
        -- SET LOCAL SESSION AUTHORIZATION followed by RESET ROLE can
        -- yield different effective and committed superuser flags.
        let committed ← identityAt out Entry.onCommit
        out := replace out {su with current := superuserValue current, onCommit := superuserValue committed}
      else out := write out su (superuserValue current) scope
  return out

/-! A scalar assignment can have a determinate action even
when the reset value and all three session images are unknown. -/
namespace Stock

inductive Action where
  | restore
  | display (value : String)
  | identifier (name : String)
  | searchPath (names : List String)
  | date (change : DateChange)
  | refuse (code : String)
  deriving Repr, DecidableEq

def switches := GucContract.plannerSwitches ++ [
  "escape_string_warning", "check_function_bodies", "geqo", "jit", "parallel_leader_participation",
  "quote_all_identifiers", "row_security", "standard_conforming_strings", "default_with_oids", "track_counts",
  "plpgsql.check_asserts", "plpgsql.print_strict_params", "track_io_timing", "lo_compat_privileges",
  "allow_system_table_mods", "allow_in_place_tablespaces"]

def choices := GucContract.stockEnums ++ [
  ("compute_query_id", ["auto","regress","on","off"]),
  ("track_functions", ["none","pl","all"]),
  ("session_replication_role", ["origin","replica","local"]),
  ("plpgsql.variable_conflict", ["error","use_variable","use_column"])]

def privileged (n : String) :=
  identifierList n || ["lc_messages","compute_query_id","track_functions","track_io_timing","track_counts","deadlock_timeout",
    "session_replication_role","allow_system_table_mods","allow_in_place_tablespaces",
    "lo_compat_privileges","plpgsql.variable_conflict","debug_discard_caches"].contains n

def extraChecks (n : String) := ["plpgsql.extra_warnings","plpgsql.extra_errors"].contains n

/-- An unloaded extension's placeholder stores the raw spelling. A real
registered setting with the same dotted name is not a placeholder. -/
def custom (n : String) := !n.startsWith "plpgsql." && GucContract.customName n

/-- Stock canonical names and POSIX specifications in the PostgreSQL
16.15 initial settings profile. The supplied path also requires an
observation of the same canonical display in this particular session. -/
def zone? (v : String) :=
  ["UTC","Europe/Helsinki","Europe/London","Europe/Moscow","America/New_York",
   "America/Chicago","Asia/Tokyo","UTC-2","CST7CDT,M4.1.0,M10.5.0"].find?
     (fun z => v.toList.all (·.toNat < 128) && v.toLower == z.toLower)

def Number.read (spec : Number) (v : String) : Result String := do
  within (v.length ≤ 32)
  match spec with
  | .integer lo hi unit => numericInput lo hi unit (compactMemory v)
  | .cost lo hi => costInput lo hi v
  | .delay => vacuumInput v
  | .timeout => timeoutInput v

/-- Only fixed check hooks are available with no backend snapshot.
A custom method, tablespace or system locale needs a separate lookup. -/
def scalarHook (n : String) :=
  ["default_table_access_method","default_tablespace","lc_time","lc_numeric","lc_monetary","lc_messages"].contains n

def indexMethods := ["btree","hash","gist","gin","spgist","brin"]

def method? (name : String) : Option Action :=
  if name.isEmpty then some (.refuse "22023")
  else if indexMethods.contains name then some (.refuse "55000")
  else if name == "heap" then some (.display name)
  else none

private def readHook? (n text : String) : Option Action := do
  if n == "default_table_access_method" then method? text
  else if n == "default_tablespace" then
    guard (["","pg_default","pg_global"].contains text)
    return .display text
  else
    guard (["C","POSIX"].contains text)
    return .display text

def kind? (n : String) : Option String :=
  if switches.contains n then some "bool"
  else if (choices.lookup n).isSome then some "enum"
  else if custom n then some "placeholder"
  else if n == "debug_discard_caches" || n == "deadlock_timeout" then some "integer"
  else if keywordList n || scalarHook n || extraChecks n || identifierList n ||
      ["timezone","client_encoding","application_name","search_path","datestyle"].contains n then some "string"
  else (number? n).map Number.kind

private def fromValue : Result String → Option Action
  | .error .outside => none
  | .error (.sql code) => some (.refuse code)
  | .ok text => some (.display text)

/-- The stock method action agrees with every extension of the built-in
method inventory that preserves the kinds and excludes empty names. -/
theorem method_agrees (h : HookCatalog) (name : String) (a : Action)
    (emptyTable : h.tableMethods.contains "" = false)
    (emptyIndex : h.indexMethods.contains "" = false)
    (heap : h.tableMethods.contains "heap" = true)
    (noIndex : h.indexMethods.contains "heap" = false)
    (indexes : indexMethods.contains name = true → h.indexMethods.contains name = true)
    (decided : method? name = some a) :
    fromValue (h.resolveMethod name) = some a := by
  unfold method? at decided
  split at decided
  · rename_i hn
    have : name = "" := by simpa using hn
    subst name
    rw [h.missingMethod _ emptyTable emptyIndex]
    exact decided
  · split at decided
    · rename_i hi
      rw [h.indexMethod _ (indexes hi)]
      exact decided
    · split at decided
      · rename_i hn
        have : name = "heap" := by simpa using hn
        subst name
        rw [h.tableMethod _ heap noIndex]
        exact decided
      · contradiction

/-- Quoted and unquoted decimal hours use the same numeric conversion.
Other zones and interval expressions still require separate evidence. -/
def decide? (n : String) (input : GucAssignment) : Option Action := do
  let kind ← kind? n
  match input with
  | .fromCurrent => none
  | .defaultValue => return .restore
  | .values vs =>
    if identifierList n then
      let [.text name] := vs | none
      guard (name.utf8ByteSize < 64 && name.toList.all (fun c => 32 ≤ c.toNat && c.toNat < 127))
      return .identifier name
    if n == "search_path" then
      let names ← vs.mapM fun v => do
        let .text name := v | none
        guard (name.utf8ByteSize < 64)
        return name
      match names with
      | [] => none
      | [name] => return .identifier name
      | _ => return .searchPath names
    if keywordList n then
      return ← fromValue (keywords n (String.intercalate ", " (vs.map SystemConfigContract.spelling)))
    if n == "datestyle" then
      match parseDateChange (String.intercalate ", " (vs.map SystemConfigContract.spelling)) with
      | .error .outside => none
      | .error (.sql code) => return .refuse code
      | .ok change => return .date change
    let [v] := vs | return .refuse "22023"
    let text := SystemConfigContract.spelling v
    if scalarHook n then readHook? n text
    else if n == "timezone" then
      match zone? text with
      | some canonical => return .display canonical
      | none => fromValue (numericZone text)
    else if n == "debug_discard_caches" then
      guard (text == "0")
      return .display "0"
    else if extraChecks n then
      guard (text.toList.all (·.toNat < 128) &&
        ["none","all","shadowed_variables","too_many_rows","strict_multi_assignment"].contains text.toLower)
      return .display text
    else if kind == "placeholder" then return .display text
    else if n == "client_encoding" then fromValue ((ClientEncoding.check text).mapError Issue.sql)
    else if n == "application_name" then fromValue (applicationName text)
    else if n == "deadlock_timeout" then fromValue (timeoutInput text 1)
    else if let some spec := number? n then fromValue (spec.read text)
    else if kind == "bool" then fromValue (booleanValue n text)
    else if let some values := choices.lookup n then fromValue (enumValue n values text)
    else none

/-- A supplied session remains authoritative. A single scalar assignment
requires a matching check-hook observation. Missing facts fall through to
the existing session checker, even when a stock assumption would suffice. -/
private def corroborated (s : State) (n : String) (input : GucAssignment) (e : Entry) : Bool :=
  match input with
  | .values [v] =>
    !scalarHook n || s.hooks?.any (fun h =>
      let text := SystemConfigContract.spelling v
      fromValue (suppliedHook h e text) == readHook? n text)
  | _ => true

/-- Use the effective role. Reader grants or superuser status of a
different login do not authorize a restricted configuration change. -/
def permitted (s : State) (n : String) (e : Entry) : Bool :=
  if privileged n then
    e.context == "superuser" && match actor s with
      | .ok a => a.superuser || a.parameterGrants.contains e.name.toLower
      | .error _ => false
  else e.context == "user"

theorem permitted_authorizes {s : State} {a : Role} {e : Entry} {n : String}
    (who : actor s = .ok a) (ok : permitted s n e = true) : canSet a e = .ok () := by
  unfold permitted at ok
  split at ok
  · rw [who] at ok
    obtain ⟨ctx,allow⟩ := Bool.and_eq_true_iff.mp ok
    have h := beq_iff_eq.mp ctx
    change (a.superuser || a.parameterGrants.contains e.name.toLower) = true at allow
    simp at allow
    simp [canSet,h,require,allow]
    rfl
  · have h := beq_iff_eq.mp ok
    simp [canSet,h,require]
    rfl

/-- Match stock attributes. A partial date change needs a two-part current
display. A snapshot listing a zone spelling takes the named-zone path. -/
private def metadata (s : State) (n : String) (input : GucAssignment) (e : Entry) : Bool :=
  permitted s n e && kind? n == some e.vartype &&
  (!identifierList n || s.hooks?.isSome) &&
  (n != "debug_discard_caches" || (s.hooks?.isSome && e.min == 0 && e.max == 0 && e.unit == "")) &&
  (choices.lookup n).all (fun labels => labels.all e.enums.contains && e.enums.all labels.contains) &&
  (n != "deadlock_timeout" || (e.min == 1 && e.max == 2147483647 && e.unit == "ms")) &&
  (number? n).all (fun spec => spec.bounds == (e.min,e.max,e.unit)) &&
  e.listQuote == (n == "search_path" || identifierList n) &&
  e.listInput == (n == "search_path" || identifierList n || n == "datestyle" || keywordList n) &&
  corroborated s n input e &&
  (n != "datestyle" || (e.current.display.splitOn ", ").length == 2) &&
  (n != "client_encoding" || (entry s "server_encoding").all (·.current.display == "UTF8")) &&
  (n != "timezone" || match input with
    | .values [v] =>
      let text := SystemConfigContract.spelling v
      s.timeZones.find? (·.toLower == text.toLower) == zone? text
    | _ => true)

def matchesEntry (s : State) (n : String) (input : GucAssignment) (e : Entry) : Bool :=
  e.name.toLower == n && (e.name != "role" && e.name != "session_authorization") &&
  metadata s n input e

def value (s : State) (e : Entry) : Action → Result Value
  | .restore => .ok e.reset
  | .display text => .ok ⟨text,true⟩
  | .identifier name => .ok ⟨quoteIdent s name,true⟩
  | .searchPath names => .ok ⟨String.intercalate ", " (names.map (quoteIdent s)),true⟩
  | .date change =>
    let parts := e.current.display.splitOn ", "
    .ok ⟨change.render (parts.headD "") (parts.tail.headD ""),true⟩
  | .refuse code => .error (.sql code)

theorem date_value {e : Entry} {p : DateChange} (h : e.current.display.splitOn ", " = [base,order]) :
    value s e (.date p) = .ok ⟨p.render base order,true⟩ := by
  simp [value,h,List.headD]

theorem path_value (s : State) (e : Entry) (names : List String) (h : e.listInput = true) (q : e.listQuote = true) :
    flatten s e (names.map ConfigValue.text) =
      .ok (String.intercalate ", " (names.map (quoteIdent s))) := by
  simp [flatten,h,q,require,Function.comp_def]
  rfl

end Stock

private def resetSafe (e : Entry) :=
  let n := e.name.toLower
  boolNames n || enumNames n || integerNames n || costNames n || n == "vacuum_cost_delay" ||
  e.vartype == "extension-string" || (e.vartype == "placeholder" && GucContract.customName n) ||
  ["dateStyle".toLower,"timezone","client_encoding","search_path","application_name","role","session_authorization",
   "statement_timeout","lc_numeric","temp_buffers","max_stack_depth","plpgsql.extra_errors","plpgsql.extra_warnings",
   "lc_messages","default_tablespace","default_text_search_config"].contains n

private def placeholder (n : String) : Entry :=
  {name := n,context := "user",vartype := "placeholder",min := 0,max := 0,unit := "",enums := [],
   listInput := false,listQuote := false,showAll := false,resetAll := true,readRestricted := false,description := none,
   current := ⟨"",false⟩,onCommit := ⟨"",false⟩,onRollback := ⟨"",false⟩,reset := ⟨"",false⟩}

private def getForSet (s : State) (n : String) (input : GucAssignment) : Result (State × Entry) := do
  if let some e := entry s n then return (s,e)
  within (s.closedNames.contains n.toLower)
  if input == .fromCurrent || !n.contains '.' then throw (.sql "42704")
  require (GucContract.customName n) "42602"
  require (!s.reservedPrefixes.contains ((n.splitOn ".").headD "")) "42602"
  let e := placeholder n
  return ({s with entries := s.entries ++ [e]},e)

private def registered (site : Site) (env : State) (n : String) (input : GucAssignment)
    (scope : GucScope) (a : Role) (e : Entry) : Result State := do
  if site == .supplied && Stock.matchesEntry env n.toLower input e then
    if let some action := Stock.decide? n.toLower input then
      return ← applyValue env e (← Stock.value env e action) scope
  let supplied ← match input with
    | .values xs => some <$> flatten env e xs
    | .fromCurrent => do require (canRead a e) "42501"; pure (some e.current.display)
    | .defaultValue => pure none
  canSet a e
  let val ← match supplied with
    | none => do
      require (!isolatedName e.name.toLower) "0A000"
      within (resetSafe e || (site == .bootstrap &&
        ["lock_timeout","deadlock_timeout","timezone_abbreviations","effective_io_concurrency","restrict_nonsystem_relation_kind","output_plugin_libraries",
         "default_table_access_method","wal_skip_threshold","session_preload_libraries","lc_time",
         "debug_discard_caches","createrole_self_grant"].contains e.name.toLower))
      -- RESET installs a cached binding. It does not parse the role
      -- name again under a possibly different session authorization.
      pure e.reset
    | some text =>
      if input == .fromCurrent && e.name.toLower == "timezone" then
        pure ⟨e.current.display,true⟩
      else pure ⟨← normalize site env e text,true⟩
  applyValue env e val scope

private def set (site : Site) (s : State) (n : String) (input : GucAssignment) (scope : GucScope) : Result State := do
  if let .values xs := input then
    if (entry s n).isNone && s.closedNames.contains n.toLower then require (xs.length == 1) "22023"
  let (env,e) ← getForSet s n input
  if ["role","session_authorization"].contains e.name.toLower && s.phase != "idle" then
    within (site == .supplied && s.phase == "active")
    checkIdentities s
  let a ← actor env
  registered site env n input scope a e

structure Output where
  state : State
  columns : List (String × Bool)
  rows : List (List (Option String))
  tag : String
  warnings : List String := []
  deriving Repr, BEq, Inhabited

private def warnLocal (s : State) (sc : GucScope) :=
  if s.phase == "idle" && sc == .localScope then ["SET LOCAL can only be used in transaction blocks"] else []

private def showOne (s : State) (n : String) : Result Output := do
  if n.toLower == "all" then
    within s.allSettings
    let a ← actor s
    let visible := (s.entries.filter (fun e => e.showAll && canRead a e)).mergeSort (fun a b => a.name.toLower ≤ b.name.toLower)
    return ⟨s,[("name",false),("setting",true),("description",true)],
      visible.map (fun e => [some e.name,some e.current.display,e.description]),"SHOW",[]⟩
  let some e := entry s n | if s.closedNames.contains n.toLower then throw (.sql "42704") else throw .outside
  require (canRead (← actor s) e) "42501"
  return ⟨s,[(e.name,false)],[[some e.current.display]],"SHOW",[]⟩

private def modes (s : State) (scope : GucScope) (defaults : Bool) (ms : List TransactionMode) : Result Output := do
  let mut env := s
  let pref := if defaults then "default_transaction_" else "transaction_"
  for mode in ms do
    let (name,val) := match mode with
      | .readOnly b => ("read_only",if b then "on" else "off")
      | .deferrable b => ("deferrable",if b then "on" else "off")
      | .isolation i => ("isolation", match i with | .readCommitted => "read committed" | .readUncommitted => "read uncommitted"
                                                   | .repeatableRead => "repeatable read" | .serializable => "serializable")
    env ← set .supplied env (pref ++ name) (.values [.text val]) scope
  let warnings := if !defaults && s.phase == "idle" then ["SET TRANSACTION can only be used in transaction blocks"] else []
  return ⟨env,[],[],"SET",warnings⟩

/-- An exported identifier has hexadecimal fields separated by dashes.
Only reject characters outside that alphabet. A plausible spelling still
needs a live exporting transaction and all the snapshot file checks. -/
def malformedSnapshot (token : String) : Bool :=
  token.toList.any (fun c => !(c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f') || c == '-'))

/-- PostgreSQL marks the three transaction-local variables GUC_NO_RESET.
They exist under every supported backend profile. -/
def resetDefect : GucCommand → Bool
  | .reset n => isolatedName n.toLower
  | _ => false

def snapshotDefect : GucCommand → Bool
  | .special scope (.snapshot token) => scope == .localScope || malformedSnapshot token
  | _ => false

def isolationDisplay (s : State) : Option String :=
  (entry s "transaction_isolation").map (·.current.display)

def isolationModes := GucContract.isolationModes

/-- Phase, scope and isolation can preempt the identifier check. A missing
isolation fact cannot select between the two later errors. -/
def snapshotError (scope : GucScope) (token : String) (taken : Bool)
    (isolation : Option String) : Option String :=
  if scope == .localScope then some "0A000"
  else if taken then some "25001"
  else match isolation with
    | some "read committed" | some "read uncommitted" => some "0A000"
    | some "repeatable read" | some "serializable" =>
      if malformedSnapshot token then some "22023" else none
    | _ => none

theorem snapshot_defect_rejected (bad : snapshotDefect (.special scope (.snapshot token)) = true)
    (taken : Bool) (known : isolation ∈ isolationModes) :
    ∃ code, snapshotError scope token taken (some isolation) = some code := by
  simp only [snapshotDefect,Bool.or_eq_true] at bad
  rcases bad with localScope | tokenBad
  · simp [snapshotError,localScope]
  simp [isolationModes,GucContract.isolationModes] at known
  rcases known with h | h | h | h <;> subst isolation <;>
    cases test : scope == .localScope <;> cases taken <;> simp [snapshotError,test,tokenBad]

namespace Stock

structure Assignment where
  name : String
  input : GucAssignment
  scope : GucScope
  reset : Bool := false
  deriving Repr, DecidableEq

def extract : GucCommand → Option Assignment
  | .reset n => some ⟨n,.defaultValue,.implicit,true⟩
  | .readPath false ns => some ⟨String.intercalate "." ns,.defaultValue,.implicit,true⟩
  | .set sc n v => some ⟨n,((v.map (fun t => .values [.text t])).getD .defaultValue),sc,false⟩
  | .assign sc ns input => some ⟨String.intercalate "." ns,input,sc,false⟩
  | .special sc form => match form with
    | .names enc => some ⟨"client_encoding",((enc.map (fun t => .values [.text t])).getD .defaultValue),sc,false⟩
    | .schema n => some ⟨"search_path",.values [.text n],sc,false⟩
    | .xmlOption d => some ⟨"xmloption",.values [.text (if d then "document" else "content")],sc,false⟩
    | .timeZone z => match z with
      | .defaultZone | .localZone => some ⟨"timezone",.defaultValue,sc,false⟩
      | .value v => some ⟨"timezone",.values [v],sc,false⟩
      | _ => none
    | _ => none
  | _ => none

/-- These settings neither couple to transaction defaults nor modify the
identity or read-only checks in applyValue. -/
def independent (n : String) : Bool :=
  !["role","session_authorization"].contains n && !isolatedName n &&
  n != "temp_buffers" && !n.startsWith "default_transaction_"

end Stock

/-! Stock transaction mode lists. Defaults apply to the next transaction,
while an explicit READ ONLY changes only the running transaction. All modes
are retained in source order, including repeated writes of the same key. -/
namespace ModePlan

inductive Key where
  | isolation | readOnly | deferrable
  deriving Repr, DecidableEq, BEq

def Key.name : Key → String
  | .isolation => "transaction_isolation"
  | .readOnly => "transaction_read_only"
  | .deferrable => "transaction_deferrable"

def Key.setting (k : Key) (defaults : Bool) :=
  if defaults then "default_" ++ k.name else k.name

def keys := [Key.isolation, .readOnly, .deferrable]

inductive Input where
  | literal (display : String)
  | restore
  | current
  | reject
  deriving Repr, DecidableEq

structure Edit where
  key : Key
  input : Input
  deriving Repr, DecidableEq

def ofMode : TransactionMode → Edit
  | .readOnly b => ⟨.readOnly,.literal (if b then "on" else "off")⟩
  | .deferrable b => ⟨.deferrable,.literal (if b then "on" else "off")⟩
  | .isolation i => ⟨.isolation,.literal (match i with
      | .readCommitted => "read committed" | .readUncommitted => "read uncommitted"
      | .repeatableRead => "repeatable read" | .serializable => "serializable")⟩

structure Plan where
  defaults : Bool
  scope : GucScope
  changes : List Edit
  blockSyntax : Bool
  reset : Bool
  deriving Repr, DecidableEq

/-- A change to isolation, a switch to read-write or a deferrability
check can fail after the first snapshot. Never infer that it is absent. -/
def safeNow : TransactionMode → Bool
  | .readOnly true => true
  | _ => false

theorem safeNow_iff (ms : List TransactionMode) :
    ms.all safeNow = true ↔ ∀ m ∈ ms, m = .readOnly true := by
  have h (m : TransactionMode) : safeNow m = true ↔ m = .readOnly true := by
    cases m with
    | readOnly b => cases b <;> decide
    | _ => simp [safeNow]
  simp [List.all_eq_true,h]

private def single (p : Stock.Assignment) : Option Plan := do
  let n := p.name.toLower
  if Stock.independent n || isolatedName n then none
  let k ← keys.find? (fun k => k.setting true == n)
  let arg ← match p.input with
    | .defaultValue => pure Input.restore
    | .fromCurrent => pure Input.current
    | .values [v] => do
      let text := SystemConfigContract.spelling v
      match (if k == .isolation then enumValue n isolationModes text else booleanValue n text) with
      | .ok value => pure (.literal value)
      | .error (.sql "22023") => pure .reject
      | _ => none
    | .values _ => pure .reject
  return ⟨true,p.scope,[⟨k,arg⟩],false,p.reset⟩

def read? (cmd : GucCommand) : Option Plan :=
  match Stock.extract cmd with
  | some p => single p
  | none => match cmd with
    | .special sc (.transaction defaults ms) =>
      if !ms.isEmpty && (defaults || ms.all safeNow) then
        some ⟨defaults,sc,ms.map ofMode,true,false⟩
      else none
    | _ => none

theorem disjoint (parsed : Stock.extract cmd = some p) (free : Stock.independent p.name.toLower = true) :
    read? cmd = none := by
  simp [read?,parsed,single,free]

def Plan.refused (p : Plan) := p.changes.any (fun c => decide (c.input = .reject))

def Plan.last? (p : Plan) (k : Key) : Option Input :=
  (p.changes.reverse.find? (fun c => c.key == k)).map Edit.input

theorem last_write (p : Plan) (k : Key) (v : Input) :
    ({p with changes := p.changes ++ [⟨k,v⟩]} : Plan).last? k = some v := by
  simp [Plan.last?,show (k == k) = true by cases k <;> rfl]

theorem other_write (p : Plan) (k j : Key) (v : Input) (different : j ≠ k) :
    ({p with changes := p.changes ++ [⟨j,v⟩]} : Plan).last? k = p.last? k := by
  have diff : (j == k) = false := by cases j <;> cases k <;> first | rfl | contradiction
  simp [Plan.last?,diff]

private def registeredKey (s : State) (k : Key) (defaults : Bool) : Bool :=
  (entry s (k.setting defaults)).any fun e =>
    e.context == "user" && !e.readRestricted && !e.listInput && !e.listQuote &&
    if k == .isolation then
      e.vartype == "enum" && isolationModes.all e.enums.contains && e.enums.all isolationModes.contains
    else e.vartype == "bool"

def Plan.eligible (p : Plan) (s : State) : Bool :=
  s.phase != "failed" && !s.recovery && p.changes.all fun c =>
    registeredKey s c.key false && (!p.defaults || registeredKey s c.key true)

structure Images where
  now : Value
  commit : Value
  rollback : Value
  deriving Repr

def Images.ofEntry (e : Entry) : Images := ⟨e.current,e.onCommit,e.onRollback⟩

private def Input.get (e : Entry) : Input → Value
  | .literal d => ⟨d,true⟩
  | .restore => e.reset
  | .current => ⟨e.current.display,true⟩
  | .reject => e.current  -- the command fails before applying any write

/-- The default value is transactional. The transaction-local mirror
inherits its next display at the transaction boundary, with no override. -/
def defaultsAfter (idle localOnly : Bool) (e : Entry) (v : Value) : Images :=
  if idle then
    let d := if localOnly then e.current else v
    ⟨d,d,d⟩
  else ⟨v,if localOnly then e.onCommit else v,e.onRollback⟩

def transactionAfter (idle : Bool) (e : Entry) (d : Images) : Images :=
  let nextValue := fun v : Value => Value.mk v.display false
  ⟨if idle then nextValue d.now else e.current, nextValue d.commit, nextValue d.rollback⟩

theorem active_local (e t : Entry) (v : Value) :
    defaultsAfter false true e v = ⟨v,e.onCommit,e.onRollback⟩ ∧
    transactionAfter false t (defaultsAfter false true e v) =
      ⟨t.current,⟨e.onCommit.display,false⟩,⟨e.onRollback.display,false⟩⟩ := ⟨rfl,rfl⟩

theorem active_session (e t : Entry) (v : Value) :
    defaultsAfter false false e v = ⟨v,v,e.onRollback⟩ ∧
    transactionAfter false t (defaultsAfter false false e v) =
      ⟨t.current,⟨v.display,false⟩,⟨e.onRollback.display,false⟩⟩ := ⟨rfl,rfl⟩

private def Plan.images? (p : Plan) (s : State) (e : Entry) : Option Images := do
  let n := e.name.toLower
  let k ← keys.find? fun k => n == k.name || (p.defaults && n == k.setting true)
  let input ← p.last? k
  if p.defaults then
    let prior ← entry s (k.setting true)
    let changed := defaultsAfter (s.phase == "idle") (p.scope == .localScope) prior (input.get prior)
    return if n == k.name then transactionAfter (s.phase == "idle") e changed else changed
  guard (s.phase != "idle")
  return ⟨input.get e,e.onCommit,e.onRollback⟩

def Plan.next (p : Plan) (s : State) (e : Entry) : Entry :=
  match p.images? s e with
  | none => e
  | some i =>
    if s.phase == "idle" then {e with current := i.now,onCommit := i.now,onRollback := i.now}
    else {e with current := i.now,onCommit := i.commit,onRollback := i.rollback}

def Plan.successor (p : Plan) (s : State) : Output :=
  let warnings := if !p.defaults && s.phase == "idle" then
      ["SET TRANSACTION can only be used in transaction blocks"]
    else if p.blockSyntax || p.reset then [] else warnLocal s p.scope
  ⟨{s with entries := s.entries.map (p.next s)},[],[],if p.reset then "RESET" else "SET",warnings⟩

def Plan.run (p : Plan) (s : State) : Result Output :=
  if p.refused then .error (.sql "22023") else .ok (p.successor s)

end ModePlan

private def ordinary (s : State) (cmd : GucCommand) (site : Site := .supplied) : Result Output := do
  if let some code := GucContract.actionError cmd then throw (.sql code)
  require (s.phase != "failed") "25P02"
  let writeSetting := fun (n : String) (input : GucAssignment) (scope : GucScope) => do
    return Output.mk (← set site s n input scope) [] [] "SET" (warnLocal s scope)
  match cmd with
  | .showAll => showOne s "all"
  | .show n => showOne s n
  | .readPath true ns => showOne s (String.intercalate "." ns)
  | .readPath false ns => return ⟨← set site s (String.intercalate "." ns) .defaultValue .implicit,[],[],"RESET",[]⟩
  | .reset n =>
    require (!isolatedName n.toLower) "0A000"
    return ⟨← set site s n .defaultValue .implicit,[],[],"RESET",[]⟩
  | .resetAll =>
    within s.allSettings
    let mut out := s
    for e in s.entries do
      if ["user","superuser"].contains e.context && e.resetAll && e.current.overridden then
        within (resetSafe e && !["role","session_authorization"].contains e.name.toLower)
        out ← applyValue out e e.reset .implicit
    return ⟨out,[],[],"RESET",[]⟩
  | .set sc n v => writeSetting n ((v.map (fun t => .values [.text t])).getD .defaultValue) sc
  | .assign sc ns op => writeSetting (String.intercalate "." ns) op sc
  | .special sc op => match op with
    | .catalog _ => throw (.sql "0A000")
    | .schema n => writeSetting "search_path" (.values [.text n]) sc
    | .names enc => writeSetting "client_encoding" ((enc.map (fun n => .values [.text n])).getD .defaultValue) sc
    | .role r => writeSetting "role" (.values [.text r]) sc
    | .authorization r => writeSetting "session_authorization" ((r.map (fun n => .values [.text n])).getD .defaultValue) sc
    | .xmlOption d => writeSetting "xmloption" (.values [.text (if d then "document" else "content")]) sc
    | .transaction defaults ms => modes s sc defaults ms
    | .snapshot token =>
      if let some code := snapshotError sc token s.snapshotTaken (isolationDisplay s) then throw (.sql code)
      throw .outside
    | .timeZone z => match z with
      | .defaultZone | .localZone => writeSetting "timezone" .defaultValue sc
      | .value v => writeSetting "timezone" (.values [v]) sc
      | .interval text leading fields trailing =>
        within (leading.isNone && trailing.isNone)
        let e ← known (entry s "timezone")
        canSet (← actor s) e
        let offset ← match site,fields,separatedSecondOffset text with
          | .bootstrap,none,some zone => pure zone
          | _,_,_ => intervalZone text fields
        let out ← applyValue s e ⟨offset,true⟩ sc
        return ⟨out,[],[],"SET",warnLocal s sc⟩

/-! SET ROLE and SET SESSION AUTHORIZATION. Resetting authorization
restores *both* cached defaults. An explicit authorization sets role to
none. The session user authorizes SET ROLE, while SET SESSION AUTHORIZATION
is governed by the original login, even after a change of identity. -/
namespace Identity

inductive Request where
  | restore (authorization : Bool)
  | clear
  | named (authorization : Bool) (name : String)
  | badList
  deriving DecidableEq, Repr

structure Plan where
  request : Request
  scope : GucScope
  reset : Bool
  deriving DecidableEq, Repr

private def named? (auth : Bool) (n : String) : Option Request :=
  if n.utf8ByteSize > 63 then none
  else if !auth && n == "none" then some .clear
  else some (.named auth n)

private def assignment? (a : Stock.Assignment) : Option Plan := do
  let n := a.name.toLower
  if Stock.independent n || isolatedName n then none
  let auth := n == "session_authorization"
  guard (auth || n == "role")
  let q ← match a.input with
    | .defaultValue => some (.restore auth)
    | .values [v] => named? auth (SystemConfigContract.spelling v)
    | .values _ => some .badList
    | .fromCurrent => none
  return ⟨q,a.scope,a.reset⟩

def read? (cmd : GucCommand) : Option Plan :=
  match Stock.extract cmd with
  | some a => assignment? a
  | none => match cmd with
    | .special sc (.role n) => (named? false n).map (⟨·,sc,false⟩)
    | .special sc (.authorization none) => some ⟨.restore true,sc,false⟩
    | .special sc (.authorization (some n)) => (named? true n).map (⟨·,sc,false⟩)
    | _ => none

theorem disjoint (parsed : Stock.extract cmd = some p) (free : Stock.independent p.name.toLower = true) :
    read? cmd = none := by simp [read?,parsed,assignment?,free]

inductive Action where
  | restore (authorization : Bool)
  | selectRole (name : String)
  | authorize (name : String)
  | refuse (sqlState : String)
  deriving DecidableEq, Repr

def Action.issue : Action → Option String
  | .refuse code => some code
  | _ => none

/-- A complete name list can settle absence before checking SET rights.
The two authority checks need different principals. -/
structure Facts where
  present : String → Option Bool
  allowed : Bool → String → Option Bool

def unknown : Facts := ⟨fun _ => none,fun _ _ => none⟩

private def existsRole (s : State) (n : String) := (s.roles.map (·.name)).contains n

/-- The original login governs authorization and the session user governs role selection. -/
def principal (s : State) (auth : Bool) := role s (if auth then s.authenticated else sessionRole s)

private def permitted (s : State) (auth : Bool) (n : String) : Bool :=
  (principal s auth).any fun r =>
    r.superuser || r.name == n || (!auth && r.settable.contains n)

def Facts.Agree (f : Facts) (s : State) : Prop :=
  (∀ n v, f.present n = some v → existsRole s n = v) ∧
  (∀ a n v, f.allowed a n = some v → permitted s a n = v)

theorem unknown_agrees (s : State) : unknown.Agree s := by simp [Facts.Agree,unknown]

def Request.resolve? (f : Facts) : Request → Option Action
  | .restore a => some (.restore a)
  | .clear => some (.selectRole "none")
  | .badList => some (.refuse "22023")
  | .named auth n => do
    unless ← f.present n do return .refuse "22023"
    unless ← f.allowed auth n do return .refuse "42501"
    return if auth then .authorize n else .selectRole n

def Request.decision (s : State) : Request → Action
  | .restore a => .restore a
  | .clear => .selectRole "none"
  | .badList => .refuse "22023"
  | .named auth n =>
    if !existsRole s n then .refuse "22023"
    else if !permitted s auth n then .refuse "42501"
    else if auth then .authorize n else .selectRole n

theorem Request.refines (q : Request) (bound : q.resolve? f = some action)
    (ok : f.Agree s) : q.decision s = action := by
  cases q with
  | named a n =>
    cases h : f.present n with
    | none => simp [resolve?,h] at bound
    | some b =>
      have present := ok.1 n b h
      cases b with
      | false => simpa [decision,present] using (show Action.refuse "22023" = action from
          by simpa [resolve?,h] using bound)
      | true =>
        cases g : f.allowed a n with
        | none => simp [resolve?,h,g] at bound
        | some v =>
          have grant := ok.2 a n v g
          cases v <;> simpa [resolve?,decision,present,grant,h,g] using bound
  | _ => simpa [resolve?,decision] using bound

def ready (s : State) : Bool :=
  (s.phase == "idle" || s.phase == "active") &&
  (match checkIdentities s with | .ok () => true | _ => false) &&
  s.entries.all fun e =>
    if e.name == "role" then e.reset.display == "none" || existsRole s e.reset.display
    else if e.name == "session_authorization" then existsRole s e.reset.display
    else true

/-- Effects on a single identity setting. Defaults are cached at login.
Their role value may differ from none, even after SET ROLE NONE. -/
def Action.value (a : Action) (e : Entry) : Value :=
  if e.name == "role" then
    match a with
    | .restore _ => e.reset
    | .selectRole n => ⟨n,true⟩
    | .authorize _ => ⟨"none",true⟩
    | .refuse _ => e.current
  else if e.name == "session_authorization" then
    match a with
    | .restore true => e.reset
    | .authorize n => ⟨n,true⟩
    | _ => e.current
  else e.current

def Action.touches (a : Action) (e : Entry) : Bool :=
  e.name == "role" || (e.name == "session_authorization" &&
    match a with | .restore true | .authorize _ => true | _ => false)

/-- A role-only write preserves an earlier LOCAL session authorization
without promoting it to the commit image. -/
def Action.writeImage (a : Action) (localOnly idle : Bool) (e : Entry) : ModePlan.Images :=
  if !a.touches e then .ofEntry e
  else ModePlan.defaultsAfter idle localOnly e (a.value e)

private def effective (s : State) (image : Entry → Value) : Value :=
  match identityAt s image with
  | .ok r => superuserValue r
  | .error _ => ⟨"off",false⟩

def Plan.images (p : Plan) (s : State) (a : Action) (e : Entry) : ModePlan.Images :=
  let one := a.writeImage (p.scope == .localScope) (s.phase == "idle")
  if e.name.toLower == "is_superuser" then
    ⟨effective s (fun x => (one x).now),effective s (fun x => (one x).commit),e.onRollback⟩
  else one e

def Plan.next (p : Plan) (s : State) (a : Action) (e : Entry) : Entry :=
  let i := p.images s a e
  if s.phase == "idle" then {e with current := i.now,onCommit := i.now,onRollback := i.now}
  else {e with current := i.now,onCommit := i.commit,onRollback := i.rollback}

def Plan.successor (p : Plan) (s : State) (a : Action) : Output :=
  ⟨{s with entries := s.entries.map (p.next s a)},[],[],
    if p.reset then "RESET" else "SET",if p.reset then [] else warnLocal s p.scope⟩

def Plan.run (p : Plan) (s : State) : Result Output :=
  let a := p.request.decision s
  match a.issue with
  | some code => .error (.sql code)
  | none => .ok (p.successor s a)

end Identity


/-- Use a mode projection only for complete stock key pairs. Other
sessions still take the ordinary per-setting transition. -/
def transition (s : State) (cmd : GucCommand) (site : Site := .supplied) : Result Output :=
  match ModePlan.read? cmd with
  | some p => if p.eligible s then p.run s else ordinary s cmd site
  | none =>
    match Identity.read? cmd with
    | some p => if Identity.ready s then p.run s else ordinary s cmd site
    | none => ordinary s cmd site

structure Certificate (before : State) (cmd : GucCommand) (site : Site := .supplied) where
  output : Output
  input : legal before = true
  step : transition before cmd site = .ok output
  successor : legal output.state = true

/-- For each registered isolation level, the transition itself emits a
SQL error. The SQLSTATE may depend on an earlier transaction check. -/
theorem snapshot_transition_rejected
    (bad : snapshotDefect (.special scope (.snapshot token)) = true)
    (known : isolationDisplay s = some mode) (allowed : mode ∈ isolationModes) (site : Site) :
    ∃ code, transition s (.special scope (.snapshot token)) site = .error (.sql code) := by
  obtain ⟨code,failure⟩ := snapshot_defect_rejected bad s.snapshotTaken allowed
  cases phase : (s.phase != "failed")
  · exact ⟨"25P02",by simp [transition,ordinary,ModePlan.read?,Identity.read?,Stock.extract,GucContract.actionError,require,phase]; rfl⟩
  · exact ⟨code,by simp [transition,ordinary,ModePlan.read?,Identity.read?,Stock.extract,GucContract.actionError,require,phase,known,failure]; rfl⟩

theorem reset_transition_rejected (bad : resetDefect (.reset n) = true) (s : State) (site : Site) :
    ∃ code, transition s (.reset n) site = .error (.sql code) := by
  change isolatedName n.toLower = true at bad
  have ignored : ModePlan.read? (.reset n) = none := by
    simp [ModePlan.read?,Stock.extract,ModePlan.single,bad]
  cases phase : (s.phase != "failed")
  · exact ⟨"25P02",by simp [transition,ordinary,ignored,Identity.read?,Stock.extract,Identity.assignment?,GucContract.actionError,require,phase,bad]; rfl⟩
  · exact ⟨"0A000",by simp [transition,ordinary,ignored,Identity.read?,Stock.extract,Identity.assignment?,GucContract.actionError,require,phase,bad]; rfl⟩

namespace Stock

/-- A single, visible setting suffices for SHOW. Its display value is
read from the actual input state, including earlier writes in this call. -/
structure Readable (s : State) (n : String) where
  valid : legal s = true
  live : (s.phase != "failed") = true
  role : Role
  current : actor s = .ok role
  target : Entry
  lookup : entry s n = some target
  visible : canRead role target = true

def Readable.certificate (r : Readable s n) (single : n.toLower ≠ "all") :
    Certificate s (.show n) :=
  ⟨⟨s,[(r.target.name,false)],[[some r.target.current.display]],"SHOW",[]⟩,r.valid,by
    simp [transition,ModePlan.read?,Identity.read?,Stock.extract,ordinary,GucContract.actionError,
      require,r.live,showOne,single,r.lookup,r.current,r.visible,bind,Except.bind]; rfl,
    r.valid⟩

structure Completion (s : State) (p : Assignment) where
  valid : legal s = true
  live : (s.phase != "failed") = true
  role : Role
  current : actor s = .ok role
  target : Entry
  lookup : entry s p.name = some target
  stock : matchesEntry s p.name.toLower p.input target = true

def successor (s : State) (p : Assignment) (e : Entry) (v : Value) : Output :=
  ⟨write s e v p.scope,[],[],if p.reset then "RESET" else "SET",if p.reset then [] else warnLocal s p.scope⟩

private theorem set_registered {p : Assignment} {s : State} {a : Role} {e : Entry}
    (g : entry s p.name = some e) (a' : actor s = .ok a) (name : e.name.toLower = p.name.toLower)
    (free : independent p.name.toLower = true) :
    set .supplied s p.name p.input p.scope = registered .supplied s p.name p.input p.scope a e := by
  have hi : ["role","session_authorization"].contains p.name.toLower = false := by
    simp only [independent,Bool.and_eq_true,Bool.not_eq_true'] at free
    exact free.1.1.1
  have get : getForSet s p.name p.input = .ok (s,e) := by simp [getForSet,g]; rfl
  cases input : p.input <;>
    rw [input] at get <;>
    simp only [set,get,g,bind,Except.bind,name,hi,a'] <;> simp

private theorem start (c : Completion s p) (free : independent p.name.toLower = true)
    (found : decide? p.name.toLower p.input = some action) :
    set .supplied s p.name p.input p.scope = (do
      applyValue s c.target (← value s c.target action) p.scope) := by
  have hn := c.stock
  simp only [matchesEntry, Bool.and_eq_true, beq_iff_eq] at hn
  have name : c.target.name.toLower = p.name.toLower := hn.1.1
  rw [set_registered (p := p) c.lookup c.current name free]
  simp [registered,show (Site.supplied == Site.supplied) = true from rfl,c.stock,found]

private theorem applied (free : independent e.name.toLower = true) (s : State) (v : Value)
    (scope : GucScope) : applyValue s e v scope = .ok (write s e v scope) := by
  simp only [independent,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at free
  obtain ⟨⟨⟨roles,tx⟩,buf⟩,defaults⟩ := free
  simp at roles
  simp only [isolatedName] at tx
  simp only [applyValue,checkTransaction,isolatedName,tx,Bool.false_and, Bool.false_eq_true,
    beq_eq_false_iff_ne.mpr buf,defaults,beq_eq_false_iff_ne.mpr roles.1,beq_eq_false_iff_ne.mpr roles.2]
  rfl

private def run (s : State) (p : Assignment) : Result Output := do
  let t ← set .supplied s p.name p.input p.scope
  return ⟨t,[],[],if p.reset then "RESET" else "SET",if p.reset then [] else warnLocal s p.scope⟩

private theorem extract_run (cmd : GucCommand) (p : Assignment)
    (live : (s.phase != "failed") = true)
    (parsed : extract cmd = some p) (free : independent p.name.toLower = true) :
    transition s cmd = run s p := by
  have hi : isolatedName p.name.toLower = false := by
    simp only [independent,Bool.and_eq_true,Bool.not_eq_true'] at free
    exact free.1.1.2
  simp only [transition,ModePlan.disjoint parsed free,Identity.disjoint parsed free]
  cases cmd with
  | special sc form =>
    cases form with
    | timeZone z =>
      cases z <;> simp [extract] at parsed <;> subst p <;>
        simp [ordinary,require,GucContract.actionError,live] <;> rfl
    | _ => simp [extract] at parsed <;> subst p <;>
        simp [ordinary,require,GucContract.actionError,live] <;> rfl
  | readPath showValue ns =>
    cases showValue <;> simp [extract] at parsed
    subst p
    simp [ordinary,require,GucContract.actionError,live]
    rfl
  | reset n =>
    simp [extract] at parsed
    subst p
    change isolatedName n.toLower = false at hi
    simp [ordinary,require,GucContract.actionError,live,hi]
    rfl
  | _ => simp [extract] at parsed <;> subst p <;>
      simp [ordinary,require,GucContract.actionError,live] <;> rfl

structure Checked (cmd : GucCommand) where
  assignment : Assignment
  bound : extract cmd = some assignment
  free : independent assignment.name.toLower = true
  action : Action
  computed : decide? assignment.name.toLower assignment.input = some action

def inspect? (cmd : GucCommand) : Option (Checked cmd) := do
  match h : extract cmd with
  | some p =>
    if free : independent p.name.toLower then
      match found : decide? p.name.toLower p.input with
      | some a => return ⟨p,h,free,a,found⟩
      | _ => none
    else none
  | _ => none

theorem Checked.transfer (r : Checked cmd) (c : Completion s r.assignment) :
    transition s cmd = (do return successor s r.assignment c.target (← value s c.target r.action)) := by
  rw [extract_run cmd r.assignment c.live r.bound r.free]
  unfold run
  rw [start c r.free r.computed]
  have hn := c.stock
  simp only [matchesEntry, Bool.and_eq_true, beq_iff_eq] at hn
  have free : independent c.target.name.toLower = true := hn.1.1.symm ▸ r.free
  cases v : value s c.target r.action <;> simp [bind,Except.bind,applied free,successor] <;> rfl

/-- Before the first SET or RESET on an unreserved name, PostgreSQL
installs an empty placeholder. Its value images then follow exactly the
same write rule as an existing entry, even for SET LOCAL. -/
def install (s : State) (n : String) : State :=
  {s with entries := s.entries ++ [placeholder n]}

structure Fresh (s : State) (p : Assignment) where
  valid : legal s = true
  missing : entry s p.name = none
  closed : s.closedNames.contains p.name.toLower = true
  dotted : p.name.contains '.' = true
  spelling : GucContract.customName p.name = true
  freePrefix : s.reservedPrefixes.contains ((p.name.splitOn ".").headD "") = false
  scalar : match p.input with
    | .values xs => xs.length = 1
    | .defaultValue => True
    | .fromCurrent => False
  ready : Completion (install s p.name) p
  target : ready.target = placeholder p.name

theorem Checked.fresh_step (r : Checked cmd) (f : Fresh s r.assignment) :
    transition s cmd = transition (install s r.assignment.name) cmd := by
  let p := r.assignment
  have hi : ["role","session_authorization"].contains p.name.toLower = false := by
    have free := r.free
    simp only [independent,Bool.and_eq_true,Bool.not_eq_true'] at free
    exact free.1.1.1
  have get : getForSet s p.name p.input = .ok (install s p.name,f.ready.target) := by
    rw [f.target]
    have single := f.scalar
    cases input : r.assignment.input <;>
      simp [input] at single <;>
      simp only [p,getForSet,f.missing,f.closed,f.dotted,f.spelling,f.freePrefix] <;> rfl
  have name : f.ready.target.name.toLower = p.name.toLower := by rw [f.target]; rfl
  have active : (s.phase != "failed") = true := f.ready.live
  rw [extract_run cmd p active r.bound r.free, extract_run cmd p f.ready.live r.bound r.free]
  unfold run
  rw [set_registered (p := p) f.ready.lookup f.ready.current name r.free]
  have single := f.scalar
  change getForSet s r.assignment.name r.assignment.input = _ at get
  cases input : r.assignment.input <;> rw [input] at get <;>
    simp [input] at single <;>
    simp only [p,set,f.missing,f.closed,get,name,hi,f.ready.current,single,bind,Except.bind] <;> simp <;> rfl

theorem Checked.fresh_certificates (r : Checked cmd) (f : Fresh s r.assignment) :
    Nonempty (Certificate s cmd) ↔ Nonempty (Certificate (install s r.assignment.name) cmd) := by
  constructor
  · rintro ⟨c⟩
    exact ⟨⟨c.output,f.ready.valid,(r.fresh_step f).symm.trans c.step,c.successor⟩⟩
  · rintro ⟨c⟩
    exact ⟨⟨c.output,f.valid,(r.fresh_step f).trans c.step,c.successor⟩⟩

private theorem legal_images (s : State) (e : Entry) (current commit rollback : Value)
    (valid : legal s = true) (mem : e ∈ s.entries)
    (role : e.name ≠ "role") (auth : e.name ≠ "session_authorization")
    (idle : s.phase = "idle" → commit = current ∧ rollback = current) :
    legal (replace s {e with current, onCommit := commit, onRollback := rollback}) = true := by
  simp only [legal,Bool.and_eq_true] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hooks,phase⟩,roles⟩,who⟩,keys⟩,all⟩,snap⟩,first⟩,second⟩,members⟩ := valid
  let update := fun x : Entry => if x.name == e.name then
      {e with current,onCommit := commit,onRollback := rollback} else x
  have names : (s.entries.map update).map (·.name.toLower) = s.entries.map (·.name.toLower) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    simp [update]
    split
    · rename_i h; rw [h]
    · rfl
  change legal {s with entries := s.entries.map update} = true
  simp only [legal,Bool.and_eq_true,phase,roles,who,names,keys,snap,members,and_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · cases h : s.hooks? with
    | none => rfl
    | some obs =>
      rw [h] at hooks
      simp only [Option.all,HookCatalog.legal,Bool.and_eq_true,List.all_eq_true] at hooks ⊢
      refine ⟨hooks.1,?_⟩
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      unfold update
      split
      · exact hooks.2 e mem
      · exact hooks.2 y hy
  · rw [List.all_eq_true] at all ⊢
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    unfold update
    split
    · refine Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp (all e mem)).1,?_⟩
      by_cases hi : s.phase = "idle"
      · simp [hi,(idle hi).1,(idle hi).2]
        cases current
        simp [BEq.beq,instBEqValue.beq]
      · simp [hi]
    · exact all y hy
  · rw [List.any_eq_true] at first ⊢
    obtain ⟨x,hx,h⟩ := first
    have n := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
    refine ⟨update x,List.mem_map_of_mem hx,?_⟩
    rwa [show update x = x by simp [update,n,Ne.symm role]]
  · rw [List.any_eq_true] at second ⊢
    obtain ⟨x,hx,h⟩ := second
    have n := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
    refine ⟨update x,List.mem_map_of_mem hx,?_⟩
    rwa [show update x = x by simp [update,n,Ne.symm auth]]

theorem Checked.certificate (r : Checked cmd) (c : Completion s r.assignment)
    (success : value s c.target r.action = .ok v) : Nonempty (Certificate s cmd) := by
  have step := r.transfer c
  rw [success] at step
  refine ⟨⟨successor s r.assignment c.target v,c.valid,step,?_⟩⟩
  have hn := c.stock
  simp only [matchesEntry, Bool.and_eq_true, beq_iff_eq] at hn
  have role := bne_iff_ne.mp hn.1.2.1
  have auth := bne_iff_ne.mp hn.1.2.2
  have mem : c.target ∈ s.entries := List.mem_of_find?_eq_some c.lookup
  simp only [successor,write]
  split
  · split
    · exact c.valid
    · exact legal_images _ _ _ _ _ c.valid mem role auth (by simp)
  · rename_i active
    exact legal_images _ _ _ _ _ c.valid mem role auth (fun h => absurd (by simp [h]) active)

theorem Checked.excludes (r : Checked cmd) (c : Completion s r.assignment)
    (bad : r.action = .refuse code) : ¬ Nonempty (Certificate s cmd) := by
  rintro ⟨cert⟩
  have step := r.transfer c
  rw [bad,cert.step] at step
  change Except.ok _ = Except.error _ at step
  contradiction

/-! Session writes to stock settings that cannot be changed in a running
backend. PostgreSQL flattens lists and reads FROM CURRENT before canSet. -/
namespace Fixed

/-- The non-USERSET, non-SUSET names visible in pg_settings on the pinned
server. The differential check re-enumerates all five contexts. -/
def names : List String :=
  ["archive_cleanup_command", "archive_command", "archive_library", "archive_mode",
   "archive_timeout", "authentication_timeout", "autovacuum", "autovacuum_analyze_scale_factor",
   "autovacuum_analyze_threshold", "autovacuum_freeze_max_age", "autovacuum_max_workers",
   "autovacuum_multixact_freeze_max_age", "autovacuum_naptime", "autovacuum_vacuum_cost_delay",
   "autovacuum_vacuum_cost_limit", "autovacuum_vacuum_insert_scale_factor",
   "autovacuum_vacuum_insert_threshold", "autovacuum_vacuum_scale_factor",
   "autovacuum_vacuum_threshold", "autovacuum_work_mem", "bgwriter_delay", "bgwriter_flush_after",
   "bgwriter_lru_maxpages", "bgwriter_lru_multiplier", "block_size", "bonjour", "bonjour_name",
   "checkpoint_completion_target", "checkpoint_flush_after", "checkpoint_timeout",
   "checkpoint_warning", "cluster_name", "config_file", "data_checksums", "data_directory",
   "data_directory_mode", "data_sync_retry", "db_user_namespace", "debug_assertions",
   "debug_io_direct", "dynamic_shared_memory_type", "event_source", "external_pid_file",
   "file_extend_method", "fsync", "full_page_writes", "gss_accept_delegation", "hba_file",
   "hot_standby", "hot_standby_feedback", "huge_page_size", "huge_pages", "ident_file",
   "ignore_invalid_pages", "ignore_system_indexes", "in_hot_standby", "integer_datetimes",
   "jit_debugging_support", "jit_profiling_support", "jit_provider", "krb_caseins_users",
   "krb_server_keyfile", "listen_addresses", "log_autovacuum_min_duration", "log_checkpoints",
   "log_connections", "log_destination", "log_directory", "log_disconnections", "log_file_mode",
   "log_filename", "log_hostname", "log_line_prefix", "log_recovery_conflict_waits",
   "log_rotation_age", "log_rotation_size", "log_startup_progress_interval", "log_timezone",
   "log_truncate_on_rotation", "logging_collector", "max_connections", "max_files_per_process",
   "max_function_args", "max_identifier_length", "max_index_keys", "max_locks_per_transaction",
   "max_logical_replication_workers", "max_parallel_apply_workers_per_subscription",
   "max_pred_locks_per_page", "max_pred_locks_per_relation", "max_pred_locks_per_transaction",
   "max_prepared_transactions", "max_replication_slots", "max_slot_wal_keep_size",
   "max_standby_archive_delay", "max_standby_streaming_delay",
   "max_sync_workers_per_subscription", "max_wal_senders", "max_wal_size", "max_worker_processes",
   "min_dynamic_shared_memory", "min_wal_size", "old_snapshot_threshold", "port",
   "post_auth_delay", "pre_auth_delay", "primary_conninfo", "primary_slot_name",
   "recovery_end_command", "recovery_init_sync_method", "recovery_min_apply_delay",
   "recovery_prefetch", "recovery_target", "recovery_target_action", "recovery_target_inclusive",
   "recovery_target_lsn", "recovery_target_name", "recovery_target_time",
   "recovery_target_timeline", "recovery_target_xid", "remove_temp_files_after_crash",
   "reserved_connections", "restart_after_crash", "restore_command", "segment_size",
   "send_abort_for_crash", "send_abort_for_kill", "server_encoding", "server_version",
   "server_version_num", "shared_buffers", "shared_memory_size",
   "shared_memory_size_in_huge_pages", "shared_memory_type", "shared_preload_libraries", "ssl",
   "ssl_ca_file", "ssl_cert_file", "ssl_ciphers", "ssl_crl_dir", "ssl_crl_file",
   "ssl_dh_params_file", "ssl_ecdh_curve", "ssl_key_file", "ssl_library",
   "ssl_max_protocol_version", "ssl_min_protocol_version", "ssl_passphrase_command",
   "ssl_passphrase_command_supports_reload", "ssl_prefer_server_ciphers",
   "superuser_reserved_connections", "synchronous_standby_names", "syslog_facility",
   "syslog_ident", "syslog_sequence_numbers", "syslog_split_messages", "trace_recovery_messages",
   "track_activity_query_size", "track_commit_timestamp", "unix_socket_directories",
   "unix_socket_group", "unix_socket_permissions", "wal_block_size", "wal_buffers",
   "wal_decode_buffer_size", "wal_keep_size", "wal_level", "wal_log_hints",
   "wal_receiver_create_temp_slot", "wal_receiver_status_interval", "wal_receiver_timeout",
   "wal_retrieve_retry_interval", "wal_segment_size", "wal_sync_method", "wal_writer_delay",
   "wal_writer_flush_after"]

def lists : List String :=
  ["debug_io_direct", "listen_addresses", "log_destination", "shared_preload_libraries",
   "synchronous_standby_names", "unix_socket_directories"]

def restricted : List String :=
  ["config_file", "data_directory", "external_pid_file", "hba_file", "ident_file", "jit_provider",
   "krb_server_keyfile", "log_directory", "log_filename", "primary_conninfo",
   "shared_preload_libraries", "ssl_ciphers", "ssl_dh_params_file", "ssl_ecdh_curve",
   "ssl_max_protocol_version", "ssl_min_protocol_version", "ssl_passphrase_command",
   "unix_socket_directories"]

private def issue? (n : String) (input : GucAssignment) : Option String :=
  match input with
  | .fromCurrent => if restricted.contains n then none else some "55P02"
  | .values xs => some (if xs.length == 1 || lists.contains n then "55P02" else "22023")
  | .defaultValue => some "55P02"

structure Checked (cmd : GucCommand) where
  assignment : Assignment
  bound : extract cmd = some assignment
  free : independent assignment.name.toLower = true
  fixed : names.contains assignment.name.toLower = true
  code : String
  classified : issue? assignment.name.toLower assignment.input = some code

def inspect? (cmd : GucCommand) : Option (Checked cmd) := do
  match bound : extract cmd with
  | none => none
  | some p =>
    if free : independent p.name.toLower then
      if fixed : names.contains p.name.toLower then
        match found : issue? p.name.toLower p.input with
        | some code => return ⟨p,bound,free,fixed,code,found⟩
        | none => none
      else none
    else none

/-- Only the entry's access and list flags matter. Its current, reset,
commit and rollback images can vary independently subject to legality. -/
structure Completion (s : State) (p : Assignment) where
  valid : legal s = true
  live : (s.phase != "failed") = true
  role : Role
  current : actor s = .ok role
  target : Entry
  lookup : entry s p.name = some target
  name : target.name.toLower = p.name.toLower
  blocked : (target.context == "user" || target.context == "superuser") = false
  list : target.listInput = lists.contains p.name.toLower
  access : target.readRestricted = restricted.contains p.name.toLower

private theorem registered_error (c : Completion s p) (h : issue? p.name.toLower p.input = some code) :
    registered .supplied s p.name p.input p.scope c.role c.target = .error (.sql code) := by
  obtain ⟨noUser,noSuper⟩ := Bool.or_eq_false_iff.mp c.blocked
  have skip (input : GucAssignment) : matchesEntry s p.name.toLower input c.target = false := by
    have denied : permitted s p.name.toLower c.target = false := by
      unfold permitted
      split <;> simp [noUser,noSuper]
    simp [matchesEntry,metadata,denied]
  have deny : canSet c.role c.target = .error (.sql "55P02") := by
    simp [canSet,c.blocked,require]
    rfl
  cases i : p.input with
  | defaultValue =>
    simp [i,issue?] at h
    simp [registered,skip,deny,← h]
    rfl
  | fromCurrent =>
    simp [i,issue?] at h
    have read : canRead c.role c.target = true := by simp [canRead,c.access,h.1]
    simp [registered,skip,deny,read,require,← h.2]
    rfl
  | values xs =>
    simp only [i,issue?,Option.some.injEq] at h
    rw [← h]
    cases ok : (xs.length == 1 || lists.contains p.name.toLower) <;>
      simp only [registered,skip,Bool.and_false,Bool.false_eq_true,ite_false,flatten,c.list,
        ok,deny,require,ite_true] <;> rfl

theorem Checked.reject (r : Checked cmd) (c : Completion s r.assignment) :
    transition s cmd = .error (.sql r.code) := by
  rw [extract_run cmd r.assignment c.live r.bound r.free]
  unfold run
  rw [set_registered (p := r.assignment) c.lookup c.current c.name r.free, registered_error c r.classified]
  rfl

theorem Checked.excludes (r : Checked cmd) (c : Completion s r.assignment) :
    ¬ Nonempty (Certificate s cmd) := by
  rintro ⟨cert⟩
  have step := r.reject c
  rw [cert.step] at step
  contradiction

end Fixed


end Stock


namespace ModePlan

private theorem no_identity (p : Plan) (s : State) (e : Entry)
    (name : e.name = "role" ∨ e.name = "session_authorization") :
    p.next s e = e := by
  have missing : keys.find? (fun k => e.name.toLower == k.name ||
      (p.defaults && e.name.toLower == k.setting true)) = none := by
    rcases name with h | h <;> rw [h] <;> cases p.defaults <;> decide +kernel
  simp [Plan.next,Plan.images?,missing]

end ModePlan

/-- An image update keeps the setting inventory and hooks intact. It
must preserve idle equality and use registered names for both identities. -/
private theorem legal_reimage (s : State) (step : Entry → Entry) (valid : legal s = true)
    (updates : ∀ e, step e = e ∨ ∃ now commit rollback,
      step e = {e with current := now, onCommit := commit, onRollback := rollback} ∧
        (s.phase = "idle" → commit = now ∧ rollback = now))
    (keep : ∀ e ∈ s.entries, (e.name = "role" ∨ e.name = "session_authorization") →
      (e.name == "role" && e.current.display == "none" || (s.roles.map (·.name)).contains e.current.display) = true →
      (e.name == "role" && (step e).current.display == "none" ||
        (s.roles.map (·.name)).contains (step e).current.display) = true) :
    legal {s with entries := s.entries.map step} = true := by
  have same_name (e : Entry) : (step e).name = e.name := by
    rcases updates e with eq | ⟨_,_,_,eq,_⟩ <;> rw [eq] <;> rfl
  simp only [legal,Bool.and_eq_true] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hooks,phase⟩,roles⟩,who⟩,keys'⟩,all⟩,snap⟩,first⟩,second⟩,members⟩ := valid
  have names : (s.entries.map step).map (·.name.toLower) = s.entries.map (·.name.toLower) := by
    simp [List.map_map,Function.comp_def,same_name]
  simp only [legal,Bool.and_eq_true,phase,roles,who,names,keys',snap,members,and_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · cases h : s.hooks? with
    | none => rfl
    | some obs =>
      rw [h] at hooks
      simp only [Option.all,HookCatalog.legal,Bool.and_eq_true,List.all_eq_true] at hooks ⊢
      refine ⟨hooks.1,?_⟩
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      rcases updates y with eq | ⟨now,c,r,eq,_⟩ <;> rw [eq] <;> exact hooks.2 y hy
  · rw [List.all_eq_true] at all ⊢
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rcases updates y with eq | ⟨now,c,r,eq,idle⟩
    · rw [eq,all y hy]
    rw [eq]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨(Bool.and_eq_true_iff.mp (all y hy)).1,?_⟩
    by_cases h : s.phase = "idle"
    · obtain ⟨rfl,rfl⟩ := idle h
      cases r
      simp [BEq.beq,instBEqValue.beq]
    · simp [h]
  · rw [List.any_eq_true] at first ⊢
    obtain ⟨x,hx,h⟩ := first
    have n := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
    have current := keep x hx (.inl n) (by simpa [n] using h)
    exact ⟨step x,List.mem_map_of_mem hx,by simpa [same_name,n] using current⟩
  · rw [List.any_eq_true] at second ⊢
    obtain ⟨x,hx,h⟩ := second
    have n := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
    have current := keep x hx (.inr n) (by simpa [n] using h)
    exact ⟨step x,List.mem_map_of_mem hx,by simpa [same_name,n] using current⟩

namespace ModePlan

theorem Plan.legal_next (p : Plan) (s : State) (valid : legal s = true) :
    legal (p.successor s).state = true := by
  apply legal_reimage s (p.next s) valid
  · intro e
    unfold next
    split
    · exact .inl rfl
    · right
      split
      · exact ⟨_,_,_,rfl,fun _ => ⟨rfl,rfl⟩⟩
      · rename_i idle
        exact ⟨_,_,_,rfl,fun h => by simp [h] at idle⟩
  · intro e _ h ok
    rwa [no_identity p s e h]

structure Checked (cmd : GucCommand) where
  plan : Plan
  bound : read? cmd = some plan

def inspect? (cmd : GucCommand) : Option (Checked cmd) :=
  match h : read? cmd with
  | some p => some ⟨p,h⟩
  | none => none

theorem Checked.transfer (r : Checked cmd) (s : State) (stock : r.plan.eligible s = true) :
    transition s cmd = r.plan.run s := by
  simp [transition,r.bound,stock]

theorem Checked.iff_success (r : Checked cmd) (valid : legal s = true)
    (stock : r.plan.eligible s = true) :
    Nonempty (Certificate s cmd) ↔ r.plan.refused = false := by
  constructor
  · rintro ⟨cert⟩
    have step := cert.step
    rw [r.transfer s stock] at step
    apply Bool.eq_false_iff.mpr
    intro h
    simp [Plan.run,h] at step
  · intro ok
    exact ⟨⟨r.plan.successor s,valid,by rw [r.transfer s stock]; simp [Plan.run,ok],
      r.plan.legal_next s valid⟩⟩

end ModePlan

namespace Identity

/-- Literal writes can only select a registered name. An authorization
change clears any selected role, regardless of its previous value. -/
private theorem values (q : Request) (e : Entry) (s : State)
    (live : (q.decision s).issue = none) (target : e.name = "role" ∨ e.name = "session_authorization")
    (good : (e.name == "role" && e.current.display == "none" || existsRole s e.current.display) = true)
    (ok : (e.name == "role" && e.reset.display == "none" || existsRole s e.reset.display) = true) :
    let v := (q.decision s).value e
    (e.name == "role" && v.display == "none" || existsRole s v.display) = true := by
  rcases target with h|h <;> cases q with
  | restore b =>
    cases b <;> simp [Request.decision,Action.value,h] at good ok ⊢ <;> assumption
  | badList => contradiction
  | clear => simp [Request.decision,Action.value,h] at good ⊢ <;> assumption
  | named b n =>
    by_cases owned : existsRole s n = true
    · by_cases can : permitted s b n = true
      · cases b <;> simp [Request.decision,Action.value,h,owned,can] at good ⊢ <;> assumption
      · simp [Request.decision,Action.issue,owned,can] at live
    · simp [Request.decision,Action.issue,owned] at live

private theorem safe (p : Plan) (e : Entry) (s : State) (usable : ready s = true)
    (live : (p.request.decision s).issue = none) (mem : e ∈ s.entries)
    (target : e.name = "role" ∨ e.name = "session_authorization")
    (good : (e.name == "role" && e.current.display == "none" || existsRole s e.current.display) = true) :
    let v := (p.next s (p.request.decision s) e).current
    (e.name == "role" && v.display == "none" || existsRole s v.display) = true := by
  have reset := List.all_eq_true.mp (Bool.and_eq_true_iff.mp usable).2 e mem
  have ok : (e.name == "role" && e.reset.display == "none" || existsRole s e.reset.display) = true := by
    rcases target with h|h <;> simpa [h] using reset
  have v := values p.request e s live target good ok
  have ne : e.name.toLower ≠ "is_superuser" := by rcases target with h|h <;> rw [h] <;> decide +kernel
  cases h : (p.request.decision s).touches e <;>
    by_cases idle : s.phase = "idle" <;> cases sc : p.scope <;>
    simp [Plan.next,Plan.images,Action.writeImage,ModePlan.defaultsAfter,ModePlan.Images.ofEntry,
      h,idle,sc,ne,show (GucScope.implicit == GucScope.localScope) = false from rfl,
      show (GucScope.session == GucScope.localScope) = false from rfl,
      show (GucScope.localScope == GucScope.localScope) = true from rfl] <;>
    first | simpa using good | simpa using v

theorem Plan.legal_next (p : Plan) (s : State) (valid : legal s = true) (usable : ready s = true)
    (live : (p.request.decision s).issue = none) :
    legal (p.successor s (p.request.decision s)).state = true := by
  apply legal_reimage s (p.next s (p.request.decision s)) valid
  · intro e
    right
    unfold next
    split
    · exact ⟨_,_,_,rfl,fun _ => ⟨rfl,rfl⟩⟩
    · rename_i idle
      exact ⟨_,_,_,rfl,fun h => by simp [h] at idle⟩
  · intro e mem
    exact safe p e s usable live mem

structure Checked (cmd : GucCommand) (f : Facts) where
  plan : Plan
  other : ModePlan.read? cmd = none
  bound : read? cmd = some plan
  action : Action
  resolved : plan.request.resolve? f = some action

def inspect? (cmd : GucCommand) (f : Facts) : Option (Checked cmd f) := do
  if other : ModePlan.read? cmd = none then
    match bound : read? cmd with
    | some p => match resolved : p.request.resolve? f with
      | some a => return ⟨p,other,bound,a,resolved⟩
      | none => none
    | none => none
  else none

theorem Checked.transfer (r : Checked cmd f) (usable : ready s = true) (agree : f.Agree s) :
    transition s cmd =
    match r.action.issue with
    | some code => .error (.sql code)
    | none => .ok (r.plan.successor s r.action) := by
  simp [transition,r.other,r.bound,usable,Plan.run,Request.refines _ r.resolved agree]

theorem Checked.iff_success (r : Checked cmd f) (valid : legal s = true)
    (usable : ready s = true) (agree : f.Agree s) :
    Nonempty (Certificate s cmd) ↔ r.action.issue = none := by
  have act := Request.refines _ r.resolved agree
  constructor
  · rintro ⟨c⟩
    have h := c.step
    rw [r.transfer usable agree] at h
    cases res : r.action.issue <;> simp [res] at h ⊢
  · intro good
    have ok := r.plan.legal_next s valid usable (by rw [act,good])
    rw [act] at ok
    exact ⟨⟨_,valid,by rw [r.transfer usable agree];simp [good],ok⟩⟩

/-- A named assignment without a role inventory. Keep the target and
scope, and characterize both the error order and the successful state
for each legal session. RESET, DEFAULT and ROLE NONE are separate actions. -/
structure Named (cmd : GucCommand) where
  plan : Plan
  other : ModePlan.read? cmd = none
  bound : read? cmd = some plan
  authorization : Bool
  name : String
  named : plan.request = .named authorization name

def namedAssignment? (cmd : GucCommand) : Option (Named cmd) := do
  if other : ModePlan.read? cmd = none then
    match bound : read? cmd with
    | some p =>
      match named : p.request with
      | .named a n => return ⟨p,other,bound,a,n,named⟩
      | _ => none
    | none => none
  else none

namespace Named

def present (r : Named cmd) (s : State) := (s.roles.map (·.name)).contains r.name

def allowed (r : Named cmd) (s : State) : Bool :=
  (principal s r.authorization).any fun actor =>
    actor.superuser || actor.name == r.name || (!r.authorization && actor.settable.contains r.name)

def action (r : Named cmd) : Action :=
  if r.authorization then .authorize r.name else .selectRole r.name

theorem outcome (r : Named cmd) (usable : ready s = true) (site : Site) :
    transition s cmd site =
      if !r.present s then .error (.sql "22023")
      else if !r.allowed s then .error (.sql "42501")
      else .ok (r.plan.successor s r.action) := by
  have decision : r.plan.request.decision s =
      (if !r.present s then .refuse "22023" else if !r.allowed s then .refuse "42501" else r.action) := by
    rw [r.named]
    rfl
  have good : r.action.issue = none := by unfold action; split <;> rfl
  cases hp : r.present s <;> cases ha : r.allowed s <;>
    simp [transition,r.other,r.bound,usable,Plan.run,decision,hp,ha,good] <;> rfl

theorem iff_success (r : Named cmd) (valid : legal s = true) (usable : ready s = true) (site : Site) :
    Nonempty (Certificate s cmd site) ↔ r.present s = true ∧ r.allowed s = true := by
  constructor
  · rintro ⟨c⟩
    have h := c.step
    rw [r.outcome usable site] at h
    cases hp : r.present s <;> cases ha : r.allowed s <;> simp_all
  · rintro ⟨hp,ha⟩
    have act : r.plan.request.decision s = r.action := by
      change existsRole s r.name = true at hp
      change permitted s r.authorization r.name = true at ha
      simp [r.named,Request.decision,hp,ha,action]
    have success : (r.plan.request.decision s).issue = none := by
      rw [act]
      unfold action
      split <;> rfl
    have ok := r.plan.legal_next s valid usable success
    rw [act] at ok
    exact ⟨⟨_,valid,by rw [r.outcome usable site];simp [hp,ha],ok⟩⟩

theorem exact_output (r : Named cmd) (usable : ready s = true) (c : Certificate s cmd site) :
    c.output = r.plan.successor s r.action := by
  obtain ⟨hp,ha⟩ := (r.iff_success c.input usable site).mp ⟨c⟩
  have h := c.step
  rw [r.outcome usable site] at h
  simpa [hp,ha] using h.symm

end Named
end Identity


end SQLean.SessionGucContract
