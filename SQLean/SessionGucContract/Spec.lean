import SQLean.SystemConfigContract.Spec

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
private def identifierList (n : String) := ["output_plugin_libraries","session_preload_libraries"].contains n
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

private def flatten (s : State) (e : Entry) (xs : List ConfigValue) : Result String := do
  require (xs.length == 1 || e.listInput) "22023"
  let quoteAll := ((entry s "quote_all_identifiers").map (·.current.display)).getD "off" == "on"
  let quote := fun (name : String) =>
    if !quoteAll && simpleIdent name && !s.quoteKeywords.contains name then name else "\"" ++ name.replace "\"" "\"\"" ++ "\""
  return String.intercalate ", " (xs.map fun
    | .text t => if e.listQuote then quote t else t
    | v => SystemConfigContract.spelling v)

private def dateStyle (e : Entry) (v : String) : Result String := do
  let [base,order] := e.current.display.splitOn ", " | throw .outside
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
  return style.getD base ++ ", " ++ ordering.getD (if style == some "German" then "DMY" else order)

private def memoryDisplay (amount : Nat) : String := Id.run do
  if amount == 0 then return "0"
  for (unit,factor) in ([("TB",1073741824),("GB",1048576),("MB",1024)] : List (String × Nat)) do
    if amount % factor == 0 then return toString (amount / factor) ++ unit
  return toString amount ++ "kB"

private def numericSetting (e : Entry) (v : String) : Result String := do
  if e.unit.isEmpty && v.startsWith "-" then
    let signed ← known v.toInt?
    within (toString signed == v)
    require (e.min ≤ signed && signed ≤ e.max) "22023"
    return v
  let chars := v.toList
  let digits := chars.takeWhile Char.isDigit
  let some n := (String.ofList digits).toNat? | throw .outside
  within (toString n == String.ofList digits)
  let suffix := String.ofList (chars.drop digits.length)
  if e.unit == "kB" || e.unit == "8kB" then
    -- Bare numbers count catalog units. A memory suffix is rounded to the
    -- nearest block, with half-block ties going to the even block count.
    let block := if e.unit == "8kB" then 8 else 1
    let some scale := ([("",block),("kB",1),("MB",1024),("GB",1048576),("TB",1073741824)] : List (String × Nat)).lookup suffix | throw .outside
    let amount := n * scale
    let q := amount / block
    let rem := 2 * (amount % block)
    let units := if rem > block || (rem == block && q % 2 == 1) then q+1 else q
    require (e.min ≤ (units : Int) && (units : Int) ≤ e.max) "22023"
    return memoryDisplay (units * block)
  within (e.unit.isEmpty && suffix.isEmpty)
  require (e.min ≤ (n : Int) && (n : Int) ≤ e.max) "22023"
  return toString n

/-- PG16 reports vacuum delays in the largest integral time unit. Restrict
the decimal profile to whole microseconds, avoiding binary display rounding. -/
private def vacuumDelay (e : Entry) (v : String) : Result String := do
  within (e.unit == "ms" && e.min == 0 && e.max == 100)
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

private def integerNames (n : String) :=
  ["work_mem","maintenance_work_mem","from_collapse_limit","extra_float_digits",
   "default_statistics_target","geqo_threshold","gin_fuzzy_search_limit","scram_iterations",
   "max_parallel_workers","max_parallel_maintenance_workers","max_parallel_workers_per_gather",
   "min_parallel_table_scan_size","min_parallel_index_scan_size","wal_skip_threshold"].contains n

private def costNames (n : String) :=
  ["parallel_setup_cost","parallel_tuple_cost","seq_page_cost","jit_above_cost","hash_mem_multiplier"].contains n

/-- Exact integral values with at most six significant digits have an
ordinary decimal display under the server's real-valued GUC formatter. -/
private def integralCost (e : Entry) (v : String) : Result String := do
  require (v.toLower != "nan") "22023"
  let raw ← match v.splitOn "." with
    | [n] => pure n
    | [n,f] => do
      within (!f.isEmpty && f.toList.all (· == '0'))
      pure n
    | _ => throw .outside
  let n ← known raw.toInt?
  within (raw == toString n && n.natAbs ≤ 999999 && e.unit.isEmpty)
  require (e.min ≤ n && (e.name.toLower != "hash_mem_multiplier" || n ≤ e.max)) "22023"
  return raw

private def two (n : Nat) := (if n < 10 then "0" else "") ++ toString n

private def zoneOffset (n : Nat) (negative : Bool) :=
  let hm := two (n / 60) ++ (if n % 60 == 0 then "" else ":" ++ two (n % 60))
  let sign := if negative && n != 0 then "-" else "+"
  "<" ++ sign ++ hm ++ ">" ++ (if sign == "+" then "-" else "+") ++ hm

private def timeZone (s : State) (v : String) : Result String := do
  if let some z := s.timeZones.find? (fun n => n.toLower == v.toLower) then return z
  let negative := v.startsWith "-"
  let digits := if negative || v.startsWith "+" then (v.drop 1).toString else v
  let (hours,mins) ← match digits.splitOn "." with
    | [h] => pure (h,0)
    | [h,"5"] => pure (h,30)
    | [h,"25"] => pure (h,15)
    | [h,"75"] => pure (h,45)
    | _ => throw .outside
  let hh ← known hours.toNat?
  within (hh < 16)
  return zoneOffset (hh*60+mins) negative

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
  return zoneOffset minutes (s.startsWith "-")

private def boolNames (n : String) := (n.startsWith "enable_" && !n.contains '.') ||
  ["geqo","jit","plpgsql.check_asserts","check_function_bodies","escape_string_warning",
   "standard_conforming_strings","default_transaction_read_only","default_transaction_deferrable",
   "transaction_read_only","transaction_deferrable","quote_all_identifiers","parallel_leader_participation",
   "row_security","track_io_timing","allow_system_table_mods","allow_in_place_tablespaces",
   "lo_compat_privileges","plpgsql.print_strict_params","default_with_oids"].contains n

private def enumNames (n : String) := ["bytea_output","xmloption","stats_fetch_consistency",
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
  deriving BEq

/-- PG reports the greatest integral time unit and zero without a unit. -/
private def timeoutDisplay (ms : Nat) : String := Id.run do
  if ms == 0 then return "0"
  for (unit,factor) in ([("d",86400000),("h",3600000),("min",60000),("s",1000)] : List (String × Nat)) do
    if ms % factor == 0 then return toString (ms / factor) ++ unit
  return toString ms ++ "ms"

private def timeoutValue (e : Entry) (v : String) : Result String := do
  within (e.vartype == "integer" && e.unit == "ms" && e.min == 0 && e.max == 2147483647)
  let negative := v.startsWith "-"
  let chars := if negative then v.toList.tail else v.toList
  let (digits,tail) := chars.span Char.isDigit
  within (digits.length ≤ 10)
  let decimal ← known (String.ofList digits).toNat?
  -- parse_int tries base-zero strtol first. A trailing 8 or 9
  -- leaves an invalid unit. A decimal point instead triggers strtod
  -- on the original text, including any leading zero digits.
  let octal := digits.length > 1 && digits.head? == some '0'
  require (!octal || digits.all (· ≤ '7')) "22023"
  let n := if octal then digits.foldl (fun a c => 8*a + (c.toNat - '0'.toNat)) 0 else decimal
  let (fraction,rest) ← if tail.head? == some '.' then do
      let (f,rest) := tail.tail.span Char.isDigit
      within (!f.isEmpty && f.length ≤ 3)
      pure (some (f.length, ← known (String.ofList f).toNat?),rest)
    else pure (none,tail)
  let suffix := String.ofList (rest.dropWhile (· == ' '))
  let scale ← known (([("",1),("ms",1),("s",1000),("min",60000),("h",3600000),
    ("d",86400000)] : List (String × Nat)).lookup suffix)
  let ms ← match fraction with
    | none => pure (n * scale)
    | some (k,f) => do
      -- Whole milliseconds from fractions of a second. Larger units
      -- first round to minutes or seconds in the server's unit table.
      within (suffix == "s")
      pure (decimal * 1000 + f * 10 ^ (3-k))
  require ((!negative || ms == 0) && ms ≤ 2147483647) "22023"
  return timeoutDisplay ms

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
  if n == 0 then return zoneOffset 0 false
  let hms := "00:00:" ++ two n
  return "<+" ++ hms ++ ">-" ++ hms

private def bootstrapValue (e : Entry) (n v : String) : Option (Result String) := Id.run do
  if ["statement_timeout","lock_timeout"].contains n then return some (timeoutValue e v)
  if n == "timezone_abbreviations" && v == "Default" then return some (.ok v)
  if n == "client_encoding" && e.reset.display == "UTF8" then
    if ["latin1","latin_1","latin-1"].contains v.toLower then return some (.ok "LATIN1")
    if ["win1252","win_1252","win-1252"].contains v.toLower then return some (.ok "WIN1252")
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

private def keywords (n v : String) : Result String := do
  let allowed := if n == "createrole_self_grant" then ["set","inherit"] else ["view","foreign-table"]
  -- Quoted list elements have their own scanner and case rules.
  within (v.toList.all (fun c => c.isAlpha || c == '-' || c == '_' || c == ' ' || c == ','))
  if v.trimAscii.isEmpty then return v
  require ((v.splitOn ",").all (fun part => allowed.contains part.trimAscii.toString.toLower)) "22023"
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
    within (["utf8","utf-8","unicode"].contains v.toLower && e.reset.display == "UTF8")
    return "UTF8"
  if n == "search_path" then return v
  if n == "application_name" then
    within (v.utf8ByteSize ≤ 63 && v.toList.all (fun c => 32 ≤ c.toNat && c.toNat < 127))
    return v
  if e.vartype == "placeholder" && GucContract.customName n then return v
  if e.vartype == "string" && ["plpgsql.extra_errors","plpgsql.extra_warnings"].contains n then
    within (["all","none","shadowed_variables","too_many_rows","strict_multi_assignment"].contains v.toLower)
    return v
  if e.vartype == "bool" && boolNames n then
    if GucContract.accepts v true then
      require (n != "default_with_oids") "0A000"
      return "on"
    if GucContract.accepts v false then return "off"
    throw (.sql "22023")
  if e.vartype == "enum" && enumNames n then
    if ["constraint_exclusion","debug_parallel_query","compute_query_id","synchronous_commit"].contains n then
      if ["true","yes","1"].contains v.toLower then return "on"
      if ["false","no","0"].contains v.toLower then return "off"
    if ["client_min_messages","icu_validation_level"].contains n then
      if v.toLower == "debug" then return "debug2"
      if v.toLower == "info" then return "info"
    let some out := e.enums.find? (fun x => x.toLower == v.toLower) | throw (.sql "22023")
    return out
  -- Builds without prefetch reject nonzero values in the check hook. A
  -- nonzero observed setting or reset value witnesses prefetch support.
  if n == "effective_io_concurrency" && e.vartype == "integer" then
    let display ← numericSetting e v
    within (display == "0" || [e.current.display,e.reset.display].any (fun s => s.toNat?.any (· > 0)))
    return display
  if e.vartype == "integer" && integerNames n then
    return ← numericSetting e v
  if e.vartype == "real" && costNames n then return ← integralCost e v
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

private def applyValue (s : State) (e : Entry) (val : Value) (scope : GucScope) : Result State := do
  let n := e.name.toLower
  checkTransaction s e val.display
  -- The local-buffer lock also applies to RESET and RESET ALL.
  if n == "temp_buffers" && s.hooks?.any (·.tempBuffersUsed) then
    require (e.current.display == val.display) "22023"
  if isolatedName n && s.phase == "idle" then return s
  let mut out := write s e val (if isolatedName n then .localScope else scope)
  if n.startsWith "default_transaction_" then
    within (!s.recovery)
    if let some tx := entry out (n.drop 8).toString then
      let effective ← known (entry out n)
      let image := fun (v : Value) => Value.mk v.display false
      out := replace out {tx with
        current := if s.phase == "idle" then image effective.current else tx.current
        onCommit := image effective.onCommit, onRollback := image effective.onRollback}
  if n == "session_authorization" then
    let roleEntry ← known (entry out "role")
    out := write out roleEntry ⟨"none",val.overridden⟩ scope
  if n == "role" || n == "session_authorization" then
    let current ← actor out
    if let some su := entry out "is_superuser" then
      out := write out su ⟨if current.superuser then "on" else "off",false⟩ scope
  return out

private def resetSafe (e : Entry) :=
  let n := e.name.toLower
  boolNames n || enumNames n || integerNames n || costNames n || n == "vacuum_cost_delay" ||
  (e.vartype == "placeholder" && GucContract.customName n) ||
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

private def set (site : Site) (s : State) (n : String) (input : GucAssignment) (scope : GucScope) : Result State := do
  if let .values xs := input then
    if (entry s n).isNone && s.closedNames.contains n.toLower then require (xs.length == 1) "22023"
  let (env,e) ← getForSet s n input
  if ["role","session_authorization"].contains e.name.toLower then within (s.phase == "idle")
  let a ← actor env
  let supplied ← match input with
    | .values xs => some <$> flatten env e xs
    | .fromCurrent => do require (canRead a e) "42501"; pure (some e.current.display)
    | .defaultValue => pure none
  canSet a e
  let val ← match supplied with
    | none => do
      require (!isolatedName e.name.toLower) "0A000"
      within (resetSafe e || (site == .bootstrap &&
        ["lock_timeout","timezone_abbreviations","effective_io_concurrency","restrict_nonsystem_relation_kind","output_plugin_libraries",
         "default_table_access_method","wal_skip_threshold","session_preload_libraries","lc_time",
         "debug_discard_caches","createrole_self_grant"].contains e.name.toLower))
      if ["role","session_authorization"].contains e.name.toLower then
        let _ ← checkRole env e.name.toLower e.reset.display
      pure e.reset
    | some text =>
      if input == .fromCurrent && e.name.toLower == "timezone" then
        pure ⟨e.current.display,true⟩
      else pure ⟨← normalize site env e text,true⟩
  applyValue env e val scope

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

def transition (s : State) (cmd : GucCommand) (site : Site := .supplied) : Result Output := do
  if let some code := GucContract.actionError cmd then throw (.sql code)
  require (s.phase != "failed") "25P02"
  let writeSetting := fun (n : String) (input : GucAssignment) (scope : GucScope) => do
    return Output.mk (← set site s n input scope) [] [] "SET" (warnLocal s scope)
  match cmd with
  | .showAll => showOne s "all"
  | .show n => showOne s n
  | .readPath true ns => showOne s (String.intercalate "." ns)
  | .readPath false ns => return ⟨← set site s (String.intercalate "." ns) .defaultValue .implicit,[],[],"RESET",[]⟩
  | .reset n => return ⟨← set site s n .defaultValue .implicit,[],[],"RESET",[]⟩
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
    | .snapshot _ =>
      if sc == .localScope then throw (.sql "0A000")
      require (!s.snapshotTaken) "25001"
      if (entry s "transaction_isolation").any (fun e =>
          ["read committed","read uncommitted"].contains e.current.display) then throw (.sql "0A000")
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

structure Certificate (before : State) (cmd : GucCommand) (site : Site := .supplied) where
  output : Output
  input : legal before = true
  step : transition before cmd site = .ok output
  successor : legal output.state = true

end SQLean.SessionGucContract
