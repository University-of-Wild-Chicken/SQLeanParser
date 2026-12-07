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
  deriving Repr, BEq, Inhabited

def legal (s : State) : Bool :=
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
    let ord := [("mdy","MDY"),("dmy","DMY"),("ymd","YMD")].lookup key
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

private def numericSetting (e : Entry) (v : String) : Result String := do
  let chars := v.toList
  let digits := chars.takeWhile Char.isDigit
  let some n := (String.ofList digits).toNat? | throw .outside
  within (toString n == String.ofList digits)
  let suffix := String.ofList (chars.drop digits.length)
  if e.unit == "kB" then
    let some scale := ([("",1),("kB",1),("MB",1024),("GB",1048576),("TB",1073741824)] : List (String × Nat)).lookup suffix | throw .outside
    let amount := n * scale
    require (e.min ≤ (amount : Int) && (amount : Int) ≤ e.max) "22023"
    if amount == 0 then return "0"
    for (unit,factor) in ([("TB",1073741824),("GB",1048576),("MB",1024)] : List (String × Nat)) do
      if amount % factor == 0 then return toString (amount / factor) ++ unit
    return toString amount ++ "kB"
  within (e.unit.isEmpty && suffix.isEmpty)
  require (e.min ≤ (n : Int) && (n : Int) ≤ e.max) "22023"
  return toString n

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
   "transaction_read_only","transaction_deferrable","quote_all_identifiers"].contains n

private def enumNames (n : String) := ["bytea_output","xmloption","stats_fetch_consistency",
  "default_transaction_isolation","transaction_isolation","session_replication_role","plan_cache_mode",
  "constraint_exclusion","client_min_messages","intervalstyle"].contains n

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

private def normalize (s : State) (e : Entry) (v : String) : Result String := do
  let n := e.name.toLower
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
  if e.vartype == "bool" && boolNames n then
    if GucContract.accepts v true then return "on"
    if GucContract.accepts v false then return "off"
    throw (.sql "22023")
  if e.vartype == "enum" && enumNames n then
    if n == "constraint_exclusion" then
      if ["true","yes","1"].contains v.toLower then return "on"
      if ["false","no","0"].contains v.toLower then return "off"
    if n == "client_min_messages" then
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
  if e.vartype == "integer" && ["work_mem","maintenance_work_mem","from_collapse_limit","extra_float_digits"].contains n then
    return ← numericSetting e v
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
  boolNames n || enumNames n || (e.vartype == "placeholder" && GucContract.customName n) ||
  ["dateStyle".toLower,"timezone","client_encoding","search_path","application_name","role","session_authorization",
   "work_mem","maintenance_work_mem","from_collapse_limit","extra_float_digits","parallel_tuple_cost",
   "parallel_setup_cost","hash_mem_multiplier","wal_skip_threshold","statement_timeout","lc_numeric",
   "temp_buffers","max_stack_depth","icu_validation_level","debug_parallel_query","plpgsql.extra_errors","plpgsql.extra_warnings",
   "lc_messages","default_tablespace","max_parallel_workers","default_text_search_config"].contains n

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

private def set (s : State) (n : String) (input : GucAssignment) (scope : GucScope) : Result State := do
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
      within (resetSafe e)
      if ["role","session_authorization"].contains e.name.toLower then
        let _ ← checkRole env e.name.toLower e.reset.display
      pure e.reset
    | some text =>
      if input == .fromCurrent && e.name.toLower == "timezone" then
        pure ⟨e.current.display,true⟩
      else pure ⟨← normalize env e text,true⟩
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
    env ← set env (pref ++ name) (.values [.text val]) scope
  let warnings := if !defaults && s.phase == "idle" then ["SET TRANSACTION can only be used in transaction blocks"] else []
  return ⟨env,[],[],"SET",warnings⟩

def transition (s : State) (cmd : GucCommand) : Result Output := do
  if let some code := GucContract.actionError cmd then throw (.sql code)
  require (s.phase != "failed") "25P02"
  let writeSetting := fun (n : String) (input : GucAssignment) (scope : GucScope) => do
    return Output.mk (← set s n input scope) [] [] "SET" (warnLocal s scope)
  match cmd with
  | .showAll => showOne s "all"
  | .show n => showOne s n
  | .readPath true ns => showOne s (String.intercalate "." ns)
  | .readPath false ns => return ⟨← set s (String.intercalate "." ns) .defaultValue .implicit,[],[],"RESET",[]⟩
  | .reset n => return ⟨← set s n .defaultValue .implicit,[],[],"RESET",[]⟩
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
        let out ← applyValue s e ⟨← intervalZone text fields,true⟩ sc
        return ⟨out,[],[],"SET",warnLocal s sc⟩

structure Certificate (before : State) (cmd : GucCommand) where
  output : Output
  input : legal before = true
  step : transition before cmd = .ok output
  successor : legal output.state = true

end SQLean.SessionGucContract
