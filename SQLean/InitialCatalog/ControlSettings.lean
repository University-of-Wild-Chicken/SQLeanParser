import SQLean.InitialCatalog.Settings
import SQLean.SessionGucContract.Checker

/-! Independent SET commands on an idle bootstrap backend. A projection is
for one setting only. Neither an open catalog nor a prior session image is
completed from this profile. -/
namespace SQLean.InitialCatalog.ControlSettings
open Advanced SessionGucContract
open Lean (Json toJson)
open RoutinePropertyContract (Estimate)
open RoutinePropertyContract.Estimate (nearest binary64)

abbrev Result := Except String String

private def invalid : Result := .error "22023"

/-- PostgreSQL 16 converts memory to the catalog unit and rounds to the next
smaller named unit first. These factors are exact binary powers. In particular,
a fractional GB rounds to MB before the final conversion to integer kB. -/
def kilobytes (unit : String) (n d : Nat) : Option Nat := do
  let (a,b) := binary64 n d
  match unit with
  | "" => return nearest a b
  | "B" => return nearest a (b * 1024)
  | "kB" => return nearest (nearest (a * 1024) b) 1024
  | "MB" => return nearest (a * 1024) b
  | "GB" => return nearest (a * 1024) b * 1024
  | "TB" => return nearest (a * 1024) b * 1048576
  | _ => none

def workMem (negative : Bool) (kB : Nat) : Result :=
  if !negative && 64 ≤ kB && kB ≤ 2147483647 then .ok (memoryDisplay kB) else invalid

theorem workMem_valid (negative : Bool) (kB : Nat) :
    (workMem negative kB).isOk = true ↔ negative = false ∧ 64 ≤ kB ∧ kB ≤ 2147483647 := by
  simp [workMem, invalid, and_assoc]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (by decide) (by assumption)

private def unsigned (s : String) :=
  if s.startsWith "+" || s.startsWith "-" then (s.drop 1).toString else s

private def bounded (s : String) : Option (Nat × Nat) := do
  let (n,d) ← realRatio s
  guard (n ≤ 10^300 && d ≤ 10^300)
  return (n,d)

/-- Base-zero strtol starts the integer reader. The decimal point or
exponent at its stopping position selects strtod on the original spelling.
In particular a sign before a leading dot prevents a restart. -/
private def memory (text : String) : Option Result := do
  let raw := text.trimAscii.toString
  guard (raw.utf8ByteSize ≤ 256)
  let suffix := String.ofList (raw.toList.reverse.takeWhile Char.isAlpha).reverse
  let token := unsigned (raw.dropEnd suffix.length).trimAscii.toString
  guard (!token.toLower.startsWith "0x" && !suffix.toLower.startsWith "x")
  let (digits,rest) := token.toList.span Char.isDigit
  if digits.isEmpty && !text.startsWith "." then return invalid
  let octal := digits.length > 1 && digits.head? == some '0'
  if octal && !digits.all (· ≤ '7') then return invalid
  guard (digits.length ≤ 18)
  let (n,d) ← if octal && rest.isEmpty then
      pure (digits.foldl (fun a c => 8*a + (c.toNat - '0'.toNat)) 0,1)
    else bounded token
  let some kB := kilobytes suffix n d | return invalid
  return workMem (raw.startsWith "-") kB

/-- For real-valued millisecond settings the next-unit rounding is the
last rounding. Only expose exact integral milliseconds after the binary64
multiplication back from microseconds. -/
private def delay (v : String) : Option Result := do
  let raw := v.trimAscii.toString
  guard (raw.endsWith "ms")
  let (n,d) ← bounded (raw.dropEnd 2).trimAscii.toString
  let (a,b) := binary64 n d
  let (p,q) := binary64 1 1000
  let (x,y) := binary64 (a*q) (b*p)
  let (r,s) := binary64 (nearest x y * p) q
  if r > 100*s then return invalid
  guard (r % s == 0)
  return .ok (if r == 0 then "0" else toString (r / s) ++ "ms")

private def stock (key : String) (v : String) : Option Result := do
  match ← Stock.decide? key (.values [.text v]) with
  | .display s => return .ok s
  | .refuse code => return .error code
  | _ => none

private def seed (v : String) : Option Result := do
  let raw := v.trimAscii.toString
  let (n,d) ← bounded (unsigned raw)
  let (a,b) := binary64 n d
  if a > b then return invalid
  -- Both parameters use the nonnegative real reader with SHOW's %g.
  stock "seq_page_cost" raw

private def timeout (key v : String) : Option Result := do
  if let some r := stock key v then return r
  let raw := v.trimAscii.toString
  if raw.startsWith "+." || raw.startsWith "-." ||
      (!raw.isEmpty && raw.toList.all Char.isAlpha) then return invalid
  if raw.endsWith "m" && (raw.dropEnd 1).toString.toNat?.isSome then return invalid
  none

private def offset (v : String) : Option Result := do
  let token := unsigned v.trimAsciiStart.toString
  if let some (n,d) := bounded token then
    guard (n ≤ 500000*d)
    let m : TimeZoneOffset.Magnitude := ⟨n,d⟩
    return TimeZoneOffset.check (v.trimAsciiStart.toString.startsWith "-") m.seconds
  -- Failure to consume the entire numeric token still permits a POSIX
  -- spec. In particular, "1 " and "1e" can denote zones. A pair of digit
  -- runs separated by a point and followed by whitespace has a second
  -- offset with unconsumed trailing input. A bare exponent sign lacks
  -- the displacement that would be required after the abbreviation.
  if token == "." then return invalid
  if token != token.trimAsciiEnd.toString then
    let [whole,part] := token.trimAsciiEnd.toString.splitOn "." | none
    guard (whole.toNat?.isSome && part.toNat?.isSome)
    return invalid
  let [base,power] := token.toLower.splitOn "e" | none
  let m ← base.toNat?
  if ["+","-"].contains power then return invalid
  -- These nonzero positive powers overflow strtod, even for a single digit.
  guard (m > 0 && (power.toNat?).any (· ≥ 309))
  return invalid

private def zone (v : String) : Option Result := do
  if ["Invalid/City","unknown_zone"].contains v then return invalid
  if (v.startsWith "UTC+" || v.startsWith "UTC-") && v.length == 5 &&
      (v.drop 4).toString.toNat?.isSome then return .ok v
  offset v

private def legacyDate (v : String) : Option Result := do
  match (v.toLower.splitOn ",").map (·.trimAscii.toString) with
  | ["euro"] => return .ok "ISO, DMY"
  | ["default","iso"] | ["iso","default"] => return .ok "ISO, MDY"
  | _ => none

private def word (v : String) : Bool :=
  !v.isEmpty && v.utf8ByteSize < 64 && v.toList.all fun c => c.isAlpha || c == '_'

private def scalar (key v : String) : Option (String × Result) := do
  match key with
  | "work_mem" => return ("integer-memory", ← memory v)
  | "geqo_seed" => return ("unit-real", ← seed v)
  | "vacuum_cost_delay" => return ("real-milliseconds", ← delay v)
  | "idle_in_transaction_session_timeout" | "idle_session_timeout"
  | "lock_timeout" | "statement_timeout" => return ("integer-timeout", ← timeout key v)
  | "timezone" => return ("time-zone", ← zone v)
  | "datestyle" => return ("legacy-date-style", ← legacyDate v)
  | "application_name" => return ("application-name", ← stock key v)
  | "lc_numeric" =>
    guard (v == "C.UTF-8")
    return ("numeric-locale", .ok v)
  | "plpgsql.extra_warnings" | "plpgsql.extra_errors" =>
    guard (word v && !["none","all","shadowed_variables","strict_multi_assignment","too_many_rows"].contains v.toLower)
    return ("unknown-plpgsql-check", invalid)
  | "restrict_nonsystem_relation_kind" =>
    guard (v.utf8ByteSize < 64 && v.toList.any (·.toNat ≥ 128) &&
      v.toList.all (fun c => c.toNat ≥ 128 || c.isAlpha))
    return ("unknown-relation-kind", invalid)
  | "default_text_search_config" =>
    guard (word v && !textSearch.contains v.toLower)
    return ("missing-text-configuration", invalid)
  | _ => none

/-- Resolve a single registered setting, using the bootstrap image for
existing entries and the stock reset values of the four additional USERSET
entries absent from that projection. -/
private def reset? (cmd : GucCommand) (key : String) : Option String := do
  if let some s := settings cmd then
    if let some e := s.entries.find? (fun e => e.name.toLower == key) then
      guard (e.context == "user" && e.current == e.reset && !e.reset.overridden)
      return e.reset.display
  guard (ParameterNames.registered? key == some true)
  match key with
  | "application_name" => return ""
  | "geqo_seed" | "idle_session_timeout" | "idle_in_transaction_session_timeout" => return "0"
  | _ => none

structure Outcome where
  key : String
  scope : GucScope
  rule : String
  reset : String
  result : Result

def derive? (cmd : GucCommand) : Option Outcome := do
  if let .special sc (.timeZone (.interval _ _ _ _)) := cmd then
    let code ← inputError? (← settings cmd) cmd
    return ⟨"timezone",sc,"interval-input",← reset? cmd "timezone",.error code⟩
  let a ← Stock.extract cmd
  let key := a.name.toLower
  let base ← reset? cmd key
  if key == "application_name" && a.input == .fromCurrent then
    return ⟨key,a.scope,"current-application",base,.ok base⟩
  let .values [v] := a.input | none
  let (rule,r) ← scalar key (SystemConfigContract.spelling v)
  return ⟨key,a.scope,rule,base,r⟩

structure Certificate (cmd : GucCommand) where
  outcome : Outcome
  derived : derive? cmd = some outcome

def check? (cmd : GucCommand) : Option (Certificate cmd) :=
  match h : derive? cmd with
  | some o => some ⟨o,h⟩
  | none => none

theorem unique (a b : Certificate cmd) : a.outcome = b.outcome :=
  Option.some.inj (a.derived.symm.trans b.derived)

def Outcome.after (o : Outcome) : SessionGucContract.Value :=
  match o.result with
  | .ok v => if o.scope != .localScope then ⟨v,true⟩ else ⟨o.reset,false⟩
  | .error _ => ⟨o.reset,false⟩

theorem unchanged_local (o : Outcome) (h : o.scope = .localScope) :
    o.after = ⟨o.reset,false⟩ := by
  unfold Outcome.after
  rw [h]
  cases o.result <;> rfl

theorem unchanged_error (o : Outcome) (h : o.result = .error code) :
    o.after = ⟨o.reset,false⟩ := by simp [Outcome.after,h]

def Certificate.conditions (c : Certificate cmd) := settingsConditions ++
  ["Stock bootstrap parameter values with no startup application name. Numeric input uses C locale, 64-bit long and binary64 round-to-nearest-even."] ++
  match c.outcome.key with
  | "lc_numeric" => ["The host accepts C.UTF-8 for LC_NUMERIC."]
  | "timezone" => [TimeZoneOffset.condition, "Stock timezone files and POSIX rules. Invalid/City and unknown_zone are absent."]
  | "default_text_search_config" => ["Only the stock pg_catalog text search configurations exist on the default search path."]
  | _ => []

def Certificate.issue (c : Certificate cmd) : Option SelectContract.Diagnostic :=
  match c.outcome.result with
  | .ok _ => none
  | .error code => some ⟨"postgresql." ++ code,"Invalid input for setting " ++ c.outcome.key⟩

def Certificate.fields (c : Certificate cmd) : List (String × Json) :=
  if c.outcome.result.isOk then
    let warnings := if c.outcome.scope == .localScope then ["SET LOCAL can only be used in transaction blocks"] else []
    [("commandTag",toJson "SET"),("resultRows",Json.arr #[]),("warnings",toJson warnings)]
  else []

def Certificate.report (c : Certificate cmd) : Json :=
  let o := c.outcome
  let scope := match o.scope with
    | .implicit => "implicit" | .session => "session" | .localScope => "local"
  let before : SessionGucContract.Value := ⟨o.reset,false⟩
  let code := match o.result with | .ok _ => "00000" | .error s => s
  Json.mkObj [("key",toJson o.key),("scope",toJson scope),("rule",toJson o.rule),
    ("sqlstate",toJson code),("display",toJson o.result.toOption),
    ("before",toJson before),("reset",toJson before),("current",toJson o.after),
    ("onCommit",toJson o.after),("onRollback",toJson o.after)]

end SQLean.InitialCatalog.ControlSettings
