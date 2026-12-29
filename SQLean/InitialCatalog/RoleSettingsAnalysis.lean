import SQLean.InitialCatalog.RoleDefaults
import SQLean.InitialCatalog.StandaloneUtility

/-! ALTER ROLE and ALTER USER on the bootstrap role graph. A persisted
setting records the flattened input spelling. FROM CURRENT instead records
the display value observed by the connected backend. Neither edit installs
that value in the current session. -/
namespace SQLean.InitialCatalog.RoleSettingsAnalysis
open Advanced RoleContract
open Lean (Json toJson)

def profileName := "sqlean-pg16-initial-role-settings-v0.1"

def conditions := RoleDefaults.conditions ++ [
  "The current settings have their stock displays, including empty application_name, UTF8 client_encoding, 4MB work_mem, xmloption content and enabled sequential scans.",
  Numbers.condition, ClientEncoding.condition,
  "Credential edits require stock password handling. Only acceptance of the edit is asserted. No credential contents, password presence or authentication result is inferred."]

structure Setting where
  role : Option Name
  database : Option Name
  name : Name
  value : String
  deriving Repr, BEq, DecidableEq

def Setting.apply (row : Setting) (cfg : Settings) :=
  cfg.writeName row.role row.database row.name (some row.value)

theorem Setting.sessionPreserved (row : Setting) (cfg : Settings) :
    (row.apply cfg).current = cfg.current := by
  unfold Setting.apply Settings.writeName Settings.put
  split <;> simp

inductive Outcome where
  | store (row : Setting)
  | reset
  | credential
  | error (state : String)
  deriving Repr, BEq, DecidableEq

def Outcome.rule : Outcome → String
  | .store _ => "store"
  | .reset => "reset"
  | .credential => "credential"
  | .error _ => "error"

def Outcome.sqlstate : Outcome → String
  | .error s => s
  | _ => "00000"

/-- Restrict role defaults to self or ALL. Resolve the database against
the same catalog before accepting even a RESET on an empty settings row. -/
private def scope (actor : Entry) (active : roleState.lookup roleState.schema.currentUser = some actor)
    (req : RoleSetting) :
    Option {who : Option Name // SettingScope roleState actor req.database req.target who} := do
  match h : req.target with
  | none =>
    if admin : actor.flags.contains .superuser = true then
      return ⟨none,by rw [h]; exact .all admin⟩
    none
  | some ref =>
    if plain : writtenReserved ref = false then
      if self : targetName roleState ref = some roleState.schema.currentUser then
        return ⟨some roleState.schema.currentUser,by rw [h]; exact .current plain self active⟩
    none

/-- For these integer GUCs an unsuffixed literal counts catalog units.
Base-zero integers have a separate hexadecimal path. Exclude ambiguous
octal spellings and point-free hexadecimal exponents from that path.
Decimal fractions pass through binary64 before rounding to nearest-even. -/
private def integerToken (s : String) : Bool := Id.run do
  if s.toLower.startsWith "0x" then
    let ds := (s.drop 2).toString.toLower.toList
    return !ds.isEmpty && ds.length ≤ 8 && ds.all (fun c => c.isDigit || 'a' ≤ c && c ≤ 'f')
  let ds := s.toList.takeWhile Char.isDigit
  return !ds.isEmpty && ds.length ≤ 9 && (ds.length == 1 || ds.head? != some '0')

def numeric? (key raw : String) : Option Bool := do
  let domain ← Numbers.domain? key
  guard (raw.utf8ByteSize ≤ 128 && raw.toList.all (fun c => c.toNat < 128))
  let v := raw.trimAscii.toString
  let neg := v.startsWith "-"
  let token := if neg || v.startsWith "+" then (v.drop 1).toString else v
  let (n,d) ← SessionGucContract.realRatio token
  -- Stay strictly inside the normal finite range even at both ends.
  guard (n == 0 || (n * 2^1022 ≥ d && n ≤ d * (2^53-1) * 2^971))
  match domain with
  | .integer lo hi _ ring =>
    guard (integerToken token)
    let (a,b) := RoutinePropertyContract.Estimate.binary64 n d
    let value := Int.ofNat (RoutinePropertyContract.Estimate.nearest a b)
    return Numbers.allowed lo hi ring (if neg then -value else value)
  | .real 0 none => return !neg || n == 0
  | _ => none

private def current? (key : String) : Option String := do
  if key == "application_name" then return ""
  guard (plannerName key || ["client_encoding","xmloption","extra_float_digits",
    "work_mem","maintenance_work_mem","random_page_cost","seq_page_cost"].contains key)
  let before ← settings (.show key)
  let entry ← before.entries.find? (·.name == key)
  return entry.current.display

private def setting (actor : Entry) (active : roleState.lookup roleState.schema.currentUser = some actor)
    (req : RoleSetting) : Option Outcome := do
  let cfg ← roleState.roles.settings
  guard (cfg.rows.isEmpty && req.database.all cfg.databases.contains)
  let bound ← scope actor active req
  let store := fun k v => Outcome.store ⟨bound.val,req.database,k,v⟩
  match req.edit with
  | .reset name | .set name none =>
    -- No call to GUCArrayDelete when there is no row at this scope.
    let _ ← ParameterNames.registered? name
    return .reset
  | .fromCurrent name =>
    guard (← ParameterNames.registered? name)
    let key := ParameterNames.canonical name
    return store key (← current? key)
  | .set name (some value) =>
    unless ← ParameterNames.registered? name do return .error "42704"
    let key := ParameterNames.canonical name
    if encodingKey key then
      match ClientEncoding.check value with
      | .ok _ => return store key value
      | .error code => return .error code
    -- PGC_S_TEST permits a role that will be installed later.
    if key == "role" || key == "session_authorization" then
      guard (TableNamespace.idOK value && value.toList.all (fun c => c.isAlphanum || c == '_'))
      return store key value
    if ← numeric? key value then return store key value
    return .error "22023"
  | _ => none

/-- The attribute checker retains error precedence, in particular a
duplicate PASSWORD fails before any credential is considered. The stock
password hook accepts both plaintext and already formatted inputs. This
judgment never attempts to derive the stored password from either one. -/
private def attributes (actor : Entry) (alias : RoleAlias) (ref : SchemaRole)
    (opts : List RoleAttribute) : Option Outcome := do
  match opts with
  | [.validUntil _] | [.password .., .password ..] =>
    let .error (.sql code) := declarationStep roleState actor alias false ref opts | none
    return .error code
  | [.password _ (some value)] =>
    guard (!writtenReserved ref && targetName roleState ref == some roleState.schema.currentUser &&
      actor.flags.contains .superuser && !value.isEmpty && value.utf8ByteSize ≤ 256 &&
      value.toList.all (fun c => ' ' ≤ c && c ≤ '~'))
    let .ok _ := declarationStep roleState actor alias false ref [.password .plain none] | none
    return .credential
  | _ => none

def evaluate (cmd : RoleDDL) : Option Outcome := do
  guard (cmd.alias != .group && roleState.wellFormed && (roleAction cmd).isNone)
  match h : roleState.lookup roleState.schema.currentUser with
  | none => none
  | some actor =>
    match cmd.edit with
    | .settings req => setting actor h req
    | .declaration false ref opts => attributes actor cmd.alias ref opts
    | _ => none

structure Certificate (schema reason : String) (cmd : RoleDDL) where
  compact : StandaloneUtility.accepts schema = true
  pending : reason = "role.catalog"
  outcome : Outcome
  derived : evaluate cmd = some outcome

def check? (schema reason : String) (cmd : RoleDDL) :
    Option (Certificate schema reason cmd) := do
  if pending : reason = "role.catalog" then
    if compact : StandaloneUtility.accepts schema then
      match h : evaluate cmd with
      | some out => return ⟨compact,pending,out,h⟩
      | none => none
  none

theorem unique (a b : Certificate schema reason cmd) : a.outcome = b.outcome :=
  Option.some.inj (a.derived.symm.trans b.derived)

theorem excludesError (a b : Certificate schema reason cmd) (h : a.outcome = .store row) :
    b.outcome ≠ .error code := by
  rw [← unique a b,h]
  nofun

def Certificate.unchanged (c : Certificate schema reason cmd) : Bool :=
  c.outcome == .reset

def Certificate.issue (c : Certificate schema reason cmd) : Option SelectContract.Diagnostic :=
  match c.outcome with
  | .error code => some ⟨"postgresql." ++ code,"PostgreSQL rejects the role attribute or persistent setting"⟩
  | _ => none

def Certificate.json (c : Certificate schema reason cmd) : Json :=
  let row := match c.outcome with
    | .store s => Json.mkObj [("role",toJson s.role),("database",toJson s.database),
        ("name",toJson s.name),("value",toJson s.value)]
    | _ => Json.null
  Json.mkObj [("rule",toJson c.outcome.rule),("sqlstate",toJson c.outcome.sqlstate),("setting",row)]

end SQLean.InitialCatalog.RoleSettingsAnalysis
