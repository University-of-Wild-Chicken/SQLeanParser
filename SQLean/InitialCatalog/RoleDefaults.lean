import SQLean.InitialCatalog.Roles
import SQLean.SessionGucContract.Checker
import SQLean.PostgresEncoding
import SQLean.TableNamespace

/-! Initial role defaults, distinct from assigning a session GUC.
ALTER ROLE and ALTER USER persist the flattened input in pg_db_role_setting.
They do not switch the connected user's identity or import a snapshot.
Starting from an empty table also matters for DEFAULT and RESET. -/
namespace SQLean.InitialCatalog.RoleDefaults
open Advanced RoleContract

def profileName := "sqlean-pg16-initial-role-defaults-v0.1"
def conditions := roleConditions ++
  ["PostgreSQL 16.15 UTF8, C locale, no pg_db_role_setting rows, stock parameter names and check hooks, quote_all_identifiers off.",
   "Persistent settings use PGC_S_TEST. The output describes storage, not login-time application, session identity or subsequent commands."]

/-- The current and session users coincide in this database. Scope ALL
requires a superuser. Individually named targets are restricted to self. -/
private def authority (actor : Entry) (db : Option Name) : (target : Option SchemaRole) →
    Option {name : Option Name // SettingScope roleState actor db target name}
  | none => do
    if h : actor.flags.contains .superuser = true then return ⟨none,.all h⟩
    none
  | some ref => do
    match h : targetName roleState ref with
    | none => none
    | some n =>
      match hit : roleState.lookup n with
      | none => none
      | some _ =>
        if normal : ordinary n = true then
          if self : n = roleState.schema.currentUser then
            return ⟨some n,.named h hit normal (.inl self)⟩
        none

private def plain (s : String) : Bool :=
  TableNamespace.idOK s && s.toList.all fun c => c.toNat < 128 && (c.isAlphanum || c == '_')

/-- Use session validation only on settings whose hooks also accept the
same value in test mode. For search_path, list quoting is part of the
stored string. For TimeZone we store the raw input, not its display name. -/
private def validated (cmd : GucCommand) (name : String) : Option String := do
  let before ← settings cmd
  let cert ← (SessionGucContract.check before cmd 1024 .bootstrap).toOption
  let entry ← cert.output.state.entries.find? (·.name == name)
  return entry.current.display

private abbrev Edit := Option (Except String (Option (Name × String)))

private def store (name value : String) : Edit := some (.ok (some (name,value)))
private def unchanged : Edit := some (.ok none)

private def special (form : GucSpecial) : Edit := do
  match form with
  | .schema name =>
    guard (plain name)
    store "search_path" (← validated (.special .implicit form) "search_path")
  | .timeZone (.value (.text raw)) =>
    guard (TableNamespace.idOK raw)
    let _ ← validated (.special .implicit form) "TimeZone"
    store "TimeZone" raw
  | .timeZone .defaultZone | .timeZone .localZone | .authorization none | .names none => unchanged
  | .role name | .authorization (some name) =>
    -- Both role hooks accept an absent role in PGC_S_TEST, with a
    -- notice. There is no lookup of the target as an active session user.
    guard (plain name)
    store (if form matches .role _ then "role" else "session_authorization") name
  | .xmlOption document => store "xmloption" (if document then "DOCUMENT" else "CONTENT")
  | .names (some raw) =>
    guard (TableNamespace.idOK raw && raw.toList.all (·.toNat < 128))
    match PostgresEncoding.resolve raw with
    | none => return .error "22023"
    | some (_,"UTF8") => store "client_encoding" raw
    | _ => none
  | .snapshot _ =>
    -- This is VAR_SET_MULTI. ExtractSetVariableArgs yields no scalar
    -- value, so no row is inserted on an empty target.
    unchanged
  | _ => none

private def extract : PersistentEdit → Edit
  | .configuration (.special .implicit form) => special form
  | .set n none | .reset n => do
    -- AlterSetting does not invoke GUCArrayDelete on a missing row.
    guard (plain n && ParameterNames.registered? n == some false)
    unchanged
  | .fromCurrent n | .set n (some _) => do
    guard (plain n && ParameterNames.registered? n == some false)
    return .error "42704"
  | _ => none

private def applyEdit (before : Settings) (scope db : Option Name) :
    Option (Name × String) → Settings
  | none => before
  | some (n,v) => before.writeName scope db n (some v)

theorem sessionPreserved (s : Settings) (scope db : Option Name) (edit : Option (Name × String)) :
    (applyEdit s scope db edit).current = s.current := by
  cases edit with
  | none => rfl
  | some item =>
    unfold applyEdit Settings.writeName Settings.put
    split <;> simp

def evaluate (cmd : RoleDDL) : Option (Except String State) := do
  let .settings req := cmd.edit | none
  guard (cmd.alias != .group && (cmd.alias == .role || req.target.isSome) &&
    (roleAction cmd).isNone && roleState.wellFormed)
  let actor ← roleState.lookup roleState.schema.currentUser
  let cfg ← roleState.roles.settings
  guard (cfg.rows.isEmpty && req.database.all cfg.databases.contains)
  let scope ← authority actor req.database req.target
  match ← extract req.edit with
  | .error code => return .error code
  | .ok edit =>
    let cfg' := applyEdit cfg scope.val req.database edit
    let after : State := {roleState with roles := {roleState.roles with settings := some cfg'}}
    guard after.wellFormed
    return .ok after

def report (s : State) : Lean.Json :=
  Lean.Json.mkObj [("tables",.arr #[]),("schemaState",schemaJson s.schema),
    ("roleCatalog",catalogJson s.roles)]

end SQLean.InitialCatalog.RoleDefaults
