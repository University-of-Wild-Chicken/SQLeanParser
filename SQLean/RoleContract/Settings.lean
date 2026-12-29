import SQLean.TimeZoneOffset
import SQLean.DatabaseState
import SQLean.ClientEncoding
import SQLean.RoleContract.Numbers
import SQLean.RoleSettingSyntax
import SQLean.GucContract.Spec
import SQLean.SchemaContract.Spec

namespace SQLean.RoleContract
open Advanced GucContract

structure ConfigRow where
  role : Option Name
  database : Option Name
  values : List (Name × String)
  deriving Repr, BEq, DecidableEq

/-- Per-name evidence that this dotted GUC is unregistered or a placeholder.
Installed extension parameters require their own value/check-hook contract. -/
structure CustomParameter where
  name : String
  reservedPrefix : Bool
  setGranted : Bool
  current : Option String
  deriving Repr, BEq, DecidableEq

structure Settings where
  databases : List Name
  rows : List ConfigRow
  current : Option Values := none
  databaseInfo : Option DatabaseInventory := none
  customParameters : Option (List CustomParameter) := none
  deriving Repr, BEq, DecidableEq

/-- Stock 16.15 planner flags accept Boolean input in test mode. -/
def plannerName (n : Name) : Bool :=
  n.toList.all (fun c => c.toNat < 128) && n.toLower.startsWith "enable_" &&
    GucContract.plannerSwitches.contains n.toLower

theorem planner_of_key (key : Names n k) : plannerName n = true ∧ n.toLower = k.name := by
  refine ⟨?_,key.2⟩
  unfold plannerName
  rw [key.1,key.2]
  cases k <;> decide +kernel

/-- Further visible, stock 16.15 USERSET Boolean parameters with no
transaction-dependent check hook. Persistent writes run in test mode.
The two transaction_* settings themselves have separate preconditions. -/
def additionalSwitches := [
  "array_nulls", "check_function_bodies", "debug_pretty_print", "debug_print_parse",
  "debug_print_plan", "debug_print_rewritten", "default_transaction_deferrable",
  "default_transaction_read_only", "escape_string_warning", "exit_on_error", "geqo",
  "jit", "jit_expressions", "jit_tuple_deforming", "parallel_leader_participation",
  "quote_all_identifiers", "row_security", "standard_conforming_strings",
  "synchronize_seqscans", "trace_notify", "trace_sort", "transform_null_equals"]

def booleanName (n : Name) : Bool :=
  plannerName n || (n.toList.all (fun c => c.toNat < 128) && additionalSwitches.contains n.toLower)

theorem boolean_of_planner (h : plannerName n = true) : booleanName n = true := by
  simp [booleanName,h]

/-- USERSET enum settings with no transaction-specific check. -/
def roleEnums := stockEnums ++ [
  ("default_transaction_isolation", isolationModes)]

/-- The spelling used as a pg_db_role_setting key is the registered name. -/
def storedName (n : Name) : Name := match n.toLower with
  | "intervalstyle" => "IntervalStyle"
  | "timezone" => "TimeZone"
  | "datestyle" => "DateStyle"
  | k => Numbers.canonical k

/-- Non-Boolean, non-enum USERSET keys other than application_name. RESET
needs no value parser or check-hook input. Transaction-specific settings
are deliberately absent from all three lists. -/
private def resetKeys : List String :=
  ["datestyle", "timezone", "backend_flush_after", "client_connection_check_interval",
   "client_encoding", "commit_siblings", "cpu_index_tuple_cost", "cpu_operator_cost",
   "cpu_tuple_cost", "createrole_self_grant", "cursor_tuple_fraction", "default_statistics_target",
   "default_table_access_method", "default_tablespace", "default_text_search_config",
   "effective_cache_size", "effective_io_concurrency", "extra_float_digits", "from_collapse_limit",
   "geqo_effort", "geqo_generations", "geqo_pool_size", "geqo_seed", "geqo_selection_bias",
   "geqo_threshold", "gin_fuzzy_search_limit", "gin_pending_list_limit", "hash_mem_multiplier",
   "idle_in_transaction_session_timeout", "idle_session_timeout", "jit_above_cost",
   "jit_inline_above_cost", "jit_optimize_above_cost", "join_collapse_limit", "lc_monetary",
   "lc_numeric", "lc_time", "local_preload_libraries", "lock_timeout",
   "log_parameter_max_length_on_error", "logical_decoding_work_mem", "maintenance_io_concurrency",
   "maintenance_work_mem", "max_parallel_maintenance_workers", "max_parallel_workers",
   "max_parallel_workers_per_gather", "min_parallel_index_scan_size",
   "min_parallel_table_scan_size", "parallel_setup_cost", "parallel_tuple_cost",
   "random_page_cost", "recursive_worktable_factor", "restrict_nonsystem_relation_kind",
   "scram_iterations", "search_path", "seq_page_cost", "statement_timeout", "tcp_keepalives_count",
   "tcp_keepalives_idle", "tcp_keepalives_interval", "tcp_user_timeout", "temp_buffers",
   "temp_tablespaces", "timezone_abbreviations", "vacuum_buffer_usage_limit", "vacuum_cost_delay",
   "vacuum_cost_limit", "vacuum_cost_page_dirty", "vacuum_cost_page_hit", "vacuum_cost_page_miss",
   "vacuum_failsafe_age", "vacuum_freeze_min_age", "vacuum_freeze_table_age",
   "vacuum_multixact_failsafe_age", "vacuum_multixact_freeze_min_age",
   "vacuum_multixact_freeze_table_age", "wal_sender_timeout", "wal_skip_threshold", "work_mem"]

def appName (name : String) := name.toList.all (fun c => c.toNat < 128) && name.toLower == "application_name"

def resettable (n : Name) : Bool :=
  n.toList.all (fun c => c.toNat < 128) &&
    (booleanName n || appName n || (roleEnums.lookup n.toLower).isSome || resetKeys.contains (Numbers.canonical n.toLower))

def enumLiteral (n v : String) : Option Bool := do
  if booleanName n || appName n then none
  guard (n.toList.all (fun c => c.toNat < 128))
  let labels ← roleEnums.lookup n.toLower
  return (enumDisplay? n.toLower labels v).isSome

def encodingKey (n : Name) : Bool :=
  n.toLower == "client_encoding" && n.toList.all (fun c => c.toNat < 128)

theorem encodingKey.name (h : encodingKey n = true) : n.toLower = "client_encoding" :=
  eq_of_beq ((Bool.and_eq_true _ _).mp h).1

private theorem notBoolean (h : encodingKey n = true) : booleanName n = false := by
  simp only [booleanName,plannerName,encodingKey.name h]
  simp [additionalSwitches]

private theorem notApplication (h : encodingKey n = true) : appName n = false := by
  simp [appName,encodingKey.name h]

private theorem notEnum (h : encodingKey n = true) : enumLiteral n v = none := by
  simp only [enumLiteral,notBoolean h,notApplication h,encodingKey.name h]
  have miss : roleEnums.lookup "client_encoding" = none := by decide +kernel
  simp [miss]

/-- Only numeric USERSET parameters with explicit values. Unmodeled
input does not establish a refusal. -/
def numericLiteral (n v : String) : Option Bool := do
  if booleanName n || appName n || encodingKey n || (enumLiteral n v).isSome then none
  guard (n.toList.all (fun c => c.toNat < 128))
  if storedName n == "TimeZone" then
    return (← TimeZoneOffset.read? v).isOk
  Numbers.check (storedName n) v

/-- Catalog entries use the registered key even when SET was quoted in
different case. A stored enum must carry a valid literal spelling. -/
def storedSetting (n v : String) : Bool :=
  (!resettable n || n == storedName n) &&
  (!booleanName n || (accepts v true || accepts v false)) && enumLiteral n v != some false &&
  numericLiteral n v != some false

def Settings.wellFormed (s : Settings) (roles : List Name) :=
  s.customParameters.all (fun ps => (ps.map (·.name)).Nodup && ps.all (fun p => GucContract.customName p.name &&
    p.name == p.name.toLower && p.name.toList.all (fun c => c.toNat < 128) &&
    (!p.reservedPrefix || p.current.isNone) && p.current.all (fun v => !v.contains (Char.ofNat 0)))) &&
  s.databaseInfo.all (·.wellFormed s.databases roles) && s.databases.all SchemaContract.catalogName && s.databases.Nodup &&
    (s.rows.map (fun r => (r.role,r.database))).Nodup &&
    s.rows.all fun r => r.role.all roles.contains && r.database.all s.databases.contains &&
      !r.values.isEmpty && decide (r.values.map Prod.fst).Nodup &&
      r.values.all (fun (n,v) => !n.isEmpty && !n.contains '=' && !n.contains (Char.ofNat 0) && !v.contains (Char.ofNat 0) &&
        storedSetting n v)

def Settings.renamed (s : Settings) (change : Name → Name) : Settings :=
  {s with rows := s.rows.map (fun r => {r with role := r.role.map change}), databaseInfo := s.databaseInfo.map (·.renameRole change)}

def Settings.dropRole (s : Settings) (name : Name) : Settings := {s with rows := s.rows.filter (·.role != some name)}

def Settings.config (s : Settings) (role db : Option Name) : List (Name × String) :=
  ((s.rows.find? (fun r => r.role == role && r.database == db)).map (·.values)).getD []

def Settings.put (s : Settings) (role db : Option Name) (values : List (Name × String)) : Settings :=
  let hit := fun r : ConfigRow => r.role == role && r.database == db
  let row : ConfigRow := ⟨role,db,values⟩
  let rows := if values.isEmpty then s.rows.filter (!hit ·) else
    if s.rows.any hit then s.rows.map (fun r => if hit r then row else r) else s.rows ++ [row]
  {s with rows}

def Settings.writeName (s : Settings) (role db : Option Name) (key : Name) (value : Option String) : Settings :=
  let old := s.config role db
  let new := match value with
    | none => old.filter (·.1 != key)
    | some txt => if old.any (·.1 == key) then old.map (fun p => if p.1 == key then (key,txt) else p)
                  else old ++ [(key,txt)]
  s.put role db new

def Settings.write (s : Settings) (role db : Option Name) (key : Key) (value : Option String) : Settings :=
  s.writeName role db key.name value

inductive ConfigIssue where | sql (code : String) | outside deriving Repr, BEq

/-- Return the key and unmodified value to store. A NONE value deletes it.
AlterSetting bypasses GUCArrayDelete entirely when the selected row is absent. -/
def persistentValue (s : Settings) (role db : Option Name) (super : Bool)
    (cmd : GucCommand) : Except ConfigIssue (Name × Option String) := do
  if let some code := GucContract.actionError cmd then throw (.sql code)
  if let .special .implicit (.names none) := cmd then return ("client_encoding",none)
  if let .special .implicit (.transaction defaults _) := cmd then
    unless (s.config role db).isEmpty do throw (.sql "42704")
    return ((if defaults then "SESSION CHARACTERISTICS" else "TRANSACTION"),none)
  let (path,input) ← match cmd with
    | .assign .implicit p v => pure (p,v)
    | .readPath false p => pure (p,.defaultValue)
    | _ => throw .outside
  let n := String.intercalate "." path
  unless GucContract.customName n && n == n.toLower do throw .outside
  if input == .defaultValue && (s.config role db).isEmpty then return (n,none)
  let some e := (s.customParameters.getD []).find? (·.name == n) | throw .outside
  let value ← match input with
    | .defaultValue => pure none
    | .fromCurrent => match e.current with
      | none => throw (.sql "42704") | some v => pure (some v)
    | .values vs => do
      let [v] := vs | throw (.sql "22023")
      if e.reservedPrefix then throw (.sql "42602")
      pure (some (match v with | .integer i => toString i | .numeric t | .text t => t))
  unless super || e.setGranted do throw (.sql "42501")
  return (n,value)

/-- Validation can install a previously absent custom placeholder in this backend.
Its effective display value becomes the empty string until a session SET overrides it. -/
def afterConfig (s : Settings) (role db : Option Name) (name : Name) (value : Option String) : Settings :=
  let updated := s.writeName role db name value
  if value.isNone && (s.config role db).isEmpty then updated else
    {updated with customParameters := s.customParameters.map (·.map (fun p =>
      if p.name == name && !p.reservedPrefix && p.current.isNone then {p with current := some ""} else p))}

def settingAction : PersistentEdit → Option String
  | .configuration cmd => GucContract.actionError cmd
  | _ => none

def allUserSet (s : Settings) (role db : Option Name) :=
  (s.config role db).all fun p => resettable p.1

def zoneText : ConfigValue → String
  | .text t | .numeric t => t
  | .integer i => toString i

/-- PostgreSQL stores the input spelling of a literal, while FROM CURRENT uses
the server's current canonical on/off spelling. DEFAULT removes the entry. -/
inductive SettingsUpdate (s : Settings) (role db : Option Name) (super : Bool) : PersistentEdit → Settings → Prop where
  | literal (key : booleanName n = true) (ok : accepts v b = true) :
      SettingsUpdate s role db super (.set n (some v)) (s.writeName role db n.toLower (some v))
  | encoding (key : encodingKey n = true) (ok : ClientEncoding.check v = .ok display) :
      SettingsUpdate s role db super (.set n (some v)) (s.writeName role db "client_encoding" (some v))
  | names (ok : ClientEncoding.check v = .ok display) :
      SettingsUpdate s role db super (.configuration (.special .implicit (.names (some v))))
        (s.writeName role db "client_encoding" (some v))
  | zone (ok : numericLiteral "timezone" (zoneText v) = some true) :
      SettingsUpdate s role db super (.configuration (.special .implicit (.timeZone (.value v))))
        (s.writeName role db "TimeZone" (some (zoneText v)))
  | zoneDefault :
      SettingsUpdate s role db super (.configuration (.special .implicit (.timeZone .defaultZone)))
        (s.writeName role db "TimeZone" none)
  | zoneLocal :
      SettingsUpdate s role db super (.configuration (.special .implicit (.timeZone .localZone)))
        (s.writeName role db "TimeZone" none)
  | numeric (ok : numericLiteral n v = some true) :
      SettingsUpdate s role db super (.set n (some v)) (s.writeName role db (storedName n) (some v))
  | enumeration (ok : enumLiteral n v = some true) :
      SettingsUpdate s role db super (.set n (some v)) (s.writeName role db (storedName n) (some v))
  | defaultValue (key : resettable n = true) :
      SettingsUpdate s role db super (.set n none) (s.writeName role db (storedName n) none)
  | reset (key : resettable n = true) :
      SettingsUpdate s role db super (.reset n) (s.writeName role db (storedName n) none)
  | fromCurrent (key : Names n k) (supplied : s.current = some cur) :
      SettingsUpdate s role db super (.fromCurrent n) (s.write role db k (some (if cur.get k then "on" else "off")))
  | application (key : appName n = true) :
      SettingsUpdate s role db super (.set n v) (s.writeName role db "application_name" v)
  | configuration (extracted : persistentValue s role db super cmd = .ok (name,value)) :
      SettingsUpdate s role db super (.configuration cmd) (afterConfig s role db name value)
  | resetAll (permitted : super = true ∨ allUserSet s role db = true) :
      SettingsUpdate s role db super .resetAll (s.put role db [])

/-- Successful validation characterizes the exact successor, including
the original spelling and any unrelated rows. -/
theorem SettingsUpdate.numeric_iff (known : numericLiteral n v = some accepted) :
    SettingsUpdate cfg role db super (.set n (some v)) out ↔
    accepted = true ∧ out = cfg.writeName role db (storedName n) (some v) := by
  constructor
  · intro step
    cases step with
    | literal key _ => simp [numericLiteral,key] at known
    | application key => simp [numericLiteral,key] at known
    | encoding key _ => simp [numericLiteral,key] at known
    | enumeration ok => simp [numericLiteral,ok] at known
    | numeric ok => exact ⟨Option.some.inj (known.symm.trans ok),rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .numeric known

/-- Both TIME ZONE syntaxes write the same exact spelling under the
registered key. Neither stores the display produced by the session hook. -/
theorem SettingsUpdate.zone_iff (known : numericLiteral "timezone" (zoneText v) = some accepted) :
    SettingsUpdate cfg role db super (.configuration (.special .implicit (.timeZone (.value v)))) out ↔
    SettingsUpdate cfg role db super (.set "timezone" (some (zoneText v))) out := by
  rw [SettingsUpdate.numeric_iff known,show storedName "timezone" = "TimeZone" by decide +kernel]
  constructor
  · intro step
    cases step with
    | zone ok => exact ⟨Option.some.inj (known.symm.trans ok),rfl⟩
    | configuration extracted => contradiction
  · rintro ⟨rfl,rfl⟩
    exact .zone known

/-- For a classified enum, acceptance and the complete resulting image
are determined by the spelling. No current setting is consulted. -/
theorem SettingsUpdate.enum_iff (known : enumLiteral n v = some accepted) :
    SettingsUpdate cfg role db super (.set n (some v)) out ↔
    accepted = true ∧ out = cfg.writeName role db (storedName n) (some v) := by
  constructor
  · intro step
    cases step with
    | literal key _ => simp [enumLiteral,key] at known
    | application key => simp [enumLiteral,key] at known
    | encoding key _ => simp [notEnum key] at known
    | numeric ok => simp [numericLiteral,known] at ok
    | enumeration ok => exact ⟨Option.some.inj (known.symm.trans ok),rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .enumeration known

/-- Both spellings validate against the same negotiated encoding and
write the original value. Neither spelling changes the live session. -/
theorem SettingsUpdate.encoding_iff (key : encodingKey n = true) :
    SettingsUpdate cfg role db super (.set n (some v)) out ↔
    (∃ display, ClientEncoding.check v = .ok display) ∧
    out = cfg.writeName role db "client_encoding" (some v) := by
  constructor
  · intro step
    cases step with
    | literal h _ => simp [notBoolean key] at h
    | application h => simp [notApplication key] at h
    | enumeration h => simp [notEnum key] at h
    | numeric ok => simp [numericLiteral,key] at ok
    | encoding _ ok => exact ⟨⟨_,ok⟩,rfl⟩
  · rintro ⟨⟨_,ok⟩,rfl⟩
    exact .encoding key ok

theorem SettingsUpdate.names_iff :
    SettingsUpdate cfg role db super (.configuration (.special .implicit (.names (some v)))) out ↔
    SettingsUpdate cfg role db super (.set "client_encoding" (some v)) out := by
  rw [SettingsUpdate.encoding_iff (by decide +kernel)]
  constructor
  · intro step
    cases step with
    | names ok => exact ⟨⟨_,ok⟩,rfl⟩
    | configuration extracted => contradiction
  · rintro ⟨⟨_,ok⟩,rfl⟩
    exact .names ok

def invalidBoolean : PersistentEdit → Bool
  | .set n (some v) => booleanName n && !appName n && !accepts v true && !accepts v false
  | _ => false

theorem invalidBoolean.excludes (bad : invalidBoolean edit = true) :
    ¬ SettingsUpdate cfg role db super edit out := by
  intro step
  cases step with
  | @literal _ _ b _ ok =>
    cases b <;> simp [invalidBoolean,ok] at bad
  | @application _ v key => cases v <;> simp [invalidBoolean,key] at bad
  | encoding key _ => simp [invalidBoolean,notBoolean key] at bad
  | numeric ok =>
    simp only [invalidBoolean,Bool.and_eq_true] at bad
    simp [numericLiteral,bad.1.1.1] at ok
  | enumeration ok =>
    simp only [invalidBoolean,Bool.and_eq_true] at bad
    simp [enumLiteral,bad.1.1.1] at ok
  | _ => simp [invalidBoolean] at bad

/-- Check malformed literals only after resolving privileges. -/
def invalidLiteral (edit : PersistentEdit) : Bool :=
  invalidBoolean edit || match edit with
    | .configuration (.special .implicit (.timeZone (.value v))) =>
      numericLiteral "timezone" (zoneText v) == some false
    | .set n (some v) => enumLiteral n v == some false || numericLiteral n v == some false
    | _ => false

theorem invalidLiteral.excludes (bad : invalidLiteral edit = true) :
    ¬ SettingsUpdate cfg role db super edit out := by
  rcases Bool.or_eq_true_iff.mp bad with h | h
  · exact invalidBoolean.excludes h
  intro step
  apply Bool.false_ne_true
  split at h
  · have known := beq_iff_eq.mp h
    exact ((SettingsUpdate.numeric_iff known).mp ((SettingsUpdate.zone_iff known).mp step)).1
  · rcases Bool.or_eq_true_iff.mp h with he | hn
    · exact ((SettingsUpdate.enum_iff (beq_iff_eq.mp he)).mp step).1
    · exact ((SettingsUpdate.numeric_iff (beq_iff_eq.mp hn)).mp step).1
  · contradiction

def encodingInput : PersistentEdit → Option String
  | .set n (some v) => if encodingKey n then some v else none
  | .configuration (.special .implicit (.names (some v))) => some v
  | _ => none

def literalError? (edit : PersistentEdit) : Option String :=
  if invalidLiteral edit then some "22023" else do
    let raw ← encodingInput edit
    match ClientEncoding.check raw with
    | .ok _ => none
    | .error code => some code

theorem literalError?.excludes (bad : literalError? edit = some code) :
    ¬ SettingsUpdate cfg role db super edit out := by
  intro step
  unfold literalError? at bad
  split at bad
  · exact invalidLiteral.excludes (by assumption) step
  cases h : encodingInput edit with
  | none => simp [h] at bad
  | some raw =>
    have checked : ∃ display, ClientEncoding.check raw = .ok display := by
      unfold encodingInput at h
      split at h
      · split at h
        · cases h
          exact ((SettingsUpdate.encoding_iff (by assumption)).mp step).1
        · contradiction
      · cases h
        exact ((SettingsUpdate.encoding_iff (by decide +kernel)).mp (SettingsUpdate.names_iff.mp step)).1
      · contradiction
    obtain ⟨display,ok⟩ := checked
    simp [h,ok] at bad

theorem SettingsUpdate.sessionPreserved (step : SettingsUpdate before role db super edit after) :
    after.current = before.current ∧ after.databases = before.databases := by
  cases step <;> first | exact ⟨rfl,rfl⟩ | (unfold afterConfig; split <;> exact ⟨rfl,rfl⟩)

end SQLean.RoleContract
