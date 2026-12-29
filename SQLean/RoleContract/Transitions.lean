import SQLean.InitialCatalog.Administration
import SQLean.RoleContract.Checker
import SQLean.IndexContract.Lookup

/-! Conditional role catalog changes for a caller with only a table inventory.
Each statement lists its additional ordinary roles. No later statement sees a
password-bearing result as a complete role catalog. -/
namespace SQLean.RoleContract.Transitions
open Advanced InitialCatalog
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 on the stock UTF8 C-locale cluster, connected to postgres as the bootstrap superuser sqlean_test. The role catalog has its initdb contents plus just the listed additional roles.",
  "Each additional role was created with default attributes, NOLOGIN, no password, memberships, dependencies or settings. No other sessions, DDL, hooks or password policies interfere.",
  "Only registration and persistent defaults are checked. Credential storage, login, session overrides, assigning a stored default at startup and object OID allocation are outside this projection.",
  "The server has an 8 MiB soft stack limit and stock parameter hooks. No auto_explain module is loaded. No role or database has stored defaults before the command."]

private def named : SchemaRole → Option Name
  | .named n => some n
  | _ => none

/-- A declaration supplies its referenced principals, never the new target.
Standalone GRANT uses the stock inventory and the written grantor. -/
def additional (cmd : RoleDDL) : List Name :=
  let refs := match cmd.edit with
    | .declaration true target attrs =>
      (attrs.flatMap fun
        | RoleAttribute.members _ rs => rs
        | _ => []).filter (· != target)
    | .declaration false r _ | .alter r _ => [r]
    | .dropList rs _ => rs
    | .rename n _ => [.named n]
    | .settings req => req.target.toList
    | _ => []
  ((refs.filterMap named).filter (fun n => ordinary n && !roleNames.contains n)).eraseDups

private def install (s : State) (name : Name) :=
  created s {createdEntry .role name [] with connectionLimit := some (-1), validUntil := some none}

theorem installedNames (ns : List Name) (s : State) :
    (ns.foldl install s).schema.roles = s.schema.roles ++ ns := by
  induction ns generalizing s with
  | nil => simp
  | cons n ns ih => simp [ih,install,created,createdEntry]

def start (cmd : RoleDDL) : State := Id.run do
  let s := (additional cmd).foldl install roleState
  let .settings ⟨_,_,.configuration (.assign .implicit [p,n] _)⟩ := cmd.edit | return s
  unless p == "auto_explain" && SchemaContract.catalogName n &&
      n.toList.all (fun c => c.isAlphanum || c == '_') do return s
  let cfg := s.roles.settings.map fun x =>
    {x with customParameters := some [⟨p ++ "." ++ n,false,false,none⟩]}
  return {s with roles := {s.roles with settings := cfg}}

private def plain (v : String) : Bool :=
  SchemaContract.catalogName v && v.toList.all fun c => c.toNat < 128 && (c.isAlphanum || c == '_')

/-- Only single-value assignments whose test-mode hooks accept the same
spelling. A missing entry short-circuits RESET before value validation. -/
def tested? : PersistentEdit → Option (Name × Option String)
  | .reset "max_stack_depth" => some ("max_stack_depth",none)
  | .set n (some v) => do
    match n with
    | "lc_messages" | "max_stack_depth" =>
      let _ ← (Administration.parameter n (some [.text v])).toOption
    | "role" | "session_authorization" =>
      -- PGC_S_TEST allows a named principal that is not installed yet.
      guard (plain v)
    | "search_path" =>
      guard (plain v && v == v.toLower && v.toList.head?.any (fun c => c.isAlpha || c == '_') &&
        !quoteKeywords.contains v)
    | _ => none
    return (n,some v)
  | _ => none

def change (s : State) (cfg : Settings) (n key : Name) (value : Option String) : State :=
  {s with roles := {s.roles with settings := some (cfg.writeName (some n) none key value)}}

/-- An ALTER ROLE default never rewrites the connected user's identity,
the membership graph, or the session's current GUC values. -/
theorem unchangedSession (s : State) (cfg : Settings) (n key : Name) (v : Option String) :
    let result := change s cfg n key v
    result.schema = s.schema ∧ result.roles.entries = s.roles.entries ∧
    result.roles.memberships = s.roles.memberships ∧
    result.roles.settings.bind (·.current) = cfg.current := by
  exact ⟨rfl,rfl,rfl,rfl⟩

structure DefaultEdit (s : State) (cmd : RoleDDL) where
  req : RoleSetting
  form : cmd.edit = .settings req
  raw : roleAction cmd = none
  alias : cmd.alias ≠ .group
  valid : s.wellFormed = true
  cfg : Settings
  settings : s.roles.settings = some cfg
  noRows : cfg.rows = []
  unqualified : req.database = none
  actor : Entry
  bound : s.lookup s.schema.currentUser = some actor
  authority : actor.flags.contains .superuser = true
  target : Name
  allowed : SettingScope s actor none req.target (some target)
  key : Name
  value : Option String
  tested : tested? req.edit = some (key,value)
  validOutput : (change s cfg target key value).wellFormed = true

private def defaultEdit? (s : State) (cmd : RoleDDL) : Option (DefaultEdit s cmd) := do
  match form : cmd.edit with
  | .settings req =>
    if ok : roleAction cmd = none ∧ cmd.alias ≠ .group ∧ s.wellFormed = true ∧ req.database = none then
      match declared : s.roles.settings, bound : s.lookup s.schema.currentUser, ref : req.target, test : tested? req.edit with
      | some cfg, some actor, some r, some (key,value) =>
        match hit : targetName s r with
        | some n =>
          match known : s.lookup n with
          | some e =>
            if h : cfg.rows = [] ∧ actor.flags.contains .superuser = true ∧ ordinary n = true ∧
                (change s cfg n key value).wellFormed = true then
              have auth : manager actor e = true := by simp [manager,h.2.1]
              have scope : SettingScope s actor none (some r) (some n) := .named hit known h.2.2.1 (.inr auth)
              return ⟨req,form,ok.1,ok.2.1,ok.2.2.1,cfg,declared,h.1,ok.2.2.2,actor,bound,h.2.1,
                n,ref.symm ▸ scope,key,value,test,h.2.2.2⟩
            none
          | none => none
        | none => none
      | _, _, _, _ => none
    none
  | _ => none

/-- A sole credential on a fresh NOLOGIN role is projected away before
checking other attributes. The JSON output deliberately omits passwordFree. -/
def registration? (cmd : RoleDDL) : Option RoleDDL := do
  let .declaration create (.named n) [.password style (some v)] := cmd.edit | none
  guard (style != .unencrypted && ordinary n && !roleNames.contains n &&
    (cmd.alias == .role || (!create && cmd.alias == .user)) &&
    v.utf8ByteSize ≤ 256 && v.toList.all fun c => ' ' ≤ c && c ≤ '~')
  return ⟨cmd.alias,.declaration create (.named n) [.password .plain none]⟩

def run (s : State) (cmd : RoleDDL) :=
  RoleContract.check (some s.schema) (some s.roles) cmd

/-- A SQL error in the checked catalog excludes a successful call of
the same transition checker, even if another catalog admits the command. -/
theorem noSuccess (rejected : run s cmd = .error (.invalid diagnostic)) :
    ¬∃ cert, run s cmd = .ok cert := by
  rintro ⟨cert,checked⟩
  rw [rejected] at checked
  contradiction

inductive Outcome (s : State) (cmd : RoleDDL) where
  | step (proof : Certificate (some s.schema) (some s.roles) cmd)
  | register (normalized : RoleDDL) (projection : registration? cmd = some normalized)
      (proof : Certificate (some s.schema) (some s.roles) normalized)
  | setting (proof : DefaultEdit s cmd)
  | reject (issue : SelectContract.Diagnostic) (why : run s cmd = .error (.invalid issue))

private def evaluate? (s : State) (cmd : RoleDDL) : Option (Outcome s cmd) := do
  match projection : registration? cmd with
  | some normalized =>
    return .register normalized projection (← (run s normalized).toOption)
  | none =>
    match cmd.edit with
    | .declaration _ _ attrs =>
      guard (!attrs.any fun a => a matches .password _ (some _) | .validUntil _)
    | .alter .. | .dropList .. | .rename .. | .membership .. => pure ()
    | .settings req =>
      guard (req.database.isNone && match req.edit with
        | .set n (some _) | .reset n => appName n || (tested? req.edit).isSome
        | .resetAll => true
        -- No module hook interprets a placeholder value. The full role
        -- checker below validates the name, authority and stored entry.
        | .configuration (.assign .implicit ["auto_explain",_] (.values [.text _]))
        | .configuration (.assign .implicit ["auto_explain",_] (.values [.integer _]))
        | .configuration (.readPath false ["auto_explain",_]) => true
        | _ => false)
    | _ => none
    match checked : run s cmd with
    | .ok cert => return .step cert
    | .error (.invalid d) =>
      guard (d.code.startsWith "postgresql.")
      return .reject d checked
    | .error (.unsupported _) => return .setting (← defaultEdit? s cmd)
    | _ => none

structure Report (source : String) (cmd : RoleDDL) where
  compact : IndexContract.Lookup.compact source = true
  empty : decodeCatalogJson source = .ok []
  outcome : Outcome (start cmd) cmd

def check? (source : String) (cmd : RoleDDL) : Option (Report source cmd) := do
  if h : IndexContract.Lookup.compact source then
    match decoded : decodeCatalogJson source with
    | .ok [] => return ⟨h,decoded,← evaluate? (start cmd) cmd⟩
    | _ => none
  none

def Report.issue (r : Report source cmd) : Option SelectContract.Diagnostic :=
  match r.outcome with
  | .reject issue _ => some issue
  | _ => none

private def rowJson (e : Entry) := Json.mkObj [
  ("name",toJson e.name),("flags",toJson (e.flags.map RoleFlag.label)),("connectionLimit",toJson e.connectionLimit),
  ("admin",toJson e.admin),("dropClear",toJson e.dropClear),("validUntil",toJson e.validUntil)]

private def edgeJson (e : Membership) := Json.mkObj [
  ("role",toJson e.role),("member",toJson e.member),("grantor",toJson e.grantor),
  ("admin",toJson e.admin),("inherit",toJson e.inheritRole),("set",toJson e.setRole)]

private def edits (s out : State) : Json :=
  let old := s.roles.entries
  let now := out.roles.entries
  let before := (s.roles.memberships.map (·.edges)).getD []
  let after := (out.roles.memberships.map (·.edges)).getD []
  let rows := (out.roles.settings.map (·.rows)).getD []
  Json.mkObj [
    ("written",toJson ((now.filter (!old.contains ·)).map rowJson)),
    ("removed",toJson (s.schema.roles.filter (!out.schema.roles.contains ·))),
    ("addedGrants",toJson ((after.filter (!before.contains ·)).map edgeJson)),
    ("removedGrants",toJson ((before.filter (!after.contains ·)).map edgeJson)),
    ("defaults",toJson (rows.map fun row => Json.mkObj [("role",toJson row.role),
      ("database",toJson row.database),("values",toJson row.values)]))]

def Report.json (r : Report source cmd) : Json :=
  let s := start cmd
  let (kind,result) := match r.outcome with
    | .step proof => ("role-catalog",edits s proof.output)
    | .register _ _ proof => ("registration",edits s proof.output)
    | .setting proof => ("persistent-default",edits s (change s proof.cfg proof.target proof.key proof.value))
    | .reject .. => ("refusal",Json.null)
  Json.mkObj [("kind",toJson kind),("additionalRoles",toJson (additional cmd)),("edits",result)]

end SQLean.RoleContract.Transitions
