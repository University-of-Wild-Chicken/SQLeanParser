import SQLean.RoutineContract.Checker
import SQLean.LanguageRoutineContract.Checker
import SQLean.SessionGucContract.Checker
import SQLean.InitialCatalog.Settings

/-! Scalar SQL and PL/pgSQL bodies under routine-local SET.

The installation order of proconfig is distinct from the effective display
values of the settings. PostgreSQL replaces repeated keys in their original
position. The assignment/use judgments below admit a single pure return so
that neither a body SET nor another routine can change or capture this scope.
A role or text-search setting additionally needs a successful registration
against an explicit, closed catalog. -/
namespace SQLean.RoutineContract.LocalSettings
open Advanced

abbrev Installer := Option LanguageRoutineContract.State

structure Entry where
  name : String
  raw : String
  display : Option String
  deriving Repr, DecidableEq

def Entry.stored (e : Entry) : String := e.name ++ "=" ++ e.raw

private def assign (key value : String) : GucCommand :=
  .assign .localScope [key] (.values [.text value])

/-- A projection on one user-settable GUC. Its assignment is absolute,
so the stock projection is used only to validate and display that value.
The caller's previous setting is not inferred from this projection. -/
structure Display (key raw shown : String) where
  allowed : key = "work_mem" ∨ key = "client_min_messages"
  before : SessionGucContract.State
  available : InitialCatalog.settings (assign key raw) = some before
  enter : SessionGucContract.Certificate {before with phase := "active"} (assign key raw)
  readback : SessionGucContract.Certificate enter.output.state (.show key)
  observes : readback.output.rows = [[some shown]]

inductive Applied : Installer → String → String → Option String → Prop where
  | scalar (evidence : Nonempty (Display key value shown)) : Applied active key value (some shown)
  | actor (root : s.superuser = true) (self : value = s.actor) (ordinary : value ≠ "none")
      (present : s.configurationRoles.any (·.contains value) = true) :
      Applied (some s) "role" value none
  | dictionary (root : s.superuser = true) (visible : s.textSearchConfigs.any (·.contains value) = true) :
      Applied (some s) "default_text_search_config" value none

private def apply? (active : Installer) (key raw : String) :
    Option {shown // Applied active key raw shown} := do
  if h : key = "work_mem" ∨ key = "client_min_messages" then
    match base : InitialCatalog.settings (assign key raw) with
    | none => none
    | some before =>
      let start ← (SessionGucContract.check {before with phase := "active"} (assign key raw)).toOption
      let stop ← (SessionGucContract.check start.output.state (.show key)).toOption
      match read : stop.output.rows with
      | [[some value]] => return ⟨some value,.scalar ⟨⟨h,before,base,start,stop,read⟩⟩⟩
      | _ => none
  else
    match activeEq : active,keyEq : key with
    | some s,"role" =>
      if ok : s.superuser = true ∧ raw = s.actor ∧ raw ≠ "none" ∧
          s.configurationRoles.any (·.contains raw) = true then
        return ⟨none,by rw [activeEq,keyEq]; exact .actor ok.1 ok.2.1 ok.2.2.1 ok.2.2.2⟩
      else none
    | some s,"default_text_search_config" =>
      if ok : s.superuser = true ∧ s.textSearchConfigs.any (·.contains raw) = true then
        return ⟨none,by rw [activeEq,keyEq]; exact .dictionary ok.1 ok.2⟩
      else none
    | _,_ => none

def put (e : Entry) : List Entry → List Entry
  | [] => [e]
  | h :: t => if h.name = e.name then e :: t else h :: put e t

def lookup (key : String) : List Entry → Option Entry
  | [] => none
  | h :: t => if h.name = key then some h else lookup key t

theorem last_assignment (entry : Entry) (xs : List Entry) :
    lookup entry.name (put entry xs) = some entry := by
  induction xs with
  | nil => simp [lookup,put]
  | cons h t ih =>
    by_cases p : h.name = entry.name <;> simp [lookup,put,p,ih]

theorem other_assignment (entry : Entry) (xs : List Entry) (different : entry.name ≠ key) :
    lookup key (put entry xs) = lookup key xs := by
  induction xs with
  | nil => simp [put,lookup,different]
  | cons h t ih =>
    by_cases p : h.name = entry.name <;> simp [put,lookup,p,different,ih]

inductive Replay (active : Installer) : List RoutineProperty → List Entry → List Entry → Prop where
  | done : Replay active [] before before
  | set (effect : Applied active key.toLower value display)
      (rest : Replay active ps (put ⟨key.toLower,value,display⟩ before) after) :
      Replay active (.config (.set key (some value)) :: ps) before after

def replay? (active : Installer) : (ps : List RoutineProperty) → (before : List Entry) →
    Option {after // Replay active ps before after}
  | [],before => some ⟨before,.done⟩
  | .config (.set key (some value)) :: ps,before => do
    let a ← apply? active key.toLower value
    let b ← replay? active ps (put ⟨key.toLower,value,a.val⟩ before)
    return ⟨b.val,.set a.property b.property⟩
  | _,_ => none

def returned? : RoutineBody → Option Advanced.Expr
  | .plpgsql (.returnValue e .done) | .directReturn e
  | .atomic [] (some e) | .atomicCommands [] (some e)
  | .quoted [.query ⟨.select ⟨[.expression e _],none,none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩] => some e
  | _ => none

private def pureScalar : Advanced.Expr → Bool
  | .literal (.int _) | .literal (.bool _) | .parameter (.numbered _) | .column none _ none => true
  | .binary op left right =>
    [BinOp.add,.sub,.mul].contains op && pureScalar left && pureScalar right
  | _ => false

inductive Observation (effective : List Entry) : Advanced.Expr → Option (String × String) → Prop where
  | pure (allowed : pureScalar e = true) : Observation effective e none
  | read (stock : fn = ["current_setting"] ∨ fn = ["pg_catalog","current_setting"])
      (binding : lookup key effective = some ⟨key,raw,some value⟩) :
      Observation effective (.call fn [.literal (.text key)]) (some (key,value))

private def observe? (effective : List Entry) (e : Advanced.Expr) :
    Option {reading // Observation effective e reading} := do
  if ok : pureScalar e = true then return ⟨none,.pure ok⟩
  match shape : e with
  | .call fn [.literal (.text key)] =>
    if ok : fn = ["current_setting"] ∨ fn = ["pg_catalog","current_setting"] then
      match found : lookup key effective with
      | some ⟨name,raw,some value⟩ =>
        if same : name = key then
          return ⟨some (key,value),by rw [shape]; exact .read ok (by simpa only [same] using found)⟩
        else none
      | _ => none
    else none
  | _ => none

def plain (r : Routine) := {r with properties := []}

private def primitive : DataType → Bool
  | ⟨.int,[]⟩ | ⟨.text,[]⟩ | ⟨.bool,[]⟩ => true
  | _ => false

def eligible (r : Routine) : Bool := Id.run do
  let .scalar result := r.result | return false
  return primitive result && r.arguments.all (fun arg => arg.mode == .input && primitive arg.type) &&
    !r.properties.isEmpty && r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty

/-- Independently replay the byte strings stored by the registration
checker. This uses its own duplicate-key and hook handling rather than
the Entry representation used to derive the local observation. -/
def stored? (r : Routine) (active : Installer) : Option (List String) := do
  let s := active.getD default
  let lang ← match active with
    | some state => (LanguageRoutineContract.findLanguage state
        (LanguageRoutineContract.builtinLanguage r)).toOption
    | none => some (default : LanguageRoutineContract.Language)
  let mut config := []
  for property in r.properties do
    let .config edit := property | none
    config ← (LanguageRoutineContract.configure s lang config edit).toOption
  return config

/-- The inner certificate is for exactly the original signature and AST,
after the configuration edits have been discharged by Replay. -/
structure Checked (r : Routine) (catalog : Catalog) (caller : PLpgSQL.Caller) (active : Installer) where
  scalar : eligible r = true
  access : LanguageRoutineContract.BuiltinAccess r active
  effective : List Entry
  settings : Replay active r.properties [] effective
  stored : stored? r active = some (effective.map Entry.stored)
  expression : Advanced.Expr
  body : returned? r.body = some expression
  reading : Option (String × String)
  value : Observation effective expression reading
  typed : RoutineContract.Certificate .basicV37 catalog (plain r) caller

def check? (r : Routine) (catalog : Catalog) (caller : PLpgSQL.Caller) (active : Installer) :
    Option (Checked r catalog caller active) := do
  if ok : eligible r = true then
    let ⟨access⟩ ← (LanguageRoutineContract.checkBuiltinAccess active r).toOption
    let replay ← replay? active r.properties []
    match returned : returned? r.body with
    | some e =>
      let obs ← observe? replay.val e
      let ⟨cert⟩ ← (RoutineContract.check .basicV37 catalog (plain r) 1024 caller).toOption
      if same : stored? r active = some (replay.val.map Entry.stored) then
        return ⟨ok,access,replay.val,replay.property,same,e,returned,obs.val,obs.property,cert⟩
      else none
    | none => none
  else none

/-- A readback of an assigned GUC includes a binding in precisely the
configuration checked by the declaration rules. -/
theorem Observation.observed {effective expr} {key value : String}
    (h : Observation effective expr (some (key,value))) :
    ∃ raw, lookup key effective = some ⟨key,raw,some value⟩ := by
  cases h with
  | read _ binding => exact ⟨_,binding⟩

def Checked.fields {r catalog caller active} (cert : Checked r catalog caller active) : List (String × Lean.Json) :=
  let reading := cert.reading.toList.map fun (key,value) =>
    ("readback",Lean.Json.mkObj [("name",Lean.toJson key),("value",Lean.toJson value)])
  let configuration := cert.effective.map Entry.stored
  [("routineSettings",Lean.Json.mkObj ([
    ("scope",Lean.toJson "function-entry"),("proconfig",Lean.toJson configuration),
    ("registered",Lean.toJson active.isSome),("restoredOnReturn",Lean.toJson true)] ++ reading))]

def conditions := [
  "The function is installed with the indicated settings. Execution uses the stock PostgreSQL 16.15 GUC definitions and built-in functions, no intervening hooks, and a stable catalog.",
  "Any role selection requires the same authenticated superuser and the supplied closed role inventory. Text search configurations are visible in the supplied search path.",
  "The return expression cannot modify a setting. On normal return the caller's settings are restored. Body typing does not assert successful execution on all data values."]

end SQLean.RoutineContract.LocalSettings

namespace SQLean.RoutineContract.LocalSettings
open Advanced

private def roleEdit (s : LanguageRoutineContract.State) : RoutineProperty :=
  .config (.set "role" (some s.actor))

/-- The validator may install an existing role without any security
switch. The security-definer call establishes its local user ID before
installing proconfig. That context disallows any SET ROLE, including an
assignment of the very same superuser. Require zero formal arguments
and one setting so no strictness, argument, or earlier hook can intervene. -/
structure Denied (r : Routine) (catalog : Catalog) (caller : PLpgSQL.Caller)
    (s : LanguageRoutineContract.State) where
  noArgs : r.arguments = []
  definer : r.properties = [.security true,roleEdit s] ∨ r.properties = [roleEdit s,.security true]
  setting : Checked {r with properties := [roleEdit s]} catalog caller (some s)
  only : setting.effective = [⟨"role",s.actor,none⟩]

def denied? (r : Routine) (catalog : Catalog) (caller : PLpgSQL.Caller)
    (s : LanguageRoutineContract.State) : Option (Denied r catalog caller s) := do
  match h : r.properties, x : r.arguments with
  | [.security true,.config (.set "role" (some actor))],[] =>
    if who : actor = s.actor then
      let c ← check? {r with properties := [roleEdit s]} catalog caller (some s)
      if one : c.effective = [⟨"role",s.actor,none⟩] then
        return ⟨x,.inl (by simpa only [roleEdit,who] using h),c,one⟩
      else none
    else none
  | [.config (.set "role" (some actor)),.security true],[] =>
    if who : actor = s.actor then
      let c ← check? {r with properties := [roleEdit s]} catalog caller (some s)
      if one : c.effective = [⟨"role",s.actor,none⟩] then
        return ⟨x,.inr (by simpa only [roleEdit,who] using h),c,one⟩
      else none
    else none
  | _,_ => none

def Denied.issue {r catalog caller state} (_ : Denied r catalog caller state) : SelectContract.Diagnostic :=
  ⟨"postgresql.42501","A security-definer function cannot set role during entry"⟩

def Denied.fields {r catalog caller state} (h : Denied r catalog caller state) : List (String × Lean.Json) :=
  [("controlStage",Lean.toJson "function-invocation"),
   ("routineSettingError",Lean.Json.mkObj [("scope",Lean.toJson "function-entry"),
    ("securityDefiner",Lean.toJson true),("proconfig",Lean.toJson (h.setting.effective.map Entry.stored))])]

end SQLean.RoutineContract.LocalSettings
