import SQLean.PLpgSQL.CommandEntry
import SQLean.PLpgSQL.SessionEntry

/-! Close the dynamic-command frame with independently checked substitutions.
Registration and the unknown actual argument are separate judgments. Each
reported substitution derives the ordinary supplied-command certificate,
including registration of session resources whenever those are required. -/
namespace SQLean.PLpgSQL.DynamicEntry
open Advanced PostgresScript.PLDefinition DynamicObligation
open Lean (Json toJson)

inductive Installation where
  | temporary | publicSchema | suppliedSchema

def Installation.label : Installation → String
  | .temporary => "temporary"
  | .publicSchema => "public"
  | .suppliedSchema => "supplied-schema"

/-- The separate named-schema case checks a fresh writable schema with the
same types and search path. It cannot change the initial CREATE verdict. -/
def environment? (d : RoutineDeclaration) :
    Option (Installation × LanguageRoutineContract.State) := do
  let ns := d.schema.getD "public"
  if ns == "pg_temp" then return (.temporary,← InitialCatalog.temporaryPLCreation? d)
  let state ← InitialCatalog.creation? d
  if ns == "public" then return (.publicSchema,state)
  guard (InitialCatalog.unknownSchema ns && !ns.startsWith "pg_" && !state.schemas.contains ns)
  return (.suppliedSchema,{state with
    schemas := ns :: state.schemas, createSchemas := ns :: state.createSchemas})

variable {source : String} {stmt : Advanced.Statement}

structure Installed (c : DynamicObligation.Certificate source stmt) where
  site : Installation
  state : LanguageRoutineContract.State
  environment : environment? c.declaration = some (site,state)
  registration : RegisteredPL source c.routine (some state)
  accepted : registerPL source c.routine (some state) [] 1024 c.compiled.outer = .ok registration
  checked : registration.registration.before.checkFunctionBodies = true
  schema : registration.registration.certificate.row.schema = c.routine.schema.getD "public"

variable {c : DynamicObligation.Certificate source stmt}

/-- The original header and literal, including all the PL declarations, have
been checked by the validator in the installation used to justify entry. -/
theorem Installed.compiled (i : Installed c) :
    Nonempty (StoredPLDefinition source c.routine c.declaration (some i.state) c.literal) := by
  have same : i.registration.definition = c.declaration :=
    Option.some.inj (i.registration.header.symm.trans c.compiled.header)
  have text : i.registration.registration.certificate.row.source = c.literal :=
    Option.some.inj (i.registration.extracted.symm.trans c.compiled.extracted)
  have h := i.registration.compiled i.checked
  rw [text,same] at h
  exact h

def install? (c : DynamicObligation.Certificate source stmt) : Option (Installed c) := do
  match env : environment? c.declaration with
  | some (site,state) =>
    match reg : registerPL source c.routine (some state) [] 1024 c.compiled.outer with
    | .ok installed =>
      if h : installed.registration.before.checkFunctionBodies = true ∧
          installed.registration.certificate.row.schema = c.routine.schema.getD "public" then
        return ⟨site,state,env,installed,reg,h.1,h.2⟩
      none
    | .error _ => none
  | none => none

private def input (text : String) (initial : Bool) (other : Option Json := none) :=
  Json.mkObj ([("tables",.arr #[]),("plpgsqlCommandText",.str text)] ++
    (if initial then [("plpgsqlInitialCatalog",.bool true)] else []) ++
    other.toList.map fun v => ("plpgsqlCommandSecondArgument",v))

/-- A finite, nonempty family of entry environments selected by *syntax*
alone. Include both branches of a flag and both empty and nonempty PREPARE
declarations. No argument of a real caller is inferred from these witnesses. -/
def bindings {r : Routine} (f : Frame r) : List Json :=
  let values := ["SELECT 3 AS a","SELECT 7 AS a"]
  match f with
  | .direct .. | .capture .. => values.map fun q => input q false
  | .prepare p _ =>
    match p.extra with
    | .none => values.map fun q => input q true
    | .flag _ => values.flatMap fun q => [input q true (some (.bool true)),input q true (some (.bool false))]
    | .declarations _ => [input "SELECT 3 AS a" true (some (.str "")),
        input "SELECT $1 AS a" true (some (.str "(integer)")),input "SELECT 7 AS a" true (some (.str ""))]
  | .view _ .orderedValues _ => [input "SELECT 1 AS id, 3 AS val" true,input "SELECT 1 AS id, 7 AS val" true]
  | .stock .. | .view .. => values.map fun q => input q true

/-- Recheck arbitrary complete environments against this same compiled
routine. A failed substitution prevents certification of the whole list. -/
private def discharge {r : Routine} (f : Frame r) : (xs : List Json) →
    Option (PLift (∀ x ∈ xs, f.Residual x.compress))
  | [] => some ⟨by simp⟩
  | x :: xs => do
    let ok ← (CommandEntry.check? f x.compress).orElse fun _ => SessionEntry.check? f x.compress
    let rest ← discharge f xs
    return ⟨by
      intro y h
      rcases List.mem_cons.mp h with eq | later
      · subst y; exact ok.down
      · exact rest.down y later⟩

structure Entry (c : DynamicObligation.Certificate source stmt) (xs : List Json) where
  installed : Installed c
  nonempty : xs ≠ []
  resolved : ∀ x ∈ xs, c.frame.Residual x.compress

theorem Entry.specialize {xs : List Json} (e : Entry c xs) {x : Json} (h : x ∈ xs) :
    Nonempty (StoredPLDefinition source c.routine c.declaration (some e.installed.state) c.literal) ∧
    Nonempty (c.frame.Target x.compress) :=
  ⟨e.installed.compiled,c.frame.instantiate (e.resolved x h)⟩

def check? (c : DynamicObligation.Certificate source stmt) (xs : List Json) : Option (Entry c xs) := do
  if nonempty : xs.isEmpty = false then
    return ⟨← install? c,by intro h; simp [h] at nonempty,(← discharge c.frame xs).down⟩
  none

/-- Only a standalone request can introduce a family of commands. Each
member is a complete invocation environment, never a patch to another one.
A malformed request gives the empty list and fails the nonemptiness check. -/
def requested {r : Routine} (f : Frame r) : Option Json → List Json
  | none => bindings f
  | some doc =>
    let xs := (doc.getObjVal? "plpgsqlCommandBindings" >>= Json.getArr?).toOption.getD #[]
    if doc == Json.mkObj [("tables",.arr #[]),("plpgsqlCommandBindings",.arr xs)] then
      xs.toList
    else []

structure Certificate (source : String) (stmt : Advanced.Statement) (request : Option Json) where
  obligation : DynamicObligation.Certificate source stmt
  entry : Entry obligation (requested obligation.frame request)

def certify? (source : String) (stmt : Advanced.Statement) (request : Option Json := none) :
    Option (Certificate source stmt request) := do
  let c ← DynamicObligation.certify? source stmt
  return ⟨c,← check? c (requested c.frame request)⟩

variable {request : Option Json}

def Certificate.conditions (p : Certificate source stmt request) : List String := [
  match p.entry.installed.site with
  | .temporary => "Install this exact function in the backend's new pg_temp namespace before entry."
  | .publicSchema => "Install this exact function in public in a fresh PostgreSQL 16.15 database."
  | .suppliedSchema => "First create the displayed empty writable schema and install this exact function there. The original CREATE verdict is independent.",
  "Each commandContext.bindings environment is checked separately in a fresh PostgreSQL 16.15 session with stock catalogs, PL/pgSQL, defaults, permissions, unshadowed built-ins and no hooks or concurrent changes.",
  "Use exactly the displayed non-null arguments and session prerequisites. No actual caller is assumed. The check concerns command typing and the stated frame. Planning, effects and runtime exceptions remain external."]

def Certificate.fields (p : Certificate source stmt request) (prior : Json) : List (String × Json) :=
  let plan := p.obligation.report
  let context := Json.mkObj [("kind","dynamic"),("policy",toJson (if request.isSome then "supplied-bindings" else "checked-bindings")),
    ("schema",toJson p.entry.installed.registration.registration.certificate.row.schema),
    ("installation",toJson p.entry.installed.site.label),
    ("rule",toJson p.obligation.frame.rule),
    ("bindings",toJson (requested p.obligation.frame request))]
  [("stage","plpgsql-body"),("commandContext",context),
    ("invocationAssurance",prior.setObjVal! "staticContract" plan)]

end SQLean.PLpgSQL.DynamicEntry
