import SQLean.InitialCatalog.FunctionInventory
import SQLean.PLpgSQL.Conditions
import SQLean.PLpgSQL.EntryFlow
import SQLean.PLpgSQL.SignatureEntry
import SQLean.PLpgSQL.StandaloneInvocation

/-! Conditional PL/pgSQL entry after a separate stock registration. When
the signature itself fails, keep compilation and alternative installations
distinct from execution in the rejected environment. -/
namespace SQLean.PLpgSQL.StandaloneEntry
open Advanced
open Lean (Json toJson)

/-- A direct recursive call with a single empty exception arm. The budget
counts the remaining calls before the assumed stack check intervenes.
Nothing here fixes a backend stack size or executes a recursive function. -/
inductive Recurs (handler : PLCondition) : Nat → Option String → Prop where
  | limit : Recurs handler 0 (some "54001")
  | normal : Recurs handler n none → Recurs handler (n+1) none
  | catches : Recurs handler n (some state) → conditionMatches state handler = true →
      Recurs handler (n+1) none
  | escapes : Recurs handler n (some state) → conditionMatches state handler = false →
      Recurs handler (n+1) (some state)

theorem stack_error (miss : conditionMatches "54001" h = false) (n : Nat) :
    Recurs h n (some "54001") := by
  induction n with
  | zero => exact .limit
  | succ _ ih => exact .escapes ih miss

theorem only_stack_error (miss : conditionMatches "54001" h = false)
    (run : Recurs h n result) : result = some "54001" := by
  induction run with
  | limit => rfl
  | normal _ ih => contradiction
  | catches _ hit ih =>
    cases ih
    rw [miss] at hit
    contradiction
  | escapes _ _ ih => exact ih

theorem no_normal_return (miss : conditionMatches "54001" h = false) (n : Nat) :
    ¬ Recurs h n none := fun run => by cases only_stack_error miss run

private def lockName := "pg_advisory_lock_shared"

/-- All arity-one candidates in the initial pg_catalog, including the
effect of defaults and variadics. The two-int4 overload needs two inputs. -/
private def unaryLocks :=
  (InitialCatalog.FunctionInventory.signatures.filter (fun s =>
    s.name == lockName && (s.variadicText || (s.inputs.length ≥ 1 && s.inputs.length - s.defaults ≤ 1))))
    |>.map (fun s => (s.oid,s.inputs,s.result))

inductive LockFailure : List Name → List Nat → Type where
  | publicOnly : LockFailure ["public","pg_advisory_lock_shared"] [20]
  | noCast (path : List Name)
      (stock : SelectContract.builtinName path = some lockName)
      (only : unaryLocks = [(2881,[20],2278)])
      (incompatible : SelectContract.implicitCast .text .int64 = false) :
      LockFailure path [25]

private def lock? : (path : List Name) → (args : List Nat) → Option (LockFailure path args)
  | ["public","pg_advisory_lock_shared"],[20] => some .publicOnly
  | path,[25] =>
    if h : SelectContract.builtinName path = some lockName ∧ unaryLocks = [(2881,[20],2278)] ∧
        SelectContract.implicitCast .text .int64 = false then some (.noCast path h.1 h.2.1 h.2.2)
    else none
  | _,_ => none

private def basic (r : Routine) (row : LanguageRoutineContract.ProcRow) :=
  row.name == r.name && row.schema == "public" && row.kind == "f" && !row.setResult &&
    row.configuration.isNone && row.parameterLayout.isNone && r.defaults.isEmpty &&
    r.arguments.all (·.mode == .input) && r.properties.isEmpty

inductive Use (r : Routine) (row : LanguageRoutineContract.ProcRow) where
  | flow (judgment : EntryFlow.Judgment r)
  | lock {path value} (plain : basic r row = true)
      (distinct : r.name ≠ lockName) (result : row.result = 16)
      (shape : r.body = .plpgsql (.perform (.call path [.parameter (.numbered 1)])
        (.returnValue (.literal (.bool value)) .done)))
      (failed : LockFailure path row.args)
  | recursive {handler} (plain : basic r row = true) (noArgs : row.args = [])
      (result : row.result = 2278) (unshadowed : InitialCatalog.routineNames.contains r.name = false)
      (shape : r.body = .plpgsql (.handled [] (.perform (.call [r.name] []) .done)
        (.last [handler] .done) .done))
      (lookup : conditionMatches "42883" handler = true)
      (miss : conditionMatches "54001" handler = false)
      (noReturn : ∀ n, ¬ Recurs handler n none)
      (propagates : ∀ n, Recurs handler n (some "54001"))

private def use? (r : Routine) (row : LanguageRoutineContract.ProcRow) (reason : String) :
    Option (Use r row) := do
  guard (reason != "routine_plpgsql_fallthrough" || !r.arguments.isEmpty)
  if let some flow := EntryFlow.derive? r reason then return .flow flow
  guard (reason == "function_signature")
  if plain : basic r row then
    match shape : r.body with
    | .plpgsql (.perform (.call path [.parameter (.numbered 1)]) (.returnValue (.literal (.bool _)) .done)) =>
      if h : r.name ≠ lockName ∧ row.result = 16 then
        return .lock plain h.1 h.2 shape (← lock? path row.args)
      else none
    | .plpgsql (.handled [] (.perform (.call [name] []) .done) (.last [handler] .done) .done) =>
      if same : name = r.name then
        if h : row.args = [] ∧ row.result = 2278 ∧ InitialCatalog.routineNames.contains r.name = false ∧
            conditionMatches "42883" handler = true ∧ conditionMatches "54001" handler = false then
          let ⟨empty,result,fresh,hit,miss⟩ := h
          return .recursive plain empty result fresh (same ▸ shape) hit miss
            (no_normal_return miss) (stack_error miss)
      none
    | _ => none
  else none

inductive Checked (source : String) (r : Routine) where
  | installed {parsed} (cert : StandaloneInvocation.Installation source parsed)
      (same : (parsed == r) = true) (entry : Use r cert.row)
  | blocked {parsed} (outer : Advanced.parse source = .ok (.routine parsed))
      (same : (parsed == r) = true) (obstacle : EntryFlow.Obstacle source r)
      (outcome : EntryFlow.Outcome) (compilation : obstacle.report = .inr outcome)
  | domain (cert : SignatureEntry.Certificate source)
      (same : (cert.routine == r) = true)
      (array : r.result = .scalar ⟨.array (.named none "void"),[]⟩)

def check? (source : String) (r : Routine) (reason : String) : Option (Checked source r) := do
  if reason == "routine_plpgsql_arguments" then
    match outer : Advanced.parse source with
    | .ok (.routine parsed) =>
      if same : parsed == r then
        let bad ← EntryFlow.blocked? source r (some reason) (some "postgresql.42P13")
        match result : bad.report with
        | .inr outcome => return .blocked outer same bad outcome result
        | _ => none
      else none
    | _ => none
  if reason == "routine_signature" then
    match shape : r.result with
    | .scalar ⟨.array (.named none "void"),[]⟩ =>
      let cert ← SignatureEntry.certify? source
      if same : cert.routine == r then return .domain cert same shape else none
    | _ => none
  guard (["function_signature","routine_plpgsql_fallthrough","plpgsql_into_field",
    "routine_polymorphic_invocation"].contains reason)
  let ⟨parsed,cert⟩ ← StandaloneInvocation.install? source
  if same : parsed == r then return .installed cert same (← use? r cert.row reason)
  else none

private def LockFailure.detail : LockFailure path args → String × String
  | .publicOnly => ("missing-public-lock","Call with a non-null bigint. The explicitly named public schema contains only the installed function.")
  | .noCast .. => ("lock-input","Call with non-null text. The sole one-argument overload takes bigint and no implicit text to bigint cast exists.")

private def Use.outcome : Use r row → EntryFlow.Outcome
  | .flow j => j.outcome
  | .lock _ _ _ _ failed =>
    let (rule,condition) := failed.detail
    ⟨"first-use",rule,condition,some ⟨"postgresql.42883","The requested advisory lock function does not resolve"⟩,
      [("callee",toJson lockName),("inputOids",toJson row.args),("lockReached",toJson false)]⟩
  | .recursive .. =>
    ⟨"first-use","recursive-call","Invoke this zero-argument function with a finite call budget. The PostgreSQL stack guard is the first interruption and raises 54001. The handler misses that error. Actual stack depth and other resource failures remain external.",
      some ⟨"postgresql.54001","The recursive self-call propagates the assumed stack limit error"⟩,
      [("self",toJson r.name),("normalReturn",toJson false),("conditionalSqlstate","54001")]⟩

def Checked.issue : Checked source r → Option SelectContract.Diagnostic
  | .installed _ _ entry => entry.outcome.diagnostic
  | .blocked _ _ _ outcome _ => outcome.diagnostic
  | .domain .. => none

private def detail (o : EntryFlow.Outcome) (installed : Bool) :=
  Json.mkObj ([("rule",toJson o.rule),("stage",toJson o.stage),("condition",toJson o.condition),
    ("installed",toJson installed)] ++ o.facts)

def Checked.report : Checked source r → Json
  | .installed _ _ entry => detail entry.outcome true
  | .blocked _ _ _ outcome _ => detail outcome false
  | .domain cert .. => cert.report.setObjVal! "stage" "separate-installation"

def Checked.conditions : Checked source r → List String
  | .installed _ _ entry =>
    ["First use of this separately installed PL/pgSQL function on PostgreSQL 16.15. Stock pg_catalog, bootstrap privileges, default search path and settings, initially empty public schema, no concurrent changes, interfering hooks or competing failures.",
     entry.outcome.condition]
  | .blocked _ _ _ outcome _ =>
    ["Stock PostgreSQL 16.15 validates the declaration before installation. No invocation is assumed.", outcome.condition]
  | .domain cert .. => cert.conditions

end SQLean.PLpgSQL.StandaloneEntry
