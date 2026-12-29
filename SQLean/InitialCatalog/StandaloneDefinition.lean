import SQLean.CallableDefinitionContract.Actions
import SQLean.DefinitionPrerequisiteJson
import SQLean.InitialCatalog.EarlyUtility
import SQLean.InitialCatalog.Definitions
import SQLean.InitialCatalog.TypeCreation

/-! Standalone CREATE AGGREGATE, CREATE OPERATOR and base type checks.
An empty list of tables alone does not close pg_type, pg_proc or the
namespace inventory. Decisions here are conditional on the stated
stock catalog. Explicit catalogs, universal refusals and the application
support-function projections have priority. -/
namespace SQLean.InitialCatalog.StandaloneDefinition
open Advanced
open Lean (Json toJson)

inductive Effect where
  | shell (name : Name) (input output : Nat)
  | callable (row : Callable.Output)
  | projected (row : OperatorObjectContract.Row)

/-- Absence of a creation namespace is checked before any type-specific
support lookup. Inside public, use the same shell and support judgments
as the fresh database checker, including its symbolic allocation slots. -/
def evaluate : Advanced.Statement → Option (Except String Effect)
  | .baseType cmd => do
    if cmd.target.length > 3 then return .error "42601"
    let localCmd := match cmd.target with
      | ["postgres",ns,n] => {cmd with target := [ns,n]}
      | _ => cmd
    if let some c := EarlyUtility.refute? (.baseType localCmd) then
      return .error c.val
    match ← TypeCreation.base localCmd with
    | .error code => return .error code
    | .ok (.shell name input output) => return .ok (.shell name input output)
    | _ => none
  | .callableDefinition cmd =>
    match Callable.projectedOperator cmd with
    | some op => some (.ok (.projected op))
    | none =>
      match Callable.evaluate cmd with
      | .ok row => some (.ok (.callable row))
      | .error (.sql code) => some (.error code)
      | .error (.outside _) => none
  | _ => none

theorem callable_exact {cmd out} (full : Callable.projectedOperator cmd = none) :
    evaluate (.callableDefinition cmd) = some (.ok (.callable out)) ↔
      Callable.evaluate cmd = .ok out := by
  simp only [evaluate,full]
  cases Callable.evaluate cmd with
  | ok row => simp
  | error e => cases e <;> simp

theorem callable_failure {cmd code}
    (h : evaluate (.callableDefinition cmd) = some (.error code)) :
    ∀ out, Callable.evaluate cmd ≠ .ok out := by
  intro out success
  simp [evaluate,success] at h
  split at h <;> cases h

private def eligible (schema : String) (statement : Advanced.Statement) : Option Bool := do
  if let some c := DefinitionPrerequisites.check? schema statement then
    let .deferred := c.outcome | none
    return true
  if let .callableDefinition cmd := statement then
    guard ((CallableDefinitionContract.Actions.check? schema cmd).isNone)
  return false

structure Certificate (schema : String) (statement : Advanced.Statement) where
  compact : CallableDefinitionContract.Actions.compact schema = true
  pending : Bool
  prior : eligible schema statement = some pending
  decision : Definitions.Decision (evaluate statement)

def check? (schema : String) (statement : Advanced.Statement) :
    Option (Certificate schema statement) := do
  if bare : CallableDefinitionContract.Actions.compact schema then
    match h : eligible schema statement with
    | none => none
    | some pending =>
      return ⟨bare,pending,h,← Definitions.decide? (evaluate statement)⟩
  else none

def Certificate.conditions (_ : Certificate env stmt) : List String :=
  match stmt with
  | .callableDefinition _ => Callable.conditions
  | _ => Definitions.conditions ++ ["Base-type names and shell occupancy are closed in the target namespace. Each command starts without user-defined types or support functions."]

def Certificate.issue (c : Certificate env stmt) : Option String :=
  match c.decision with
  | .accept _ _ => none
  | .reject code _ => some code

private def Effect.json : Effect → Json
  | .shell n i o => Json.mkObj [("shell",Json.mkObj [("name",toJson n),("schema","public"),
      ("owner","sqlean_test"),("defined",toJson false),("kind","p"),("input",toJson i),("output",toJson o)])]
  | .projected row => Json.mkObj [("operator",toJson row)]
  | .callable row =>
    let obj := row.after.objects
    Json.mkObj [("operators",toJson obj.operators),
      ("routines",toJson (obj.catalog.functions.filter (·.kind == "a"))),
      ("aggregates",toJson obj.aggregates),("aggregateRows",toJson row.after.aggregateRows),
      ("support",toJson row.extra),("freshOids",toJson row.after.freshOids)]

def Certificate.json (c : Certificate env stmt) : Json :=
  let effect := match c.decision with
    | .reject _ _ => Json.null
    | .accept e _ => e.json
  Json.mkObj [("effect",effect),("sqlstate",toJson c.issue)]

end SQLean.InitialCatalog.StandaloneDefinition
