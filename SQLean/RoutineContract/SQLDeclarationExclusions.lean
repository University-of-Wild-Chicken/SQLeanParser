import SQLean.StatementContract
import SQLean.LanguageRoutineContract.Prerequisites

/-! Header failures of a SQL routine with an explicit, empty table list.
These checks do not resolve any language, type, relation or implementation.
In particular, two strings in one AS clause are not two body clauses. -/
namespace SQLean.RoutineContract.SQLDeclarationExclusions
open Advanced LanguageRoutineContract
open Lean (Json toJson)

inductive Rule where
  | procedureOption | duplicateOption | conflictingBodies
  deriving BEq, DecidableEq, Repr

def Rule.code : Rule → String
  | .duplicateOption => "42601"
  | .procedureOption | .conflictingBodies => "42P13"

def Rule.label : Rule → String
  | .procedureOption => "procedure-option"
  | .duplicateOption => "duplicate-option"
  | .conflictingBodies => "conflicting-bodies"

def Rule.message : Rule → String
  | .procedureOption => "Invalid attribute in a procedure definition"
  | .duplicateOption => "Conflicting or redundant routine options"
  | .conflictingBodies => "AS and an inline SQL body cannot occur together"

/-- Check the ordered options before the later choice of body source.
A procedure with WINDOW and both kinds of body fails at WINDOW. -/
inductive Refutes (d : RoutineDeclaration) : Rule → Prop where
  | forbidden (procedure : (d.result == .procedure) = true)
      (failure : declarationOptions d = .error (.sql "42P13")) : Refutes d .procedureOption
  | duplicate (failure : declarationOptions d = .error (.sql "42601")) : Refutes d .duplicateOption
  | both (options : declarationOptions d = .ok ()) (quoted : d.source.isSome = true)
      (inlineBody : d.hasInlineBody = true) : Refutes d .conflictingBodies

/-- A necessary condition for either representation of a body. An inline
definition requires no AS source, even if a handler ignores all quoted text. -/
structure Compatible (d : RoutineDeclaration) : Prop where
  options : declarationOptions d = .ok ()
  exclusive : d.hasInlineBody = true → d.source = none

variable {d : RoutineDeclaration} {k j : Rule}

theorem Refutes.unique (a : Refutes d k) (b : Refutes d j) : k = j := by
  cases a <;> cases b <;> simp_all

theorem Refutes.incompatible (bad : Refutes d k) : ¬ Compatible d := by
  intro good
  cases bad with
  | forbidden _ failure | duplicate failure =>
    rw [good.options] at failure
    contradiction
  | both _ quoted inlineBody => simp [good.exclusive inlineBody] at quoted

/-- No assignment of catalog objects, nor any interpretation of the
validator predicate, can repair this declaration. -/
theorem Refutes.noRegistration (bad : Refutes d k) :
    Prerequisites.Impossible (.inl d) := by
  rintro _ _ ⟨reg⟩
  apply bad.incompatible
  refine ⟨reg.certificate.options, ?_⟩
  intro h
  rw [reg.certificate.externalSource] at h
  contradiction

theorem Refutes.noEvidence (bad : Refutes d k) (ctx : StatementContract.Context)
    (source : Option String) :
    ¬ Nonempty (StatementContract.Evidence ctx (.routineDeclaration d) source) :=
  bad.noRegistration ctx.languageRoutines (fun _ => False)

structure Exclusion (d : RoutineDeclaration) where
  rule : Rule
  refused : Refutes d rule

def exclude? (d : RoutineDeclaration) : Option (Exclusion d) := do
  guard (d.source.isSome && d.languages.all (· == "sql") &&
    (d.language.isSome || d.hasInlineBody))
  match options : declarationOptions d with
  | .error (.sql "42P13") =>
    if proc : d.result == .procedure then return ⟨.procedureOption,.forbidden proc options⟩
    none
  | .error (.sql "42601") => return ⟨.duplicateOption,.duplicate options⟩
  | .ok () =>
    if quoted : d.source.isSome then
      if inlineBody : d.hasInlineBody then return ⟨.conflictingBodies,.both options quoted inlineBody⟩
    none
  | _ => none

def Exclusion.report (e : Exclusion d) : Json := Json.mkObj [
  ("rule",toJson e.rule.label),
  ("phase",toJson (if e.rule == .conflictingBodies then "body-selection" else "declaration-options")),
  ("routine",toJson d.name),("procedure",toJson (d.result == .procedure)),
  ("asClauses",toJson d.sources.length),("inlineBody",toJson d.hasInlineBody)]

def conditions := [
  "The declaration cannot be registered in any completion of the supplied catalog. No SQL body is invoked.",
  "The SQLSTATE identifies the declaration rule. Earlier failures such as namespace, privilege or signature lookup can change the first server diagnostic."]

end SQLean.RoutineContract.SQLDeclarationExclusions
