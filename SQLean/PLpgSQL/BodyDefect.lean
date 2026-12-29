import SQLean.PostgresScript.PLDefinition
import SQLean.PLpgSQL.Flow

/-!
Necessary conditions for PL/pgSQL body validity. These facts can be
derived even if registration failed before the validator was entered.
The caller supplies no trigger row, parameter values or column descriptors.
Named composite premises are conditional on actual type resolution.
-/
namespace SQLean.PLpgSQL.BodyDefect
open Advanced PostgresScript.PLDefinition

inductive Issue where
  | unboundCursor
  | triggerEnd
  | diagnosticRecord (typeName : Name)
  | integerReturn (typeName : Name)

def Issue.composite : Issue → Option Name
  | .diagnosticRecord t | .integerReturn t => some t
  | _ => none

def Issue.compileTime : Issue → Bool
  | .unboundCursor | .diagnosticRecord _ => true
  | _ => false

def Issue.state : Issue → String
  | .unboundCursor | .diagnosticRecord _ => "42601"
  | .triggerEnd => "2F005"
  | .integerReturn _ => "42804"

/-- An integer RETURN independently of input values and composite fields.
The bounded sum avoids integer overflow before the return check. -/
inductive ReturnsInteger : PLProgram → Prop where
  | add (fits : x + y ≤ 2147483647) :
      ReturnsInteger (.returnValue (.binary .add (.literal (.int x)) (.literal (.int y))) .done)
  | localValue (fits : x ≤ 2147483647) :
      ReturnsInteger (.declared [.scalar ⟨n,⟨.int,[]⟩,false,false,some (.literal (.int x))⟩]
        (.returnValue (.column none n none) .done) .done)

/-- Each constructor points to the offending operand. A scalar
refcursor declaration never binds a query to the FOR cursor. -/
inductive Derives : List RoutineArgument → RoutineResult → PLProgram → Issue → Prop where
  | cursor (blocked : ∀ c : CompileContext, c.cursors.lookup n = none →
        c.writable ⟨.boundCursor ⟨none,n⟩ true [],""⟩ = false) : Derives [] .voidFunction
      (.declared [.scalar ⟨n,⟨.named none "refcursor",[]⟩,false,false,none⟩]
        (.forCursor none dst n body .done []) .done) .unboundCursor
  | missing (fallthrough : alwaysReturns .done = false) :
      Derives [] (.scalar ⟨.named none "trigger",[]⟩) .done .triggerEnd
  | diagnostic (visible : n ≠ "found")
      (blocked : ∀ c : CompileContext, c.records.contains n = true →
        c.writable ⟨.diagnostic [n] true,""⟩ = false) :
      Derives [⟨some n,⟨.named none t,[]⟩,.input⟩] .voidFunction
        (.diagnostics false [(n,.rowCount)] (.returnVoid .done)) (.diagnosticRecord t)
  | mismatch (integer : ReturnsInteger body) :
      Derives [] (.scalar ⟨.named none t,[]⟩) body (.integerReturn t)

def integer? : (p : PLProgram) → Option (PLift (ReturnsInteger p))
  | .returnValue (.binary .add (.literal (.int x)) (.literal (.int y))) .done =>
    if h : x + y ≤ 2147483647 then some ⟨.add h⟩ else none
  | .declared [.scalar ⟨n,⟨.int,[]⟩,false,false,some (.literal (.int x))⟩]
        (.returnValue (.column none m none) .done) .done => by
      if h : n = m then
        subst m
        exact if f : x ≤ 2147483647 then some ⟨.localValue f⟩ else none
      else exact none
  | _ => none

structure Witness (args : List RoutineArgument) (result : RoutineResult) (p : PLProgram) where
  issue : Issue
  proof : Derives args result p issue

def certify : (args : List RoutineArgument) → (result : RoutineResult) → (p : PLProgram) →
    Option (Witness args result p)
  | [], .voidFunction, .declared [.scalar ⟨n,⟨.named none "refcursor",[]⟩,false,false,none⟩]
        (.forCursor none _ c _ .done []) .done => by
      if h : n = c then
        subst c
        exact some ⟨_,.cursor (by
          intro ctx absent
          simp [CompileContext.writable,absent])⟩
      else exact none
  | [], .scalar ⟨.named none "trigger",[]⟩, .done => some ⟨_,.missing (FallsThrough.noReturn .done)⟩
  | [⟨some n,⟨.named none t,[]⟩,.input⟩], .voidFunction,
        .diagnostics false [(m,.rowCount)] (.returnVoid .done) => by
      if h : n = m then
        subst m
        exact if f : n ≠ "found" then some ⟨_,.diagnostic f (by
          intro ctx present
          simp [CompileContext.writable] at *
          exact fun _ => present)⟩ else none
      else exact none
  | [], .scalar ⟨.named none t,[]⟩, p => do
    let integer ← integer? p
    return ⟨.integerReturn t,.mismatch integer.down⟩
  | _,_,_ => none

private def defect? (r : Routine) : Option Lean.Json := do
  guard (r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty && r.properties.isEmpty)
  let .plpgsql body := r.body | none
  let proof ← certify r.arguments r.result body
  let issue := proof.issue
  return Lean.Json.mkObj [
    ("stage",Lean.toJson (if issue.compileTime then "compilation" else "on-entry")),
    ("sqlstate",Lean.toJson issue.state),
    ("requiresComposite",Lean.toJson issue.composite),
    ("scope",Lean.toJson "If reached with stock PL/pgSQL, built-in types and operators, and any indicated composite type resolved. No registration or invocation claim.")]

/-- Once a single named input is bound to an ordinary base type,
returning that same slot transfers its value, including NULL. -/
inductive Identity : List RoutineArgument → RoutineResult → PLProgram → Name → Prop where
  | named (visible : n ≠ "found") :
      Identity [⟨some n,⟨.named none t,[]⟩,.input⟩] (.scalar ⟨.named none t,[]⟩)
        (.returnValue (.column none n none) .done) t

inductive Transfers (input : Option α) : List RoutineArgument → PLProgram → Option α → Prop where
  | named (visible : n ≠ "found") : Transfers input [⟨some n,t,.input⟩]
      (.returnValue (.column none n none) .done) input

theorem Identity.exact {α : Type} (proof : Identity args result p name) (input : Option α) :
    Transfers input args p input ∧ ∀ other, Transfers input args p other → other = input := by
  cases proof with
  | named visible =>
    refine ⟨.named visible,?_⟩
    intro other h
    cases h
    rfl

def identity? : (args : List RoutineArgument) → (result : RoutineResult) →
    (p : PLProgram) → Option ((t : Name) × PLift (Identity args result p t))
  | [⟨some n,⟨.named none t,[]⟩,.input⟩], .scalar ⟨.named none u,[]⟩,
      .returnValue (.column none m none) .done => by
      if h : n = m ∧ t = u then
        rcases h with ⟨rfl,rfl⟩
        exact if visible : n ≠ "found" then some ⟨_,⟨.named visible⟩⟩ else none
      else exact none
  | _,_,_ => none

def report? (r : Routine) : Option Lean.Json := do
  if let some issue := defect? r then return issue
  guard (r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty && r.properties.isEmpty)
  let .plpgsql body := r.body | none
  let ⟨name,_⟩ ← identity? r.arguments r.result body
  return Lean.Json.mkObj [
    ("stage",Lean.toJson "on-entry"),
    ("inputPosition",Lean.toJson 1),
    ("requiresBase",Lean.toJson name),
    ("scope",Lean.toJson "After binding the same ordinary base type for input and result, return the input unchanged including NULL. No registration or invocation claim.")]

/-- Every published consequence is conditional. A compiler defect has
no execution premises. Streams and external return values are inputs
to the transfer law, not a computed or guaranteed database state. -/
def withConditions (fact : Lean.Json) : Lean.Json :=
  fact.setObjVal! "conditions" (Lean.toJson "Conditional on reaching the stated stage with stock PostgreSQL 16.15 PL/pgSQL, unshadowed built-ins, no interfering hooks and default settings unless specified. At execution, assume well-typed inputs, sufficient resources, the stated name and descriptor bindings, permissions, actual visible streams and successful external operations except for errors explicitly derived. No registration, invocation or data availability claim.")

end SQLean.PLpgSQL.BodyDefect
