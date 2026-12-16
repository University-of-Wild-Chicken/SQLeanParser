import SQLean.PLpgSQL.BodyTransfer
import SQLean.PLpgSQL.BodyDefect
import SQLean.InitialCatalog.Types

/-! Conditional judgments about a local declaration. Lookup is separate
from checking assignments. A caller may vary the live width or the
predicate without changing the source of the block. -/
namespace SQLean.PLpgSQL.LocalEntry
open Advanced BodyTransfer
open Lean (Json toJson)

/-- Positions in the trace count writes starting with one. A failed
assignment suppresses every later operation in this block. -/
def failure (accepts : Nat → Bool) : List Nat → Option Nat
  | [] => none
  | x::xs => if accepts x then (failure accepts xs).map (· + 1) else some 1

theorem passes (ok : Nat → Bool) (xs : List Nat) :
    failure ok xs = none ↔ ∀ x ∈ xs, ok x = true := by
  induction xs with
  | nil => simp [failure]
  | cons x xs ih => cases h : ok x <;> simp [failure,h,ih]

theorem first (ok : Nat → Bool) (xs : List Nat) (v : Nat) (ys : List Nat)
    (allowed : ∀ x ∈ xs, ok x = true) (bad : ok v = false) :
    failure ok (xs ++ v :: ys) = some (xs.length + 1) := by
  induction xs with
  | nil => simp [failure,bad]
  | cons x xs ih =>
    have pass : ok x = true := allowed x (by simp)
    have rest := ih (fun a mem => allowed a (by simp [mem]))
    simp [failure,pass,rest]

/-- The caller specifies the number of live integer attributes. In
permissive mode integer fields accept padding with NULL or truncation.
Strict assignment stops at the first unequal width. -/
def into (strict : Bool) (width : Nat) (xs : List Nat) :=
  failure (fun w => !strict || w == width) xs

theorem permissive (width : Nat) (xs : List Nat) :
    into false width xs = none := (passes _ _).mpr (by simp)

theorem strict (width : Nat) (xs : List Nat) :
    into true width xs = none ↔ ∀ w ∈ xs, w = width := by simp [into,passes]

/-- The row type and number of live attributes are independent of the
expressions. With two unequal input widths every strict descriptor fails. -/
theorem incompatible (a b width : Nat) (neq : a ≠ b) :
    into true width [a,b] ≠ none := by
  intro ok
  have h := (strict _ _).mp ok
  exact neq ((h a (by simp)).trans (h b (by simp)).symm)

structure Inline (p : PLProgram) where
  body : InlineProof p
  missing : InitialCatalog.hasType? none body.target = some false

def inline? (p : PLProgram) : Option (Inline p) := do
  let b ← inlineProof? p
  if m : InitialCatalog.hasType? none b.target = some false then return ⟨b,m⟩
  none

/-- A numeric array write may round or reject through a domain typmod.
Reading the written cell preserves that exact outcome. For an ordered
pair only the second cell changes. -/
inductive Local (r : Routine) where
  | numeric (d : DomainProof r) (shape : d.plan = .numericCell)
      (missing : InitialCatalog.hasType? none d.target = some false)
  | ordered (d : DomainProof r) (shape : d.plan = .orderedCell)
      (missing : InitialCatalog.hasType? none d.target = some false)
  | mismatch (d : PairProof r) (refusal : d.plan.run = .error "22P02")
      (missing : InitialCatalog.hasType? none d.target = some false)

def local? (r : Routine) : Option (Local r) := do
  if let some d := domainProof? r then
    if m : InitialCatalog.hasType? none d.target = some false then
      match shape : d.plan with
      | .numericCell => return .numeric d shape m
      | .orderedCell => return .ordered d shape m
      | _ => none
  let d ← pairProof? r
  if m : InitialCatalog.hasType? none d.target = some false then
    match state : d.plan.run with
    | .error "22P02" => return .mismatch d state m
    | _ => none
  none

theorem mismatchOnly {r} (d : PairProof r) (refusal : d.plan.run = .error "22P02")
    {result} (h : PairResult d.plan result) : result = .error "22P02" :=
  (d.unique result h).trans refusal

private def present (kind stage : String) (fields : List (String × Json))
    (obligations : List String) : Json :=
  Json.mkObj ([("kind",toJson kind),("stage",toJson stage),("invocation","unresolved"),
    ("conditions",toJson ["Stock PostgreSQL 16.15 PL/pgSQL, unshadowed operators and no interfering hooks.",
      "An entry judgment requires successful compilation and sufficient privileges and resources in the indicated environment."]),
    ("obligations",toJson obligations)] ++ fields)

private def needs (stage : String) (target : Name) (fields : List (String × Json)) (rule : String) :=
  present "local-entry" stage (("missingType",toJson target) :: fields)
    ["Resolve the missing local type before executing the first statement.",rule]

def Inline.report {p} (d : Inline p) : Json :=
  let emit := needs "inline-entry" d.body.target
  match d.body.plan with
  | .into xs => emit [("selectWidths",toJson xs),("error",toJson "42804")]
      "Supply a live integer descriptor and strict_multi_assignment mode. Strict mode fails at the first unequal width. Default mode permits truncation or NULL padding."
  | .positive arr xs =>
    emit [("baseOid",toJson (if arr then 1007 else 23)),("checks",toJson xs),
      ("failedWrite",toJson (failure (· != 0) xs)),("error",toJson "23514")]
      "Use a nullable domain over the indicated base without a default. The only check requires a positive integer or a positive first element."
  | .hstore key value =>
    emit [("key",toJson key),("value",toJson value)]
      "The visible hstore type and its stock subscript handler support assignment into an initially NULL value, followed by lookup at the same key."

def Local.report {r} : Local r → Json
  | .numeric d .. => needs "on-entry" d.target [("baseOid",toJson 1231),("index",toJson 1)]
      "Use a nullable numeric array domain without a default. Supply the typmod coercion and domain checks. Read the first cell only after a successful write."
  | .ordered d .. => needs "on-entry" d.target [("baseOid",toJson 1007),("index",toJson 2),("error",toJson "23514")]
      "Use the integer array domain checking VALUE[1] < VALUE[2]. With initial cells 1 and 2, the replacement must exceed one or be NULL."
  | .mismatch d .. => needs "on-entry" d.target [("error",toJson "22P02")]
      "Use a two-field row accepting the integer and string assignment. Conversion of the returned composite text to int4 fails."

def report? (stmt : Advanced.Statement) : Option Json := do
  match stmt with
  | .doBlock p => return (← inline? p).report
  | .routine r =>
    guard (r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty && r.properties.isEmpty)
    if let some v := local? r then return v.report
    let .plpgsql p := r.body | none
    let w ← BodyDefect.certify r.arguments r.result p
    match w.issue with
    | .unboundCursor =>
      return present "cursor-binding" "compilation" [("error",toJson w.issue.state)]
        ["Enter compilation with the scalar refcursor local. An unbound cursor cannot supply the query of a cursor FOR loop."]
    | .triggerEnd =>
      return present "trigger-end" "on-entry" [("error",toJson w.issue.state)]
        ["Supply the creation namespace and invoke as a data trigger. Reaching the end without RETURN is an error."]
    | _ => none
  | _ => none

end SQLean.PLpgSQL.LocalEntry
