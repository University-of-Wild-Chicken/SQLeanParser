import SQLean.TriggerContract.Checker

/-! Structural exclusions follow from the ordinary target resolver, installation
rules and WHEN typing derivations. No particular table or handler is assumed. -/
namespace SQLean.TriggerContract.Prerequisites
open Advanced SelectContract
open Lean (Json toJson)

inductive Defect where
  | timing | transition | repeatedColumn | numericPredicate | statementColumn
  deriving BEq, DecidableEq, Repr

def Defect.tag : Defect → String
  | .timing => "timing"
  | .transition => "transition"
  | .repeatedColumn => "repeated_column"
  | .numericPredicate => "numeric_predicate"
  | .statementColumn => "statement_column"

def Defect.message : Defect → String
  | .timing => "The trigger timing, row level and event restrictions conflict"
  | .transition => "The transition tables conflict with the trigger timing, event or aliases"
  | .repeatedColumn => "Repeated UPDATE OF names cannot identify distinct attributes"
  | .numericPredicate => "A decimal literal cannot serve as a Boolean WHEN predicate"
  | .statementColumn => "A statement trigger does not bind an input row in WHEN"

private theorem decimal {p raw scope uses} :
    ¬ PredicateValidCore NoSubqueries p [] [] scope (some (.decimal raw)) uses := by
  intro h
  cases h with
  | booleanInput _ _ literal _ => cases literal
  | present typed _ valid =>
    cases typed with
    | decimal _ => contradiction
    | foldedInteger folded => simp [rawIntegerValue] at folded

private theorem absentColumn {n ty uses} :
    ¬ ExprValidCore NoSubqueries [] [] Scope.empty (.column none n none) ty uses := by
  intro h
  cases h with
  | column resolved => cases resolved
  | wholeRow binding => cases binding
  | foldedInteger folded => simp [rawIntegerValue] at folded

private theorem absentNegated {n p uses} :
    ¬ PredicateValidCore NoSubqueries p [] [] Scope.empty
      (some (.unary .not (.column none n none))) uses := by
  intro h
  cases h with
  | booleanInput typed _ _ _ | present typed _ _ =>
    cases typed with
    | unary column _ => exact absentColumn column
    | foldedInteger folded => simp [rawIntegerValue] at folded

def predicateIssue (row : Bool) : Option TriggerWhen → Option Defect
  | some (.expression (.decimal _)) => some .numericPredicate
  | some (.expression (.unary .not (.column none _ none))) =>
    if row then none else some .statementColumn
  | _ => none

private theorem whenChecked {p c t cols w} (h : WhenValid p c t cols w) :
    predicateIssue c.rowLevel w = none := by
  cases h with
  | expression full allowed =>
    unfold predicateIssue
    split
    · rename_i eq
      simp at eq
      subst_vars
      exact (decimal full).elim
    · rename_i eq
      simp at eq
      subst_vars
      split
      · rfl
      · rename_i absent
        have empty : permittedRows c t cols = Scope.empty := by
          simp [permittedRows,absent]
          rfl
        rw [empty] at allowed
        exact (absentNegated allowed).elim
    · rfl
  | _ => rfl

def defect (c : TriggerDefinition) : Option Defect :=
  if incompatibleTiming c then some .timing
  else if c.transitions.any (badTransition c) || !uniqueTransitions c then some .transition
  else if (columnNames c).Nodup then predicateIssue c.rowLevel c.condition
  else some .repeatedColumn

theorem necessary {p ts s c} (cert : Certificate p ts s c) : defect c = none := by
  obtain ⟨timing,aliases,unique⟩ := targetRules cert.checkedTargets
  simp [defect,timing,aliases,unique,distinctColumns cert.installed,whenChecked cert.predicate]

theorem noCertificate {c why} (blocked : defect c = some why) (p ts s) :
    ¬ Nonempty (Certificate p ts s c) := by
  rintro ⟨cert⟩
  rw [necessary cert] at blocked
  contradiction

structure Exclusion (c : TriggerDefinition) where
  why : Defect
  identified : defect c = some why
  impossible : ∀ p ts s, ¬ Nonempty (Certificate p ts s c)

def exclude? (c : TriggerDefinition) : Option (Exclusion c) :=
  match h : defect c with
  | some why => some ⟨why,h,noCertificate h⟩
  | none => none

def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return (obj.get? "tables").any (·.getArr?.isOk) &&
    obj.toList.all (fun (k,v) => k == "tables" || (k == "rawModeVariables" && v == Json.arr #[]))

def conditions := [
  "PostgreSQL 16.15 ordinary trigger registration under stock expression typing. Earlier relation, privilege or handler lookup errors may select the first SQLSTATE. Handler invocation is separate."]

private def path (r : ConstraintRef) := r.database.toList ++ r.schema.toList ++ [r.name]

def report (c : TriggerDefinition) : Json :=
  let timing := match c.timing with | .before => "before" | .after => "after" | .insteadOf => "insteadOf"
  let events := c.events.map fun e => match e with
    | .insert => "insert" | .delete => "delete" | .update _ => "update" | .truncate => "truncate"
  let required := ["triggerState","trigger-privilege","zero-input-trigger-handler","execute-privilege",
      if c.replace then "replaceable-identity" else "fresh-identity"] ++
    (if c.fromRelation.isSome then ["referenced-trigger-privilege"] else []) ++
    (if c.condition.isSome then ["boolean-when-scope"] else []) ++
    (if !(columnNames c).isEmpty then ["physical-attribute-numbers"] else []) ++
    (if c.constraint then ["constraint-name"] else [])
  Json.mkObj [("kind","trigger-prerequisites"),("name",toJson c.name),("relation",toJson (path c.relation)),
    ("handler",toJson (path c.function)),("fromRelation",toJson (c.fromRelation.map path)),
    ("rowLevel",toJson c.rowLevel),("timing",toJson timing),("events",toJson events),
    ("updateColumns",toJson (columnNames c)),("handlerArguments",toJson c.arguments),
    ("transitionNames",toJson (c.transitions.map (·.name))),("obligations",toJson required),
    ("obstruction",toJson ((defect c).map Defect.tag)),("conditions",toJson conditions)]

end SQLean.TriggerContract.Prerequisites
