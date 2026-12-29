import SQLean.InitialCatalog.StandaloneUtility
import SQLean.InitialCatalog.Objects
import SQLean.InitialCatalog.Procedure

/-!
Closed stock-object decisions for a deferred command. An explicit empty
table inventory does not assert stock ownership, dependencies, handlers or
privileges. Each successful projection below describes a single command
under separately reported prerequisites, never the next command's catalog.
-/
namespace SQLean.InitialCatalog.StandaloneObjects
open Advanced
open Lean (Json toJson)

/-- Keep the original error family. In particular, a plain DROP FUNCTION
may have stopped at the call environment before obtaining a removal plan. -/
private def reason? : Advanced.Statement → Option String
  | .objectRemoval c =>
    if c.targets matches .named .conversion _ | .named .tsDictionary _ |
        .named .collation _ | .extensions _ | .relations .table .. | .relations .index .. then
      some "object_drop.catalog"
    else none
  | .objectOwner _ => some "object_owner.catalog"
  | .routineRemoval _ => some "routine_drop.catalog"
  | .dropRoutine _ | .procedureCall _ => some "call_environment"
  | .commentOn cmd => if cmd.kind matches .tablespace | .database then some "comment.catalog" else none
  | .conversionDDL (.createCast ..) => some "conversion.catalog"
  | .conversionDDL (.dropTransform true _ lang _) =>
    if ["internal","c","plpgsql","sql"].contains lang then some "conversion.catalog" else none
  | .eventTrigger _ => some "event_trigger.catalog"
  | .handlerDDL (.conversion ..) | .handlerDDL (.language ..) => some "handler.catalog"
  | .statistics (.create ..) | .statistics (.createSources ..) => some "statistics.catalog"
  | _ => none

def relevant (stmt : Advanced.Statement) : Bool := (reason? stmt).isSome

deriving instance DecidableEq for Objects.Grant

/-- An owner no-op leaves both sides of each ACL item unchanged. A type
transfer must address a distinct companion array and a different owner. -/
def consistent : Objects.Change → Bool
  | .owner _ a b old new => a != b || decide (old = new)
  | .typeOwner t arr a b => t.oid != arr.oid && a != b
  | .dropExtension _ _ members => !members.isEmpty
  | .addMember .. => false
  | _ => true

theorem owner_noop {c : Objects.Change} (ok : consistent c = true)
    (same : c.unchanged = true) :
    ∃ addr owner grants, c = .owner addr owner owner grants grants := by
  obtain ⟨addr,owner,a,b,rfl⟩ := Objects.unchanged_owner same
  have eq : a = b := by simpa [consistent] using ok
  exact ⟨addr,owner,a,by rw [eq]⟩

inductive Evidence : Advanced.Statement → Type where
  | change (stmt : Advanced.Statement) (c : Objects.Change)
      (initial : Objects.change stmt = some c) (coherent : consistent c = true) : Evidence stmt
  | description (stmt : Advanced.Statement) (c : Descriptions.Change)
      (initial : Descriptions.evaluate stmt = some (.ok c)) : Evidence stmt
  | row (stmt : Advanced.Statement) (r : Objects.Row)
      (accepted : Objects.evaluate stmt = some (.ok r)) : Evidence stmt
  | blocked (stmt : Advanced.Statement) (code : String)
      (refuted : Objects.evaluate stmt = some (.error code))
      (excluded : ∀ r, Objects.evaluate stmt ≠ some (.ok r)) : Evidence stmt
  | protectedRelation (stmt : Advanced.Statement) (code : String)
      (refuted : Administration.evaluate stmt = some (.error code))
      (excluded : ∀ r, Administration.evaluate stmt ≠ some (.ok r)) : Evidence stmt
  | namespace (stmt : Advanced.Statement) (detail : String)
      (failure : decideStatement stmt = some (.rejected "3F000" detail))
      (notSkipped : ¬ ∃ after, Unchanged stmt [] after) : Evidence stmt
  | inferred (cmd : ProcedureCall) (error : Procedure.Rejection cmd)
      (usesParameter : (error matches .inferredParameter ..) = true)
      (state : Procedure.issue cmd = some "42883") : Evidence (.procedureCall cmd)

private def derive (stmt : Advanced.Statement) : Option (Evidence stmt) :=
  match stmt with
  | .procedureCall cmd => do
    let (_,proof) ← Procedure.refute? cmd
    if used : (proof matches .inferredParameter ..) then
      if h : Procedure.issue cmd = some "42883" then return .inferred cmd proof used h
    none
  | other => do
    if let some (.accept c initial) := Definitions.decide? (Descriptions.evaluate other) then
      return .description other c initial
    if let some ⟨c,initial⟩ := Objects.change? other then
      -- The existing language no-op already has its own lookup receipt.
      if let .objectOwner cmd := other then
        if cmd.target matches .named .language _ then guard (!c.unchanged)
      if ok : consistent c then return .change other c initial ok
      none
    if let some prior := analyze other then
      let .rejected "3F000" detail failed := prior | none
      guard (other matches .dropRoutine _)
      return .namespace other detail failed (rejected_not_unchanged failed)
    if let some decision := Definitions.decide? (Objects.evaluate other) then
      match decision with
      | .accept row accepted =>
        guard (other matches .handlerDDL (.conversion ..) | .conversionDDL (.dropTransform ..))
        return .row other row accepted
      | .reject code failed =>
        -- Existing missing-function answers have a different receipt.
        if other matches .dropRoutine _ then guard (code == "2BP01" || code == "42725")
        if other matches .conversionDDL (.createCast ..) then none
        return .blocked other code failed (Definitions.rejection_excludes_row failed)
    guard (other matches .objectRemoval _)
    let .reject code failed ← Definitions.decide? (Administration.evaluate other) | none
    return .protectedRelation other code failed (Definitions.rejection_excludes_row failed)

structure Certificate (schema reason : String) (stmt : Advanced.Statement) where
  compact : StandaloneUtility.accepts schema = true
  pending : reason? stmt = some reason
  evidence : Evidence stmt
  selected : derive stmt = some evidence

def check? (schema reason : String) (stmt : Advanced.Statement) : Option (Certificate schema reason stmt) := do
  if pending : reason? stmt = some reason then
    if compact : StandaloneUtility.accepts schema then
      match h : derive stmt with
      | some e => return ⟨compact,pending,e,h⟩
      | none => none
  none

variable {schema reason : String} {stmt : Advanced.Statement}

/-- Both the deferred family and the effect are fixed by the statement
for every admissible spelling of the empty inventory. -/
theorem Certificate.unique {other prior}
    (a : Certificate schema reason stmt) (b : Certificate other prior stmt) :
    reason = prior ∧ a.evidence = b.evidence :=
  ⟨Option.some.inj (a.pending.symm.trans b.pending),
   Option.some.inj (a.selected.symm.trans b.selected)⟩

def Certificate.issue (c : Certificate schema reason stmt) : Option String :=
  match c.evidence with
  | .blocked _ code .. | .protectedRelation _ code .. => some code
  | .namespace .. => some "3F000"
  | .inferred .. => some "42883"
  | _ => none

def Certificate.unchanged (c : Certificate schema reason stmt) : Bool :=
  match c.evidence with
  | .change _ delta .. => delta.unchanged
  | .description _ delta .. => delta.before == delta.after
  | .row _ r _ => r.skipped
  | _ => false

def Certificate.conditions (c : Certificate schema reason stmt) : List String :=
  match c.evidence with
  | .change .. => Objects.changeConditions
  | .description .. => Descriptions.conditionsFor stmt
  | .protectedRelation .. => Administration.conditionsFor stmt ++ [
      "Each DROP runs at top level outside a transaction block. Unqualified names use the default search path. The stock information_schema views are present."]
  | .inferred .. => [
      "Extended PostgreSQL 16.15 Parse with no supplied parameter OIDs. The explicit cast infers integer for $1. The default search path contains only stock routines and types, and public is empty. No CALL is executed."]
  | .row .. | .blocked .. | .namespace .. => Objects.conditionsFor stmt ++
    match stmt with
    | .statistics _ => ["allow_system_table_mods is off."]
    | .conversionDDL (.dropTransform ..) => ["The stock procedural languages have no registered transforms."]
    | _ => []

def Certificate.rule (c : Certificate schema reason stmt) : String :=
  match c.evidence with
  | .change _ delta .. => match delta with
    | .owner .. => "owner"
    | .typeOwner .. => "type-and-array-owner"
    | .dropCollation .. => "drop-collation"
    | .dropExtension .. => "drop-extension"
    | .cast .. => "cast"
    | .addMember .. => "member"
  | .description .. => "shared-comment"
  | .row _ r _ => if r.skipped then "skipped" else "registration"
  | .blocked .. => "object-lookup"
  | .protectedRelation .. => "relation-lookup"
  | .namespace .. => "namespace"
  | .inferred .. => "inferred-call"

def Certificate.json [Lean.ToJson Objects.Change] [Lean.ToJson Descriptions.Change]
    [Lean.ToJson Objects.Row] (c : Certificate schema reason stmt) : Json :=
  let effect : List (String × Json) := match c.evidence with
    | .change _ delta .. => [("effectKey","outputInitialChange"),("effect",toJson delta)]
    | .description _ delta .. => [("effectKey","outputInitialDescription"),("effect",toJson delta)]
    | .row _ row _ => [("effectKey","outputInitialObject"),("effect",toJson row)]
    | .inferred .. => [("parameterOids",toJson [23])]
    | _ => []
  Json.mkObj ([("rule",toJson c.rule),("sqlstate",toJson c.issue)] ++ effect)

end SQLean.InitialCatalog.StandaloneObjects
