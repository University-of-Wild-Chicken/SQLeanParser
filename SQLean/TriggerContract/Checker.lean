import SQLean.StoredPredicate
import SQLean.TriggerContract.Spec
import SQLean.ConversionContract.Json
import SQLean.SelectContract.Checker
namespace SQLean.TriggerContract
open Advanced SelectContract
open Lean (Json FromJson ToJson fromJson? toJson)

deriving instance FromJson, ToJson for Target
deriving instance FromJson, ToJson for Existing
deriving instance FromJson, ToJson for State
deriving instance ToJson for Descriptor

def decode (source : String) : Except String (Option State) := do
  let some j := (← (← Json.parse source).getObj?).get? "triggerState" | return none
  let s ← fromJson? j
  unless toJson (s : State) == j do throw "Unexpected trigger catalog fields"
  return some s

private def fail : Error → Failure
  | .syntax => invalid "postgresql.42601" "Conflicting trigger events or attributes"
  | .privilege => invalid "postgresql.42501" "Insufficient trigger or function privilege"
  | .feature => invalid "postgresql.0A000" "Unsupported PostgreSQL trigger definition"
  | .kind => invalid "postgresql.42809" "Relation kind disallows this trigger"
  | .definition => invalid "postgresql.42P17" "Invalid timing, transition variable or trigger handler"
  | .unknownFunction => invalid "postgresql.42883" "No zero-argument trigger function with this name"
  | .duplicate => invalid "postgresql.42710" "A trigger of this name already exists"
  | .column => invalid "postgresql.42703" "Unknown trigger column"
  | .duplicateColumn => invalid "postgresql.42701" "Repeated trigger column"
  | .args => invalid "postgresql.54023" "Too many trigger arguments"
  | .outside => unsupported "trigger.scope" "Additional lookup, partition, or dependency rules are required"

private def predicate (p : Profile) (c : TriggerDefinition) (t : Target) (cols : List OutputColumn) (fuel : Nat) :
    (w : Option TriggerWhen) → Except Failure (PLift (WhenValid p c t cols w))
  | none => pure ⟨.absent⟩
  | some (.rowNull old _) => do
    if h : wholeRowAllowed c t old = true then return ⟨.rowNull h⟩ else throw (fail .definition)
  | some (.compareRows _ _) => do
    if h : wholeRowsAllowed c t = true then return ⟨.rows h⟩ else throw (fail .definition)
  | some (.expression e) => do
    -- As an EXPR_KIND_TRIGGER_WHEN sublink this is rejected before
    -- transformation of the test operand, including a misplaced DEFAULT.
    if e matches .pgScalar (.quantifiedOperator _ _ true) [_,.scalarQuery _] then
      throw (invalid "postgresql.0A000" "A trigger WHEN condition cannot contain a subquery")
    let full ← match checkPredicateCore NoSubqueries [] noSubqueryChecker fuel p [] (qualifiedRows cols) (some e) with
      | .error (.invalid d) =>
        if d.code == "postgresql.42601" && (StoredPredicate.refute e).isSome then throw (.invalid d)
        if d.code == "predicate_type" && (e matches .decimal _) then throw (invalid "postgresql.42804" d.message)
        if d.code == "column_binding" && (e matches .unary _ (.column none _ none)) then
          throw (invalid "postgresql.42703" d.message)
        throw (unsupported "trigger.when" "Additional trigger expression or system-column binding rules are required")
      | other => other
    let allowed ← match checkPredicateCore NoSubqueries [] noSubqueryChecker fuel p [] (permittedRows c t cols) (some e) with
      | .error (.invalid _) => throw (fail .definition)
      | .error (.unsupported d) =>
        if d.code == "whole_row_function" then throw (fail .definition) else throw (.unsupported d)
      | other => other
    if h : full.val = [] then
      if h' : allowed.val = [] then return ⟨.expression (h ▸ full.property) (h' ▸ allowed.property)⟩
    throw (unsupported "trigger.parameters" "Stored trigger conditions require closed expressions")

def check (p : Profile) (ts : Catalog) (state : Option State) (c : TriggerDefinition) (fuel : Nat)
    (namespaceState : Option TableNamespace.State := none) :
    Except Failure (Certificate p ts state c) := do
  if fuel == 0 then throw exhausted
  let ⟨ha⟩ ← (show Except Failure (PLift (syntactic c = .ok ())) from
    match syntactic c with
    | .error e => .error (fail e)
    | .ok () => .ok ⟨rfl⟩)
  if let some ns := namespaceState then
    unless TableNamespace.wellFormed ns && TableNamespace.compatible ns ts do
      throw (invalid "trigger.catalog" "Inconsistent relation namespace")
    if c.relation.database.isNone && StoredPredicate.absent ns c.relation.schema c.relation.name then
      if state.any fun s => s.searchPath != ns.searchPath ||
          s.targets.any fun t => t.name == c.relation.name && ns.searchPath.contains t.schema then
        throw (invalid "trigger.catalog" "Target metadata disagrees with the relation namespace")
      throw (invalid "postgresql.42P01" "Trigger target relation is absent")
  match hs : state with
  | none =>
    if let some (.expression e) := c.condition then
      if (StoredPredicate.refute e).isSome then
        throw (invalid "trigger.default" "DEFAULT cannot occur in this WHEN predicate. The first SQLSTATE depends on the trigger target")
    throw (unsupported "trigger.catalog" "Supply the trigger target, procedure and privilege inventory")
  | some s =>
    if wf : legal ts s = true then
      let ⟨env⟩ ← checkEnvironment p ts []
      match ht : targets s c with
      | .error e => throw (fail e)
      | .ok (t,ref) =>
        let src ← checkSource fuel p ts [] [] (some (.table t.name none [] (some t.schema)))
        let ⟨w⟩ ← predicate p c t src.scope.output fuel c.condition
        match hi : install s c t ref with
        | .error e => throw (fail e)
        | .ok d =>
          if z : src.uses = [] then
            return ⟨s,t,ref,src.scope,d,hs,⟨env.wellFormed,env.supported,env.collations⟩,wf,ha,ht,z ▸ src.valid,w,hi⟩
          else throw (unsupported "trigger.parameters" "A trigger has no external parameter slots")
    else throw (invalid "trigger.catalog" "Inconsistent trigger relation and function inventory")

end SQLean.TriggerContract
