import SQLean.SuppliedDefinitionCalls
import SQLean.RulePolicyTarget.Checker
import SQLean.RoutineDropContract.Prerequisites

/-! Negative lookups with a complete, empty public routine registry.
The registry can be projected out of a rule or policy target lookup.
For DROP, retain it and bind all written input types before concluding
that the requested routine does not exist. -/
namespace SQLean.SuppliedTargets
open Advanced SuppliedAbsentCall

structure Context (source : String) where
  snapshot : Snapshot
  supplied : decode? source = some snapshot
  inventory : SuppliedDefinitionCalls.Inventory source snapshot

def context? (source : String) : Option (Context source) := do
  let ⟨s,decoded⟩ ← (decode? source).attach
  guard (DDLContract.isolatedTables s.tables)
  return ⟨s,decoded,(← SuppliedDefinitionCalls.inventory? source s).down⟩

structure Projection (source : String) extends Context source where
  reduced : String
  projected : tablesOnly? source = some reduced

def project? (source : String) : Option (Projection source) := do
  let ctx ← context? source
  let ⟨reduced,projected⟩ ← (tablesOnly? source).attach
  return ⟨ctx,reduced,projected⟩

structure MissingRule (source : String) (cmd : RuleContract.Definition) where
  catalog : Projection source
  inspected : RuleContract.Inspection catalog.reduced cmd
  possible : inspected.possible = true
  absent : RulePolicyTarget.RuleMiss catalog.reduced cmd

def rule? (source : String) (cmd : RuleContract.Definition) : Option (MissingRule source cmd) := do
  let ctx ← project? source
  let i ← RuleContract.inspect? ctx.reduced cmd
  if h : i.possible then return ⟨ctx,i,h,← RulePolicyTarget.rule? ctx.reduced cmd⟩
  none

structure MissingPolicy (source : String) (cmd : PolicyDDL) where
  catalog : Projection source
  inspected : RowPolicyContract.Inspection catalog.reduced cmd
  possible : inspected.admissible = true
  absent : RulePolicyTarget.PolicyMiss catalog.reduced cmd

def policy? (source : String) (cmd : PolicyDDL) : Option (MissingPolicy source cmd) := do
  let ctx ← project? source
  let i ← RowPolicyContract.inspect? ctx.reduced cmd
  if h : i.admissible then return ⟨ctx,i,h,← RulePolicyTarget.policy? ctx.reduced cmd⟩
  none

namespace Removal
open RoutineDropContract.Prerequisites

def conditions := RoutineDropContract.Prerequisites.conditions ++ [
  "Each supplied table denotes a visible public composite type. Unqualified type lookup uses stock pg_catalog before public. No temporary types or other schemas intervene."]

private def input? (tables : Catalog) (a : RoutineTargetArg) : Option DataType := do
  guard (a.name.all RoutineContract.exactIdentifier)
  if let some t := argument a then return t
  guard (a.mode == .input || a.mode == .unspecified)
  let .named t := a.type | none
  guard (!t.setOf && !t.arrayKeyword && t.bounds.isEmpty && t.base.modifiers.isEmpty)
  let _ ← RoutineContract.CompositeArguments.resolveRow? false tables ⟨a.name,t.base,.input⟩
  return t.base

private def bind? (tables : Catalog) (req : RoutineTarget) : Option Target := do
  let n ← match req.path with
    | [n] | ["public",n] => some n
    | _ => none
  guard (req.indirection.isEmpty && RoutineContract.exactIdentifier n)
  let args ← req.arguments
  return ⟨n,some (← args.mapM (input? tables))⟩

/-- Inventory ensures that omitted schema names denote public. Preserve
every argument of each signature, including mixed scalar and row types. -/
def signatures? (tables : Catalog) (cmd : RoutineRemoval) : Option (List Target) := do
  let rows := tables.map fun t => {t with schema := some "public"}
  let ts ← (cmd.first :: cmd.rest).mapM (bind? rows)
  guard (ts.any fun t => t.inputs.any fun xs => xs.any fun x => x.name matches .named ..)
  return ts

structure Resolution (source : String) (cmd : RoutineRemoval) where
  ctx : Context source
  targets : List Target
  bound : signatures? ctx.snapshot.tables cmd = some targets
  ordinary : ∀ t ∈ targets, t.name ∉ InitialCatalog.routineNames

/-- An empty registry rules out even a same-name overload. In particular
this does not rely on treating a composite as a scalar in dropMatches. -/
theorem Resolution.absent (r : Resolution source cmd) (t : Target) (member : t ∈ r.targets) :
    t.name ∉ InitialCatalog.routineNames ∧
    ¬ ∃ f ∈ r.ctx.snapshot.registry.definitions, f.name = t.name := by
  exact ⟨r.ordinary t member, by simp [r.ctx.inventory.empty]⟩

def resolve? (source : String) (cmd : RoutineRemoval) : Option (Resolution source cmd) := do
  let ctx ← context? source
  let ⟨ts,h⟩ ← (signatures? ctx.snapshot.tables cmd).attach
  if names : ∀ t ∈ ts, t.name ∉ InitialCatalog.routineNames then return ⟨ctx,ts,h,names⟩
  none

/-- PostgreSQL checks FUNC_MAX_ARGS at each lookup. With no possible
bindings, an unguarded miss stops at the first target. IF EXISTS visits
the remaining targets, so an oversized later signature can still fail. -/
def overLimit (t : Target) : Bool := t.inputs.any (fun xs => xs.length > 100)

def search (r : Resolution source cmd) : Option Result :=
  let visited := if cmd.ifExists then r.targets else r.targets.take 1
  if visited.any overLimit then some (.reject "54023")
  else lookup r.ctx.snapshot.registry cmd r.targets

structure Transition (r : Resolution source cmd) (hits : List Routine)
    (out : CallContract.Registry) : Prop where
  selected : search r = some (.matched hits)
  deletion : out = after r.ctx.snapshot.registry hits

theorem blocked {r : Resolution source cmd} (miss : search r = some (.reject code)) :
    ∀ hits out, ¬ Transition r hits out := by
  intro hits out ok
  have selected := ok.selected
  rw [miss] at selected
  cases selected

inductive Decision (source : String) (cmd : RoutineRemoval) where
  | missing (r : Resolution source cmd) (unguarded : cmd.ifExists = false)
      (miss : search r = some (.reject "42883"))
      (impossible : ∀ hits out, ¬ Transition r hits out)
  | oversized (r : Resolution source cmd) (limit : search r = some (.reject "54023"))
      (impossible : ∀ hits out, ¬ Transition r hits out)
  | skipped (r : Resolution source cmd) (guarded : cmd.ifExists = true)
      (unchanged : Transition r [] r.ctx.snapshot.registry)

def check? (source : String) (cmd : RoutineRemoval) : Option (Decision source cmd) := do
  let r ← resolve? source cmd
  match h : cmd.ifExists, hit : search r with
  | _, some (.reject "54023") => return .oversized r hit (blocked hit)
  | true, some (.matched []) => return .skipped r h ⟨hit,(unchanged _).symm⟩
  | false, some (.reject "42883") => return .missing r h hit (blocked hit)
  | _, _ => none

end Removal

inductive Outcome where
  | missingRule | missingPolicy | missingRoutine | skippedRoutine | tooManyArguments
  deriving BEq, Repr

inductive Evidence (schema : String) : Advanced.Statement → Type where
  | rule (miss : MissingRule schema cmd) : Evidence schema (.rule cmd)
  | policy (miss : MissingPolicy schema cmd) : Evidence schema (.rowPolicy cmd)
  | written (result : Removal.Decision schema cmd) : Evidence schema (.routineRemoval cmd)
  | legacy (result : Removal.Decision schema cmd.asRemoval) : Evidence schema (.dropRoutine cmd)

def check? (schema : String) : (stmt : Advanced.Statement) → Option (Evidence schema stmt)
  | .rule cmd => (rule? schema cmd).map .rule
  | .rowPolicy cmd => (policy? schema cmd).map .policy
  | .routineRemoval cmd => (Removal.check? schema cmd).map .written
  | .dropRoutine cmd => (Removal.check? schema cmd.asRemoval).map .legacy
  | _ => none

structure Certificate (schema source : String) where
  grammar : PostgresGrammar.Parsed source
  actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none
  statement : Advanced.Statement
  parsed : Advanced.parse source = .ok statement
  evidence : Evidence schema statement

def Evidence.outcome : Evidence schema stmt → Outcome
  | .rule _ => .missingRule
  | .policy _ => .missingPolicy
  | .written (.missing ..) | .legacy (.missing ..) => .missingRoutine
  | .written (.skipped ..) | .legacy (.skipped ..) => .skippedRoutine
  | .written (.oversized ..) | .legacy (.oversized ..) => .tooManyArguments

def Certificate.outcome (c : Certificate schema source) := c.evidence.outcome

def parsePostgreSQL? (schema source : String) : Option (Certificate schema source) := do
  let grammar ← (PostgresGrammar.parse source 1000000).toOption
  if actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none then
    match parsed : Advanced.parse source with
    | .ok stmt => return ⟨grammar,actions,stmt,parsed,← check? schema stmt⟩
    | .error _ => none
  else none

end SQLean.SuppliedTargets
