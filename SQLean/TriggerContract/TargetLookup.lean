import SQLean.TriggerContract.Prerequisites
import SQLean.ClosedAlter.Checker

/-! A registration needs both its firing relation and, for a constraint
trigger with FROM, a second relation. A compact inventory can rule out
either lookup without resolving the handler or choosing an error order. -/
namespace SQLean.TriggerContract.TargetLookup
open Advanced SelectContract
open Lean (Json toJson)

def Covers (tables : Catalog) (s : State) (r : ConstraintRef) : Prop :=
  ClosedAlter.Covers tables InitialCatalog.relationNames s.targets Target.schema Target.name
    (ClosedAlter.path r.schema s.searchPath)

structure Refutation (source : String) (cmd : TriggerDefinition) where
  relation : ConstraintRef
  required : RequiredTarget cmd relation
  lookup : ClosedAlter.Lookup source relation.name
  direct : ∀ p state, ¬ Nonempty (Certificate p lookup.tables state cmd)
  projected : ∀ p ts s, Covers lookup.tables s relation →
    ¬ Nonempty (Certificate p ts (some s) cmd)

/-- Rule out every completion of the catalog with the same closed
projection of names in the searched schemas. -/
theorem noRegistration {p ts s c r tables} (need : RequiredTarget c r)
    (missing : ClosedAlter.Absent tables InitialCatalog.relationNames r.name)
    (complete : Covers tables s r) : ¬ Nonempty (Certificate p ts (some s) c) := by
  rintro ⟨cert⟩
  have eq := Option.some.inj cert.supplied
  rw [eq] at complete
  obtain ⟨target,mem,named,visible⟩ := requiredTarget cert.checkedTargets need
  exact missing.excludes (named ▸ complete target mem visible)

private def check? (source : String) {cmd : TriggerDefinition} (r : ConstraintRef)
    (need : RequiredTarget cmd r) : Option (Refutation source cmd) := do
  let lookup ← ClosedAlter.lookup? source r.schema r.name
  return ⟨r,need,lookup,by
    rintro p state ⟨cert⟩
    obtain ⟨t,mem,named⟩ := cert.requiredTable need
    exact lookup.absent.excludes (.inr ⟨t,mem,.inl named⟩),
    fun _ _ _ complete => noRegistration need lookup.absent complete⟩

def exclude? (source : String) (cmd : TriggerDefinition) : Option (Refutation source cmd) := do
  guard (cmd.relation.database.isNone && cmd.fromRelation.all (·.database.isNone))
  if let some failure := check? source cmd.relation (RequiredTarget.firing (c := cmd)) then
    return failure
  match h : cmd.fromRelation with
  | none => none
  | some r => check? source r (.referenced h)

def conditions := [
  "The supplied tables, named key indexes and PostgreSQL 16.15 stock relations cover every possible trigger target in the requested schema or on the effective search path, including views, foreign tables and temporary or partitioned relations.",
  "Name resolution is stable without intervening DDL or hooks. Schema access, handler lookup and other checks can affect the first error."]

def Refutation.json {source cmd} (r : Refutation source cmd) : Json :=
  let missing := r.relation.schema.toList ++ [r.relation.name]
  let fields : List (String × Json) := [
    ("resolution",toJson "closed-tables"),("status",toJson "invalid"),("stage",toJson "catalog-check"),
    ("obstruction",toJson "trigger.missing_relation"),("obligations",Json.arr #[]),
    ("missingRelation",toJson missing),("conditions",toJson conditions)]
  fields.foldl (fun j pair => j.setObjVal! pair.1 pair.2) (Prerequisites.report cmd)

end SQLean.TriggerContract.TargetLookup
