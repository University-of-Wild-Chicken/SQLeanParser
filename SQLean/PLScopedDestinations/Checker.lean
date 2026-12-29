import SQLean.PLScopedDestinations.Spec
import SQLean.RoutineContract.Checker
import SQLean.InitialCatalog.Relations

namespace SQLean.PLScopedDestinations
open Advanced SelectContract
open Lean (Json toJson)

def conditions := [
  "Static planning for an ordinary PL/pgSQL function on PostgreSQL 16.15 with variable_conflict=error. The two initialized records keep their own fixed descriptors and the labelled block remains visible.",
  "The supplied table namespace is complete. Ordinary tables, built-in types, casts and operators, default collations, fresh cursor portal names and sufficient privileges are assumed.",
  "Registration, actual row counts, STRICT cardinality, triggers, constraints, data-dependent errors and concurrent changes remain external."]

inductive Decision (p : Profile) (ts : Catalog) (stmt : Advanced.Statement) where
  | proved (proof : Certificate p ts stmt)
  | rejected (plan : Plan) (proof : Refutation p ts stmt plan)

def check? (profile : Profile) (ts : Catalog) (stmt : Advanced.Statement) (fuel := 1024) :
    Option (Decision profile ts stmt) := do
  guard (fuel > 0)
  let ⟨plan,eq⟩ ← (plan? stmt).attach
  guard (decide (CatalogWellFormed ts))
  match visible : plan.bound ts with
  | false =>
    let some n := plan.relation | none
    guard (!InitialCatalog.relationNames.contains n && ts.all (·.name != n))
    return .rejected plan (.missingRelation eq visible)
  | true =>
    if absent : ∃ b ∈ plan.refs, Binding.present plan.scope b = false then
      let probe ← (RoutineContract.check profile ts plan.withFields fuel).toOption
      return .rejected plan (.missingField eq visible absent probe.down)
    if resolved : plan.Resolved then
      let checked ← (RoutineContract.check profile ts plan.projected fuel).toOption
      return .proved ⟨plan,eq,visible,resolved,checked.down⟩
    none

def Decision.issue : Decision p ts stmt → Option Diagnostic
  | .proved _ => none
  | .rejected plan _ =>
    if plan.bound ts then some ⟨"postgresql.42703","The selected record has no such field"⟩
    else some ⟨"postgresql.42P01","The UPDATE target is absent from the table inventory"⟩

def Decision.plan : Decision p ts stmt → Plan
  | .proved c => c.plan
  | .rejected h _ => h

private def bindingJson (s : Scope) (b : Binding) : Json :=
  Json.mkObj [
    ("owner",toJson (if b.slot.owner == .inner then "inner" else "outer")),
    ("name",toJson ((s.frame b.slot.owner).base b.slot.field)),
    ("field",toJson b.slot.field)]

def Decision.json (d : Decision p ts stmt) : Json :=
  let h := d.plan
  Json.mkObj [
    ("block",toJson h.scope.label), ("relation",toJson h.relation),
    ("writes",toJson (h.writes.map (bindingJson h.scope))),
    ("reads",toJson (h.reads.map (bindingJson h.scope)))]

end SQLean.PLScopedDestinations
