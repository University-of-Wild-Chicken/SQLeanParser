import SQLean.PostgresGrammar.TypedModes.TypeRequirements

/-! Conditional type lookup for a table list with no type inventory.
Use the supplied-catalog relation on an explicit snapshot. The caller
can specialize the original plan again with a different search path. -/
namespace SQLean.PostgresGrammar.TypedModes.StandaloneTypes
open Advanced

def namespaces := ["pg_catalog", "public", "information_schema", "pg_toast"]

def stock : NominalContract.Snapshot where
  database := some "postgres"
  searchPath := ["pg_catalog", "public"]
  closedNamespaces := namespaces
  enums := []
  relations := []

def environment : Context where
  catalog := some []
  typeCatalog := some stock
  typeNamespaces := some namespaces

def conditions := [
  "The database is postgres with the PostgreSQL 16.15 bootstrap namespaces and types. The effective type path is pg_catalog, public.",
  "The role has schema USAGE. No user types, temporary objects, extra namespaces, extensions or session changes affect lookup."]

structure Certificate (t : RoutineTargetType) where
  plan : TypeRequirements.Plan
  extracted : TypeRequirements.extract t = some plan
  result : SuppliedTypes.Result
  resolved : plan.resolve stock (some namespaces) = some result

theorem Certificate.sound {t} (c : Certificate t) :
    SuppliedTypes.Resolution environment t c.result := by
  apply TypeRequirements.resolved c.extracted (s := stock) rfl rfl rfl
  · decide
  · decide
  · exact c.resolved

/-- The conditional answer specializes the very same request that is
returned for a partially supplied namespace. -/
theorem Certificate.agrees {t} (c : Certificate t) {s : NominalContract.Snapshot}
    {ns : Option (List Name)} (path : c.plan.resolve s ns = c.plan.resolve stock (some namespaces)) :
    SuppliedTypes.lookup s ns t = some c.result :=
  (TypeRequirements.specializes c.extracted s ns).symm.trans (path.trans c.resolved)

def check? (t : RoutineTargetType) : Option (Certificate t) := do
  let ⟨p,h⟩ ← (TypeRequirements.extract t).attach
  let ⟨result,hr⟩ ← (p.resolve stock (some namespaces)).attach
  return ⟨p,h,result,hr⟩

end SQLean.PostgresGrammar.TypedModes.StandaloneTypes
