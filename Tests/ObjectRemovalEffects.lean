import SQLean.AdvancedParser
import SQLean.StatementContract
import SQLean.ClosedDrop.Checker

namespace SQLean.Tests.ObjectRemovalEffects
open Advanced ObjectDropContract

/-- The target addresses recorded by the lookup are deleted even if a
command repeats names and the dependency closure deduplicates them. -/
example (run : Effect.Execution s cmd out) (hit : a ∈ out.targets.reduceOption) :
    a ∈ out.removed ∧ a ∉ s.graph.pinned := by
  have live : out.targets.reduceOption ≠ [] := List.ne_nil_of_mem hit
  have limits := (run.deleted live).1
  have removed := limits.targets hit
  exact ⟨removed,limits.unpinned a removed⟩

example (run : Effect.Execution s cmd out) (required : cmd.ifExists = false) :
    out.removed ≠ [] := by
  intro empty
  have guarded := run.skip_requires_guard empty
  simp [required] at guarded

example (proof : Effect.Checked cmd) : ∃ s, legal s = true ∧ ¬ Nonempty (Certificate (some s) cmd) :=
  proof.plan.canFail

private def decision (sql : String) (ctx : StatementContract.Context := {}) (fuel := 1024) : String := Id.run do
  let .ok (.objectRemoval cmd) := Advanced.parse sql | return "parse"
  match StatementContract.check ctx (.objectRemoval cmd) fuel with
  | .ok _ => return "valid"
  | .error (.unsupported d) | .error (.invalid d) => return d.code
  | .error (.inconclusive _) => return "exhausted"

private def closed : NominalContract.Snapshot :=
  {searchPath := ["pg_catalog","public"], closedNamespaces := ["pg_catalog","public"],
   relations := [], enums := []}

#guard decision "DROP SCHEMA scratch, scratch CASCADE" == "valid"
#guard decision "DROP COLLATION app.casefold, casefold" == "valid"
#guard decision "DROP DOMAIN IF EXISTS public.price" == "valid"
#guard decision "DROP TYPE newtype" {} 0 == "exhausted"
#guard decision "DROP TYPE newtype" {typeCatalog := some closed} == "postgresql.42704"
#guard decision "DROP TYPE IF EXISTS newtype, newtype" {typeCatalog := some closed} == "valid"
#guard decision "DROP TYPE newtype" {typeCatalog := some {closed with
  otherTypes := [⟨"public","newtype"⟩]}} == "object_drop.catalog"
#guard decision "DROP TYPE IF EXISTS newtype" {typeCatalog := some {closed with
  closedNamespaces := ["pg_catalog"]}} == "object_drop.catalog"
#guard decision "DROP TYPE newtype[]" == "object_drop.impossible"
#guard decision "DROP TYPE int" == "object_drop.catalog"
#guard decision "DROP EXTENSION plpgsql" == "object_drop.catalog"
#guard decision "DROP LANGUAGE sql" == "object_drop.catalog"
#guard decision "DROP STATISTICS pg_temp.item" == "object_drop.catalog"
#guard decision "DROP ACCESS METHOD heap" == "object_drop.catalog"
#guard decision "DROP COLLATION \"C\"" == "object_drop.catalog"
#guard decision "DROP TEXT SEARCH DICTIONARY english_stem" == "object_drop.catalog"
#guard decision "DROP INDEX CONCURRENTLY x CASCADE" == "object_drop.impossible"

private def guarded (sql : String) : Bool := Id.run do
  let .ok (.objectRemoval cmd) := Advanced.parse sql | return false
  return (ClosedDrop.qualified? "{\"tables\":[]}" cmd).isSome

#guard guarded "DROP TABLE IF EXISTS s.t, u, s.t CASCADE"
#guard guarded "DROP POLICY IF EXISTS p ON private.t"
#guard !guarded "DROP POLICY p ON private.t"
#guard !guarded "DROP TABLE IF EXISTS s.pg_class"
#guard !guarded "DROP INDEX CONCURRENTLY IF EXISTS s.i"

end SQLean.Tests.ObjectRemovalEffects
