import SQLean.InitialCatalog.PreparedQueries
import SQLean.InitialCatalog.StandaloneUtility

/-! Analysis of an open query in the compact table profile. A descriptor is
a Parse/Describe result only. In particular, resolving a backend function
does not authorize a call, take an advisory lock or change a session. -/
namespace SQLean.InitialCatalog.DescribeLookup
open Advanced

def profileName := "sqlean-pg16-supplied-describe-v0.1"

def conditions := [
  "PostgreSQL 16.15 in database postgres with bootstrap visibility, pg_catalog then public, empty public schema, no temporary objects or extra extensions beyond plpgsql.",
  "Extended protocol with initially unspecified parameter types. The judgment stops before Bind, planning, permissions at execution and function effects."]

def relevant : Advanced.Statement → Bool
  | .query _ | .withStatement _ | .procedureCall _ => true
  | _ => false

def eligible (reason : String) : Advanced.Statement → Bool
  | .query _ => ["system_catalog_snapshot", "system_view_snapshot", "function_signature",
      "named_function_signature", "backend_arguments", "aggregate_query"].contains reason
  | .withStatement _ => reason == "set_returning_select"
  | .procedureCall _ => reason == "call_environment"
  | _ => false

/-- A named call with constant arguments can fail before there is a
parameter descriptor. Require the first missing routine from the whole
query, including analysis of the argument expressions in source order. -/
private def missing? : Advanced.Statement → Option QueryLookup.Error
  | .query q => do
    guard (!q.recursive && q.ctes.isEmpty && q.locking.isEmpty)
    let .select s := q.body | none
    guard (s.source.isNone && s.distinctOn.isEmpty)
    let [.expression (.namedCall ..) _] := s.items | none
    let some (.noRoutine name) := QueryLookup.refute? q | none
    return .noRoutine name
  | _ => none

inductive Evidence (stmt : Advanced.Statement) where
  | describe (proof : PreparedQueries.Certificate stmt)
  | absent (issue : QueryLookup.Error)
      (noDescriptor : PreparedQueries.check? stmt = none)
      (first : missing? stmt = some issue)

structure Certificate (schema reason : String) (stmt : Advanced.Statement) where
  compact : StandaloneUtility.accepts schema = true
  request : eligible reason stmt = true
  evidence : Evidence stmt

def check? (schema reason : String) (stmt : Advanced.Statement) :
    Option (Certificate schema reason stmt) := do
  if h : StandaloneUtility.accepts schema then
    if requested : eligible reason stmt then
      match step : PreparedQueries.check? stmt with
      | some c => return ⟨h,requested,.describe c⟩
      | none =>
        let ⟨err,bad⟩ ← (missing? stmt).attach
        return ⟨h,requested,.absent err step bad⟩
  none

/-- The no-routine fallback can never displace an inferred parameter
vector or a preceding Parse failure. -/
theorem absent_excludes_description {s : Advanced.Statement}
    (failed : PreparedQueries.check? s = none)
    (proof : PreparedQueries.Certificate s) : False := by
  unfold PreparedQueries.check? at failed
  split at failed
  · contradiction
  · rename_i h
    rw [proof.checked] at h
    contradiction

end SQLean.InitialCatalog.DescribeLookup
