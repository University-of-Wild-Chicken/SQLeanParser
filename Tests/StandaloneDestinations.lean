import SQLean.InitialCatalog.StandaloneDestinations
import SQLean.AdvancedParser

namespace SQLean.Tests.StandaloneDestinations
open Advanced InitialCatalog.StandaloneDestinations

private def compact := "{\"tables\":[]}"

private def outcome (sql : String) (schema := compact) (prior := "materialization.catalog") : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  let some c := check? schema prior stmt | return "outside"
  if let some issue := c.issue then return issue.code
  match c.rule with
  | .symbolic p _ => return "rows " ++ toString p.series.cardinality
  | .described .. => return "source"
  | .analyzed cert =>
    match cert.verdict with
    | .registration _ => return "destination"
    | .explanation _ => return "plan"
    | .failure _ => return "unexpected"
  | _ => return "unexpected"

#guard outcome "CREATE TABLE vals AS SELECT i FROM generate_series(-2147483647,2147483647) i" == "rows 4294967295"
#guard outcome "CREATE TABLE vals AS SELECT random() FROM generate_series(2,1,1)" == "rows 0"
#guard outcome "CREATE TABLE vals AS SELECT random() FROM generate_series(2,1,0)" == "postgresql.22023"
#guard outcome "CREATE TABLE vals AS SELECT random() FROM generate_series(2,1,0) WITH NO DATA" == "destination"
#guard outcome "CREATE TABLE vals AS SELECT random(),random() FROM generate_series(2,1,0)" == "postgresql.42701"
#guard outcome "CREATE TABLE vals AS SELECT lsn,data FROM pg_logical_slot_get_changes('s',NULL,NULL,'k','v')" == "source"
#guard outcome "CREATE TABLE vals AS SELECT repeat(i::text,1073741824) FROM generate_series(1,65537) i" == "destination"
#guard outcome "CREATE TABLE vals AS SELECT 'missing_role'::regrole" == "postgresql.42704"
#guard outcome "CREATE TABLE vals AS SELECT 'not_yes'::information_schema.yes_or_no" == "postgresql.23514"
#guard outcome "CREATE TABLE vals AS SELECT 'not_yes'::information_schema.yes_or_no WITH NO DATA" == "destination"
#guard outcome "CREATE TABLE missing.vals AS SELECT 1" == "postgresql.3F000"
#guard outcome "CREATE TABLE vals AS SELECT FOR UPDATE OF absent" == "postgresql.42P01"
#guard outcome "EXPLAIN ANALYZE CREATE TABLE vals AS SELECT random()" == "plan"
#guard outcome "EXPLAIN CREATE TABLE vals AS SELECT random()" == "outside"
#guard outcome "CREATE TABLE vals AS SELECT external_call()" == "outside"
#guard outcome "CREATE TABLE vals AS SELECT random()" compact "query_materialization.coverage" == "outside"
#guard outcome "CREATE TABLE vals AS SELECT random()" "{\"tables\":[],\"rawModeVariables\":[\"v\"]}" == "outside"
#guard outcome "CREATE TABLE vals AS SELECT random()" "{\"tables\":[],\"materializationState\":{}}" == "outside"
#guard outcome "CREATE TABLE vals AS SELECT random()" "{\"tables\":[{}]}" == "outside"

example {schema stmt} (a b : Certificate schema stmt) : a.issue = b.issue := by
  unfold Certificate.issue
  rw [a.unique b]

end SQLean.Tests.StandaloneDestinations
