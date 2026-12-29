import SQLean.InitialCatalog.UtilityDestinations
import SQLean.AdvancedParser

namespace SQLean.Tests.UtilityDestinations
open Advanced InitialCatalog.UtilityDestinations

private def compact := "{\"tables\":[]}"

private def outcome (prior source : String) (schema := compact) : String := Id.run do
  let .ok stmt := Advanced.parse source | return "parse"
  let some proof := check? schema prior stmt | return "outside"
  return (proof.issue.map (·.code)).getD "valid"

private def copyResult (sql : String) (schema := compact) := outcome "copy.catalog" sql schema
#guard copyResult "COPY (SELECT) TO '/dir/absent'" == "valid"
#guard copyResult "COPY (SELECT FOR UPDATE) TO PROGRAM 'tool'" == "valid"
#guard copyResult "COPY (SELECT) TO PROGRAM 'tool --arg'" == "outside"
#guard copyResult "COPY (SELECT 1) TO '/dir/absent'" == "outside"
#guard copyResult "COPY (SELECT) TO 'relative'" == "outside"
#guard copyResult "COPY (SELECT) TO '/dir/../file'" == "outside"
#guard copyResult "COPY (SELECT) TO PROGRAM 'tool'" "{\"tables\":[],\"rawModeVariables\":[\"x\"]}" == "outside"
#guard outcome "copy.scope" "COPY (SELECT) TO PROGRAM 'tool'" == "outside"
#guard outcome "explain.creation_namespace" "EXPLAIN CREATE TABLE x AS SELECT FROM pg_class" == "valid"
#guard outcome "explain.creation_namespace" "EXPLAIN ANALYZE CREATE TABLE x AS SELECT FROM pg_class" == "outside"
#guard outcome "explain.creation_namespace" "EXPLAIN CREATE TABLE x AS SELECT FROM public.pg_class" == "outside"
#guard outcome "pg_scalar_operands" "CREATE VIEW v AS SELECT 1 OPERATOR(missing.+) 2" == "postgresql.3F000"
#guard outcome "pg_scalar_operands" "CREATE VIEW v AS SELECT 1 OPERATOR(pg_catalog.+) 2" == "outside"
#guard outcome "view_namespace" "DROP VIEW pg_temp.v" == "postgresql.3F000"
#guard outcome "view_namespace" "DROP VIEW IF EXISTS pg_temp.v" == "outside"

example {cmd} (proof : Export cmd) :
    proof.protocol.columns = [] ∧ proof.protocol.format = proof.checked.format :=
  ⟨proof.protocol_columns, rfl⟩

end SQLean.Tests.UtilityDestinations
