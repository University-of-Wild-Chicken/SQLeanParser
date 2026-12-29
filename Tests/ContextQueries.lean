import SQLean.AdvancedParser
import SQLean.InitialCatalog.ContextQueries

namespace SQLean.Tests.ContextQueries
open InitialCatalog

private def resolve (reason sql : String) : String := Id.run do
  let .ok (.query q) := Advanced.parse sql | return "parse"
  let some r := InitialCatalog.ContextQueries.check? reason q | return "outside"
  match r.val with
  | .reject _ state => return state
  | .projection cols => return String.intercalate "," (cols.map (·.name))
  | .cstring label => return "cstring " ++ label

#guard resolve "function_signature" "SELECT record_out(ROW(128,256)) AS v" == "cstring v"
#guard resolve "composite_field" "SELECT (ROW(11)).record_out" == "cstring record_out"
#guard resolve "row_sublink" "SELECT ROW(2)::record = ANY (SELECT 3,4)" == "42601"
#guard resolve "row_sublink" "SELECT ROW(2)::record = ANY (SELECT ROW(3))" == "42883"
#guard resolve "pg_scalar_operands" "SELECT ROW() ~<=~ ROW()" == "0A000"
#guard resolve "jsonpath_input" "SELECT json_populate_recordset(NULL::record,'bad',true)" == "22P02"
#guard resolve "jsonpath_input" "SELECT jsonb_populate_recordset(NULL::record,'bad',true)" == "42883"
#guard resolve "unnest_argument" "SELECT unnest(8)" == "42883"
#guard resolve "unnest_argument" "SELECT unnest(ARRAY[1,2])" == "outside"
#guard resolve "literal_input" "SELECT public.f('[2024-02-29,2024-04-01)'::daterange)" == "42883"
#guard resolve "literal_input" "SELECT public.f('[2023-02-29,2024-04-01)'::daterange)" == "outside"
#guard resolve "literal_input" "SELECT public.f('[2024-04-29,2024-03-01)'::daterange)" == "outside"
#guard resolve "literal_input" "SELECT f('[2024-03-01,2024-04-01)'::daterange)" == "outside"
#guard resolve "function_signature" "SELECT pg_replication_origin_advance('origin','bad-input')" == "22P02"
#guard resolve "function_signature" "SELECT pg_replication_origin_advance('origin','0/1')" == "outside"
#guard resolve "generate_series_overload"
  "SELECT * FROM generate_series(1::smallint,2::smallint,1::smallint)" == "42725"
#guard resolve "generate_series_overload"
  "SELECT * FROM generate_series(1::smallint,2::smallint,1::int)" == "outside"
#guard resolve "system_catalog_snapshot" "TABLE postgres.pg_catalog.pg_namespace" == "oid,nspname,nspowner,nspacl"
#guard resolve "system_catalog_snapshot" "TABLE foreign_db.pg_catalog.pg_namespace" == "0A000"
#guard resolve "system_catalog_snapshot" "TABLE pg_catalog.pg_namespace" == "outside"
#guard resolve "table_function_descriptor" "SELECT * FROM ts_debug('english','cat')" == "outside"
#guard resolve "table_function_descriptor" "SELECT * FROM ts_debug('unlisted','cat')" == "42704"

end SQLean.Tests.ContextQueries
