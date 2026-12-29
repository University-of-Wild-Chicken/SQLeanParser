import SQLean.InitialCatalog.MaintenanceAnalysis
import SQLean.AdvancedParser

namespace SQLean.Tests.MaintenanceAnalysis
open InitialCatalog.MaintenanceAnalysis

private def result (sql : String) (reason := "index_maintenance.state") : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  let some result := check? reason stmt | return "outside"
  if let some d := result.issue then return (d.code.dropPrefix "postgresql.").toString
  if result.unchanged then return "unchanged"
  let .ok oid := result.json.getObjValAs? Nat "clusteredAfter" | return "no marker"
  return s!"marker {oid}"

-- Distinguish a missing marker, absence in pg_class, a different parent,
-- and the shared-catalog restriction after a successful index lookup.
#guard result "CLUSTER pg_catalog.pg_class" == "42704"
#guard result "CLUSTER pg_authid" == "42704"
#guard result "CLUSTER pg_authid USING no_such_index" == "42704"
#guard result "CLUSTER pg_authid USING pg_type_oid_index" == "42809"
#guard result "CLUSTER pg_authid USING pg_authid_oid_index" == "0A000"
#guard result "CLUSTER pg_class USING pg_type_oid_index" == "42809"
#guard result "CLUSTER pg_namespace USING pg_namespace_nspname_index" == "marker 2684"
#guard result "CLUSTER VERBOSE pg_catalog.pg_type USING pg_type_oid_index" == "marker 2703"
#guard result "REINDEX SCHEMA public" == "unchanged"
#guard result "REINDEX (TABLESPACE pg_default) TABLE pg_class" == "0A000"
#guard result "REINDEX (TABLESPACE pg_global) INDEX pg_type_oid_index" == "0A000"

private def stats (sql : String) := result sql "maintenance.catalog"
#guard stats "ANALYZE pg_temp.t" == "3F000"
#guard stats "ANALYZE postgres.pg_temp.t" == "3F000"
#guard stats "ANALYZE otherdb.public.t" == "0A000"
#guard stats "ANALYZE otherdb.pg_temp.t" == "0A000"

-- Avoid taking over ordinary targets, option errors or a different obligation.
#guard result "CLUSTER public.pg_class" == "outside"
#guard result "CLUSTER pg_type USING pg_type_oid_index" "maintenance.catalog" == "outside"
#guard result "REINDEX (TABLESPACE outside) TABLE pg_class" == "outside"
#guard result "REINDEX (TABLESPACE pg_global) INDEX public.pg_type_oid_index" == "outside"
#guard result "REINDEX SCHEMA pg_catalog" == "outside"
#guard result "REINDEX SCHEMA CONCURRENTLY public" == "outside"
#guard result "ANALYZE pg_temp.t" == "outside"
#guard stats "ANALYZE postgres.public.t" == "outside"
#guard stats "ANALYZE pg_temp.t(x)" == "outside"
#guard stats "ANALYZE t, pg_temp.t" == "outside"
#guard stats "ANALYZE (SKIP_LOCKED) pg_temp.t" == "outside"
#guard stats "VACUUM pg_temp.t" == "outside"

end SQLean.Tests.MaintenanceAnalysis
