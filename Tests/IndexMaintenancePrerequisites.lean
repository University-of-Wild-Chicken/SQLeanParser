import SQLean.AdvancedParser
import SQLean.MaintenanceContract.Prerequisites

namespace SQLean.Tests.IndexMaintenancePrerequisites
open Advanced MaintenanceContract.Indexes Prerequisites

private def owner : PrivilegeContract.State :=
  {database := "postgres",currentUser := "actor",sessionUser := "actor",roles := ["actor"]
   namespaces := ["pg_catalog","public"],usableSchemas := ["pg_catalog","public"]
   searchPath := ["pg_catalog","public"],acl := []
   objects := [⟨⟨.table,"t",some "public"⟩,"actor",["k"]⟩,⟨⟨.database,"postgres",none⟩,"actor",[]⟩]}

private def regs : Registry := ⟨true,[⟨"public","ix","t",true,true,true,false⟩]⟩

private def result (sql : String) (phase : MaintenanceContract.Phase := .idle) : String := Id.run do
  let .ok (.indexMaintenance cmd) := Advanced.parse sql | return "parse"
  match check (some owner) (some regs) phase cmd 1024 with
  | .ok c => return toString c.result.selected.length
  | .error (.invalid d) => return d.code
  | _ => return "external"

private def openCase (sql : String) : String := Id.run do
  let .ok (.indexMaintenance cmd) := Advanced.parse sql | return "parse"
  let some _ := report? cmd | return "options"
  return ((exclude? cmd).map (fun e => tag e.why)).getD "open"

#guard layout owner regs
#guard openCase "CLUSTER t" == "open"
#guard openCase "CLUSTER t USING t" == "table_as_index"
#guard openCase "CLUSTER t ON t" == "table_as_index"
#guard openCase "CLUSTER VERBOSE t ON t" == "table_as_index"
#guard openCase "CLUSTER (FORMAT) t USING t" == "options"
#guard openCase "REINDEX SYSTEM CONCURRENTLY" == "concurrent_system"
#guard openCase "REINDEX (CONCURRENTLY true) SYSTEM" == "concurrent_system"
#guard openCase "REINDEX (CONCURRENTLY false) SYSTEM" == "open"
#guard openCase "REINDEX INDEX CONCURRENTLY t" == "open"
#guard openCase "REINDEX (TABLESPACE elsewhere) INDEX ix" == "options"
#guard result "CLUSTER t" == "1"
#guard result "CLUSTER t USING t" == "postgresql.42809"
#guard result "CLUSTER missing USING missing" == "postgresql.42P01"
#guard result "CLUSTER (FORMAT) t USING t" == "postgresql.42601"
#guard result "CLUSTER missing.t" == "postgresql.3F000"
#guard result "CLUSTER pg_catalog.pg_class" == "external"
#guard result "REINDEX INDEX t" == "postgresql.42809"
#guard result "REINDEX TABLE ix" == "postgresql.42809"
#guard result "REINDEX INDEX missing" == "postgresql.42P01"
#guard result "REINDEX TABLE missing" == "postgresql.42P01"
#guard result "REINDEX TABLE pg_class" == "external"
#guard result "REINDEX TABLE t" == "1"
#guard result "REINDEX INDEX ix" == "1"
#guard result "REINDEX SCHEMA nowhere" == "postgresql.3F000"
#guard result "REINDEX SYSTEM other" == "postgresql.0A000"
#guard result "REINDEX SYSTEM CONCURRENTLY" == "postgresql.0A000"
#guard result "REINDEX SYSTEM CONCURRENTLY" .active == "postgresql.25001"
#guard result "REINDEX SYSTEM CONCURRENTLY" .failed == "postgresql.25P02"
#guard result "REINDEX DATABASE" == "1"
#guard compact "{\"tables\":[]}"
#guard compact "{\"tables\":[],\"rawModeVariables\":[]}"
#guard !compact "{\"tables\":[],\"privilegeState\":{}}"
#guard !compact "{\"tables\":[],\"indexMaintenance\":{}}"

end SQLean.Tests.IndexMaintenancePrerequisites
