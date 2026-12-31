import SQLean.MaintenanceContract.Targets
import SQLean.AdvancedParser

namespace SQLean.Tests.MaintenanceTargets
open Advanced MaintenanceContract Targets

private def base : PrivilegeContract.State :=
  {database := "db",currentUser := "actor",sessionUser := "actor",roles := ["actor","other"]
   namespaces := ["pg_catalog","public"],usableSchemas := ["pg_catalog","public"]
   searchPath := ["pg_catalog","public"],acl := []
   objects := [⟨⟨.table,"t",some "public"⟩,"other",["k"]⟩,⟨⟨.database,"db",none⟩,"other",[]⟩]}

private def owner : Access := ⟨false,["actor","other"],["t","missing"]⟩
private def visitor : Access := {owner with ownedRoles := ["actor"]}

private def outcome (text : String) (a : Access := owner) (phase : Phase := .idle) : String := Id.run do
  let .ok (.maintenance cmd) := Advanced.parse text | return "parse"
  match Targets.check base a phase cmd 1024 with
  | .ok c => return toString c.plan.selected.length ++ "/" ++ toString c.plan.skipped.length
  | .error (.invalid d) | .error (.unsupported d) => return d.code
  | _ => return "fuel"

#guard outcome "VACUUM t" == "1/0"
#guard outcome "VACUUM t" visitor == "0/1"
#guard outcome "VACUUM t" owner .active == "postgresql.25001"
#guard outcome "VACUUM ANALYZE t(k)" == "1/0"
#guard outcome "VACUUM ANALYZE t(k,k)" == "postgresql.42701"
#guard outcome "VACUUM ANALYZE t(z)" == "postgresql.42703"
#guard outcome "VACUUM ANALYZE t(k,k), t(z)" visitor == "0/2"
#guard outcome "VACUUM ANALYZE missing" visitor == "postgresql.42P01"
#guard outcome "VACUUM ANALYZE t" visitor .active == "postgresql.25001"
#guard outcome "ANALYZE t" owner .active == "1/0"
#guard outcome "ANALYZE t" owner .failed == "postgresql.25P02"
#guard outcome "ANALYZE t(k,k)" == "postgresql.42701"
#guard outcome "ANALYZE t(z,z)" == "postgresql.42703"
#guard outcome "ANALYZE t(z,z)" visitor == "0/1"
#guard outcome "ANALYZE t(k,k)" visitor == "0/1"
#guard outcome "ANALYZE t, t, t" == "3/0"
#guard outcome "ANALYZE t, t, t" visitor == "0/3"
#guard outcome "ANALYZE t(unknown), missing" == "postgresql.42P01"
#guard outcome "ANALYZE t(k,k), missing" == "postgresql.42P01"
#guard outcome "ANALYZE missing" == "postgresql.42P01"
#guard outcome "ANALYZE unknown" == "maintenance.target"
#guard outcome "ANALYZE unavailable.t" == "postgresql.3F000"
#guard outcome "ANALYZE t" {owner with ownedRoles := []} == "maintenance.access"
#guard compact "{\"tables\":[],\"rawModeVariables\":[]}"

end SQLean.Tests.MaintenanceTargets
