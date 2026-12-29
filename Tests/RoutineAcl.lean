import SQLean.InitialCatalog.RoutineAcl
import SQLean.AdvancedParser

namespace SQLean.Tests.RoutineAcl
open InitialCatalog InitialCatalog.RoutineAcl

private def result (sql : String) : Option (String × List Access.Row × List Access.Row) := do
  let .ok (.extendedPrivileges cmd) := Advanced.parse sql | none
  match evaluate cmd with
  | .ok rows => return ("00000",rows)
  | .error (.sql code) => return (code,[],[])
  | .error .outside => none

private def status (sql : String) := (result sql).map Prod.fst
private def grant (name : String) := "GRANT EXECUTE ON FUNCTION " ++ name ++ " TO PUBLIC"
private def targets (name : String) :=
  (result (grant name)).map fun (_,before,_) => before.map Access.Row.name

#guard inventory.length == 62 && (inventory.map Entry.name).eraseDups.length == 51
#guard (inventory.map Entry.oid).eraseDups.length == inventory.length
#guard (inventory.map fun r => (r.name,r.inputs)).eraseDups.length == inventory.length
#guard (inventory.filter (·.recipient == some "pg_monitor")).length == 8
#guard (inventory.filter (·.recipient == some "pg_read_all_stats")).length == 2

#guard targets "pg_catalog.pg_backup_start(text,boolean)" == some ["2172"]
#guard targets "pg_backup_start(IN label pg_catalog.text, bool)" == some ["2172"]
#guard targets "pg_stat_file(text),pg_stat_file(text,bool),pg_catalog.pg_stat_file(text)" ==
  some ["2623","3307"]
#guard targets "pg_replication_origin_xact_setup(pg_lsn,timestamp with time zone)" == some ["6010"]
#guard targets "pg_read_file(text, bigint, bigint, boolean)" == some ["3293"]
#guard targets "pg_ls_tmpdir(OUT missing_type)" == some ["5029"]
#guard targets "pg_switch_wal" == some ["2848"]
#guard status (grant "pg_ls_tmpdir") == some "42725"
#guard status (grant "pg_ls_tmpdir(int)") == some "42883"
#guard status (grant "pg_ls_tmpdir(oid,text,bigint,timestamptz)") == some "42883"
#guard status "GRANT EXECUTE ON ROUTINE pg_ls_tmpdir(oid,text,bigint,timestamptz) TO PUBLIC" ==
  some "00000"
#guard status "GRANT EXECUTE ON PROCEDURE pg_switch_wal() TO PUBLIC" == some "42809"
#guard status "GRANT EXECUTE ON PROCEDURE pg_switch_wal TO PUBLIC" == some "42883"
#guard status (grant "public.pg_switch_wal()") == some "42883"
#guard status (grant "missing.pg_switch_wal()") == some "3F000"
#guard status (grant "pg_ls_tmpdir(missing_type)") == some "42704"
#guard status "GRANT SELECT ON FUNCTION pg_switch_wal() TO PUBLIC" == some "0LP01"
#guard status "GRANT SELECT ON FUNCTION pg_switch_wal() TO missing_role" == some "42704"
#guard status "GRANT EXECUTE ON FUNCTION pg_switch_wal() TO PUBLIC WITH GRANT OPTION" == some "0LP01"
#guard status (grant "custom()") == none
#guard status (grant "pg_ls_tmpdir(oid),length(text)") == none
#guard status "GRANT SET ON PARAMETER work_mem TO PUBLIC" == none

private def edit (sql : String) : Option (List DefaultPrivilegeContract.Right ×
    List DefaultPrivilegeContract.Right) := do
  let some ("00000",[before],[after]) := result sql | none
  return (before.rights,after.rights)

private def owner : DefaultPrivilegeContract.Right := ⟨some "sqlean_test","execute",false⟩
private def monitor : DefaultPrivilegeContract.Right := ⟨some "pg_monitor","execute",false⟩
#guard edit "REVOKE EXECUTE ON FUNCTION pg_ls_tmpdir(oid) FROM pg_monitor" ==
  some ([owner,monitor],[owner])
#guard edit "REVOKE EXECUTE ON FUNCTION pg_ls_tmpdir(oid) FROM PUBLIC" ==
  some ([owner,monitor],[owner,monitor])
#guard edit "GRANT ALL ON ROUTINE pg_ls_tmpdir(oid) TO pg_monitor WITH GRANT OPTION" ==
  some ([owner,monitor],[owner,{monitor with grantable := true}])
#guard edit "GRANT EXECUTE ON FUNCTION pg_switch_wal() TO PUBLIC" ==
  some ([owner],[owner,⟨none,"execute",false⟩])

end SQLean.Tests.RoutineAcl
