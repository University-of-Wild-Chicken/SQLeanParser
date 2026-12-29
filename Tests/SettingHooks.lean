import SQLean.AdvancedParser
import SQLean.SessionGucContract.Stock

namespace SQLean.Tests.SettingHooks
open Advanced SessionGucContract.Stock

private def action (sql : String) : Option Action := do
  let .guc cmd ← (Advanced.parse sql).toOption | none
  return (← inspect? cmd).action

#guard action "SET createrole_self_grant = ' Set', '\"INHERIT\"'" = some (.display " Set, \"INHERIT\"")
#guard action "SET createrole_self_grant TO 'set,'" = some (.refuse "22023")
#guard action "SET createrole_self_grant TO '\"set,inherit\"'" = some (.refuse "22023")
#guard action "SET restrict_nonsystem_relation_kind = 'view, VIEW'" = some (.display "view, VIEW")
#guard action "SET restrict_nonsystem_relation_kind = 'foreign-table'" = some (.display "foreign-table")
#guard action "SET restrict_nonsystem_relation_kind = 'table'" = some (.refuse "22023")
#guard action "SET LOCAL default_table_access_method = 'heap'" = some (.display "heap")
#guard action "SET default_table_access_method = brin" = some (.refuse "55000")
#guard action "SET default_table_access_method = ''" = some (.refuse "22023")
#guard action "SET default_table_access_method = 'heap2'" = none
#guard action "SET default_tablespace TO ''" = some (.display "")
#guard action "SET default_tablespace TO 'pg_global'" = some (.display "pg_global")
#guard action "SET default_tablespace TO 'my_tablespace'" = none
#guard action "SET lc_monetary = 'POSIX'" = some (.display "POSIX")
#guard action "SET lc_time TO 'C', 'C'" = some (.refuse "22023")
#guard action "SET lc_numeric FROM CURRENT" = none
#guard action "RESET lc_numeric" = some .restore
#guard action "SET lc_messages TO 'C'" = some (.display "C")
#guard action "SET lc_messages TO 'tr_TR'" = none
#guard action "SET session_replication_role TO replica" = some (.display "replica")
#guard action "SET plpgsql.variable_conflict TO 'column'" = some (.refuse "22023")
#guard action "SET plpgsql.extra_warnings TO 'All'" = some (.display "All")
#guard action "SET plpgsql.extra_warnings TO 'unknown'" = none
#guard action "SET LOCAL custom.my_guc TO true" = some (.display "true")
#guard action "SET custom.my_guc FROM CURRENT" = none
#guard action "SET plpgsql.unknown TO 1" = none

end SQLean.Tests.SettingHooks
