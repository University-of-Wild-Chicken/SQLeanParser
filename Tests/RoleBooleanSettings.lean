import SQLean.AdvancedParser
import SQLean.RoleContract.SessionActions

namespace SQLean.Tests.RoleBooleanSettings
open Advanced RoleContract RoleContract.SessionActions

private def current (sql : String) : Option SelfEdit := do
  let .roleDDL cmd ← (Advanced.parse sql).toOption | none
  let cert ← Prerequisites.check? ⟨none,none⟩ cmd
  return (← self? cmd cert.raw).val

private def refuses (sql : String) (db : Option Name := none) : Bool := (Option.isSome do
  let .roleDDL cmd ← (Advanced.parse sql).toOption | none
  let cert ← Prerequisites.check? ⟨none,none⟩ cmd
  let _ ← invalidSelf? db cmd cert.raw
  return ())

#guard additionalSwitches.length == 22
#guard (GucContract.plannerSwitches ++ additionalSwitches).eraseDups.length == 43
#guard current "ALTER ROLE CURRENT_ROLE SET \"JIT\" TO 'YeS'" ==
  some (.setting (.write "jit" "YeS"))
#guard current "ALTER USER CURRENT_USER RESET row_security" ==
  some (.setting (.write "row_security" none))
#guard current "ALTER ROLE CURRENT_ROLE SET default_transaction_read_only TO DEFAULT" ==
  some (.setting (.write "default_transaction_read_only" none))
#guard current "ALTER ROLE CURRENT_ROLE SET transaction_read_only TO ON" == none
#guard current "ALTER ROLE CURRENT_ROLE SET transaction_deferrable TO OFF" == none
#guard current "ALTER USER CURRENT_ROLE SET default_with_oids TO ON" == none
#guard current "ALTER ROLE CURRENT_ROLE SET jit FROM CURRENT" == none
#guard refuses "ALTER ROLE CURRENT_USER SET geqo TO 'o'"
#guard refuses "ALTER USER CURRENT_ROLE SET enable_sort TO 'yes '"
#guard !refuses "ALTER ROLE CURRENT_USER SET jit TO 'Of'"
#guard !refuses "ALTER ROLE ALL SET jit TO 'o'"
#guard !refuses "ALTER ROLE SESSION_USER SET jit TO 'o'"
#guard !refuses "ALTER ROLE CURRENT_USER IN DATABASE unknown_db SET jit TO 'o'"
#guard refuses "ALTER ROLE CURRENT_USER IN DATABASE known SET jit TO 'o'" "known"
#guard !refuses "ALTER ROLE CURRENT_USER IN DATABASE unknown_db SET jit TO 'o'" "known"
#guard !refuses "ALTER ROLE CURRENT_USER SET unsupported_bool TO 'o'"
#guard !refuses "ALTER ROLE CURRENT_USER SET jit FROM CURRENT"

private def settings (name value : String) : Settings :=
  {databases := [], rows := [⟨some "alice",none,[(name,value)]⟩]}

#guard (settings "array_nulls" "Of").wellFormed ["alice"]
#guard !(settings "array_nulls" "o").wellFormed ["alice"]
#guard !(settings "JIT" "on").wellFormed ["alice"]
#guard allUserSet (settings "trace_notify" "0") "alice" none
#guard !allUserSet (settings "log_statement_stats" "off") "alice" none

end SQLean.Tests.RoleBooleanSettings
