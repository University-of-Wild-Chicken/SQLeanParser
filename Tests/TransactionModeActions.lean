import SQLean.AdvancedParser
import SQLean.SessionGucContract.ModePlan

namespace SQLean.Tests.TransactionModeActions
open Advanced SessionGucContract.ModePlan

private def plan (sql : String) : Option Plan := do
  let .guc cmd ← (Advanced.parse sql).toOption | none
  return (← inspect? cmd).plan

private def session := "SET SESSION CHARACTERISTICS AS TRANSACTION "

#guard (plan (session ++ "READ ONLY, READ WRITE")).bind (·.last? .readOnly) = some (.literal "off")
#guard (plan (session ++ "READ ONLY, DEFERRABLE, READ WRITE")).bind (·.last? .deferrable) =
  some (.literal "on")
#guard (plan (session ++ "ISOLATION LEVEL REPEATABLE READ")).bind (·.last? .isolation) =
  some (.literal "repeatable read")
#guard (plan "SET LOCAL SESSION CHARACTERISTICS AS TRANSACTION DEFERRABLE").map (·.scope) =
  some .localScope
#guard (plan "SET TRANSACTION READ ONLY").map (·.defaults) = some false
#guard (plan "SET SESSION default_transaction_deferrable FROM CURRENT").bind (·.last? .deferrable) =
  some .current
#guard (plan "RESET default_transaction_isolation").bind (·.last? .isolation) = some .restore
#guard (plan "SET default_transaction_isolation = 'repeatable'").map (·.refused) = some true
#guard (plan "SET default_transaction_read_only = 'of'").bind (·.last? .readOnly) = some (.literal "off")
#guard plan "SET TRANSACTION READ WRITE" = none
#guard plan "SET TRANSACTION READ ONLY, NOT DEFERRABLE" = none
#guard plan "SET TRANSACTION ISOLATION LEVEL READ COMMITTED" = none
#guard plan "RESET transaction_read_only" = none
#guard plan "SET default_transaction_unknown = on" = none

end SQLean.Tests.TransactionModeActions
