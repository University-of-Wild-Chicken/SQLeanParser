import SQLean.AdvancedParser
import SQLean.SessionGucContract.Stock

namespace SQLean.Tests.StockSettings
open Advanced SessionGucContract.Stock

private def action (sql : String) : Option Action := do
  let .guc cmd ← (Advanced.parse sql).toOption | none
  return (← inspect? cmd).action

#guard action "SET LOCAL NAMES" = some .restore
#guard action "SET SESSION TIME ZONE LOCAL" = some .restore
#guard action "RESET TIME ZONE" = some .restore
#guard action "SET TIME ZONE -1.25" = some (.display "<-01:15>+01:15")
#guard action "SET XML OPTION DOCUMENT" = some (.display "document")
#guard action "SET SCHEMA 'a,b'" = some (.identifier "a,b")
#guard action "SET LOCAL enable_memoize = Ye" = some (.display "on")
#guard action "SET jit = 'o'" = some (.refuse "22023")
#guard action "SET default_with_oids = on" = some (.refuse "0A000")
#guard action "SET xmloption = content, document" = some (.refuse "22023")
#guard action "SET xmloption FROM CURRENT" = none
#guard action "SET TIME ZONE 'Europe/London'" = some (.display "Europe/London")
#guard action "SET TIME ZONE 'Europe/Unknown'" = none
#guard action "SET TIME ZONE 1.45" = some (.display "<+01:27>-01:27")
#guard action "SET TRANSACTION DEFERRABLE" = none
#guard action "SET ROLE NONE" = none
#guard action "SET enable_unknown = on" = none
#guard action "RESET ALL" = none

end SQLean.Tests.StockSettings
