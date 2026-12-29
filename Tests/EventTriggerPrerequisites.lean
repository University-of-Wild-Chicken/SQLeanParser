import SQLean.EventTriggerContract.Prerequisites
import SQLean.AdvancedParser

namespace SQLean.Tests.EventTriggerPrerequisites
open Advanced EventTriggerContract Prerequisites

private def openCase (text : String) : String := Id.run do
  let .ok (.eventTrigger cmd) := Advanced.parse text | return "parse"
  return ((exclude? cmd).map (·.code)).getD "conditional"

private def supported (text : String) :=
  openCase ("CREATE EVENT TRIGGER e ON " ++ text ++ " EXECUTE FUNCTION f()")

#guard supported "ddl_command_start" == "conditional"
#guard supported "ddl_command_end WHEN TAG IN ('CREATE TABLE')" == "conditional"
#guard supported "sql_drop WHEN TAG IN ('drop table')" == "conditional"
#guard supported "login" == "event_trigger.event"
#guard supported "bad WHEN bad IN ('DROP TABLE')" == "event_trigger.event"
#guard supported "table_rewrite WHEN TAG IN ('SELECT')" == "event_trigger.filter"
#guard supported "ddl_command_start WHEN bad IN ('CREATE TABLE')" == "event_trigger.filter"
#guard supported "sql_drop WHEN TAG IN ('DROP TABLE') AND TAG IN ('DROP INDEX')" == "event_trigger.filter"
#guard openCase "ALTER EVENT TRIGGER missing ENABLE ALWAYS" == "conditional"
#guard compact "{\"tables\":[],\"rawModeVariables\":[]}"
#guard !compact "{\"tables\":[],\"eventTriggerState\":{}}"

end SQLean.Tests.EventTriggerPrerequisites
