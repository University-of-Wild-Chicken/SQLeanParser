import SQLean.AdvancedParser
import SQLean.RoutinePropertyContract.Prerequisites

namespace SQLean.Tests.RoutinePropertyPrerequisites
open Advanced RoutinePropertyContract Prerequisites

private def blocked (sql : String) : Option Defect := do
  let .ok (.routineProperties cmd) := Advanced.parse sql | none
  return (← exclude? cmd).why

#guard blocked "ALTER FUNCTION f STRICT STRICT" == some .conflict
#guard blocked "ALTER FUNCTION f STRICT CALLED ON NULL INPUT" == some .conflict
#guard blocked "ALTER FUNCTION f STABLE IMMUTABLE" == some .conflict
#guard blocked "ALTER PROCEDURE p STRICT" == some .procedure
#guard blocked "ALTER PROCEDURE p STRICT STRICT" == some .conflict
#guard blocked "ALTER PROCEDURE p ROWS 1" == some .procedure
#guard blocked "ALTER ROUTINE f STRICT" == none
#guard blocked "ALTER PROCEDURE p SECURITY DEFINER" == none
#guard blocked "ALTER FUNCTION f COST -1.25" == some .estimate
#guard blocked "ALTER FUNCTION f ROWS 0" == some .estimate
#guard blocked "ALTER FUNCTION f ROWS 0.25" == none
#guard blocked "ALTER FUNCTION f SET missing_setting TO DEFAULT" == some .setting
#guard blocked "ALTER FUNCTION f SET missing_setting FROM CURRENT" == some .setting
#guard blocked "ALTER FUNCTION f SET work_mem FROM CURRENT" == none
#guard blocked "ALTER FUNCTION f SET TIME ZONE 'UTC'" == none
#guard blocked "ALTER FUNCTION f SET ROLE current_user" == none
#guard blocked "ALTER FUNCTION f SET XML OPTION CONTENT" == none
#guard blocked "ALTER FUNCTION f PARALLEL unsafe" == none
#guard blocked "ALTER FUNCTION f PARALLEL Abort" == some .parallel
#guard compact "{\"tables\":[]}"
#guard compact "{\"tables\":[],\"rawModeVariables\":[]}"
#guard !compact "{\"tables\":[],\"routinePropertyState\":{}}"
#guard !compact "{\"tables\":[],\"alterObjectState\":{}}"
#guard !compact "{}"

end SQLean.Tests.RoutinePropertyPrerequisites
