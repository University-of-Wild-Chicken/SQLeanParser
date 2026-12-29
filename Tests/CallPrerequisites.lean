import SQLean.CallContract.Prerequisites
import SQLean.AdvancedParser

namespace SQLean.Tests.CallPrerequisites
open Advanced CallContract Prerequisites

private def aggregate (text : String) : Bool := Id.run do
  let .ok (.procedureCall cmd) := Advanced.parse text | return false
  return !ordinaryCall cmd

#guard aggregate "CALL p(*)"
#guard aggregate "CALL p(DISTINCT 1)"
#guard aggregate "CALL p(1 ORDER BY 1)"
#guard !aggregate "CALL p()"
#guard !aggregate "CALL p(ALL 1)"
#guard !aggregate "CALL p(a := 1.25)"
#guard !aggregate "CALL p(a => 1.25)"
#guard compact "{\"tables\":[],\"rawModeVariables\":[]}"
#guard !compact "{\"tables\":[],\"routineRegistry\":{}}"

end SQLean.Tests.CallPrerequisites
