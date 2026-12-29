import SQLean.RoutineContract.SQLInputs

namespace SQLean.Tests.SQLRelationInputs
open RoutineContract.SQLInputs

private def rows := [("public","events"),("alt","events"),("public","log")]

#guard resolveRelation ["pg_catalog","alt","public"] rows "events" == some "alt"
#guard resolveRelation ["pg_catalog","public","alt"] rows "events" == some "public"
#guard resolveRelation ["pg_catalog","alt"] rows "log" == none
#guard resolveRelation ["pg_catalog","alt","public"] rows "missing" == none

end SQLean.Tests.SQLRelationInputs
