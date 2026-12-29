import SQLean.RoutineDropContract.Prerequisites

namespace SQLean.Tests.RoutineDropPrerequisites
open Advanced RoutineDropContract.Prerequisites

private def f := "CREATE FUNCTION public.f() RETURNS int RETURN 1"
private def f1 := "CREATE FUNCTION public.f(int) RETURNS int RETURN $1"
private def g := "CREATE FUNCTION public.g() RETURNS int RETURN 1"
private def p := "CREATE PROCEDURE public.f() LANGUAGE sql AS 'SELECT 1'"
private def p1 := "CREATE PROCEDURE public.f(int) LANGUAGE sql AS 'SELECT 1'"

private def attempt (sql : String) (definitions : List String)
    (authority : Option CallContract.DropConditions := some ⟨true,true⟩) : Option String := do
  let reg ← definitions.mapM fun d => do
    let .ok (.routine r) := Advanced.parse d | none
    return r
  let .ok (.routineRemoval cmd) := Advanced.parse sql | none
  let state : CallContract.Registry := ⟨["public"],reg,authority⟩
  match ← check state cmd with
  | .valid out _ _ => return toString out.definitions.length
  | .invalid code _ => return code

#guard attempt "DROP FUNCTION f" [] == some "42883"
#guard attempt "DROP PROCEDURE f" [f] == some "42883"
#guard attempt "DROP PROCEDURE IF EXISTS f" [f] == some "1"
#guard attempt "DROP PROCEDURE f" [p] == some "0"
#guard attempt "DROP FUNCTION f" [p] == some "42883"
#guard attempt "DROP ROUTINE f" [p] == some "0"
#guard attempt "DROP FUNCTION f" [f,f1] == some "42725"
#guard attempt "DROP FUNCTION IF EXISTS f" [f,f1] == some "42725"
#guard attempt "DROP ROUTINE f" [f,p1] == some "42725"
#guard attempt "DROP FUNCTION f" [f,p1] == some "1"
#guard attempt "DROP PROCEDURE f" [f,p1] == some "1"
#guard attempt "DROP FUNCTION f(IN x int)" [f,f1] == some "1"
#guard attempt "DROP FUNCTION f(IN x int)" [p1] == some "42809"
#guard attempt "DROP FUNCTION f,f,f" [f,g] == some "1"
#guard attempt "DROP FUNCTION f,g" [f] == some "42883"
#guard attempt "DROP FUNCTION f,g" [f,g] == some "0"
#guard attempt "DROP FUNCTION f,f()" [f1] == some "42883"
#guard attempt "DROP FUNCTION IF EXISTS f,g" [f] == some "0"
#guard attempt "DROP FUNCTION IF EXISTS f" [] none == some "0"
#guard attempt "DROP FUNCTION IF EXISTS f" [f] none == none
#guard attempt "DROP FUNCTION f CASCADE" [f] (some ⟨true,false⟩) == none
#guard attempt "DROP FUNCTION f RESTRICT" [f] (some ⟨false,true⟩) == none
#guard attempt "DROP FUNCTION f" [f,f] == none
#guard attempt "DROP FUNCTION f" [f,"CREATE FUNCTION other.f() RETURNS int RETURN 1"] == none
#guard attempt "DROP FUNCTION pg_catalog.left" [] == none
#guard attempt "DROP FUNCTION LEFT" [] == some "2BP01"
#guard attempt "DROP FUNCTION LIKE" [] == some "42725"
#guard attempt "DROP FUNCTION LEFT" ["CREATE FUNCTION public.\"left\"() RETURNS int RETURN 1"] == none
#guard compact "{\"tables\":[]}"
#guard compact "{\"tables\":[],\"rawModeVariables\":[]}"
#guard !compact "{\"tables\":[],\"routineDropState\":{}}"
#guard !compact "{\"tables\":[],\"removalState\":{}}"

end SQLean.Tests.RoutineDropPrerequisites
