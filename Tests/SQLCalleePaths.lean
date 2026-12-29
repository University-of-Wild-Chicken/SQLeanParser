import SQLean.RoutineContract.SQLCallee

namespace SQLean.Tests.SQLCalleePaths
open Advanced RoutineContract.SQLCallee
open Lean (Json toJson)

private def inspect (path stubs : List String) (name : String := "callee")
    (argument : String := "integer") : Option (String × Option String) := do
  let sql := "CREATE FUNCTION outer_fn(x " ++ argument ++ ") RETURNS integer LANGUAGE SQL AS 'SELECT " ++
    name ++ "($1)'"
  let .ok (.routine r) := Advanced.parse sql | none
  let request ← request? r
  let reg := Json.mkObj [("searchPath",toJson path),("definitions",toJson stubs)]
  let input := Json.mkObj [("tables",Json.arr #[]),("routineRegistry",reg)]
  let cert ← specialize? request input.compress
  return (cert.issue.getD "00000",cert.selected.bind (·.schema))

private def regular := ["alt","public"]
private def plain := "CREATE FUNCTION public.callee(integer) RETURNS integer LANGUAGE SQL AS 'SELECT 1'"
private def hidden := "CREATE FUNCTION alt.callee(integer) RETURNS boolean LANGUAGE SQL AS 'SELECT false'"
private def wide := "CREATE FUNCTION alt.callee(bigint) RETURNS integer LANGUAGE SQL AS 'SELECT 1'"
private def choice := "CREATE FUNCTION public.callee(double precision) RETURNS integer LANGUAGE SQL AS 'SELECT 1'"

#guard inspect regular [] == some ("42883",none)
#guard inspect regular [plain] == some ("00000",some "public")
#guard inspect regular [hidden,plain] == some ("42P13",some "alt")
#guard inspect regular [plain,hidden] == some ("42P13",some "alt")
#guard inspect regular.reverse [hidden,plain] == some ("00000",some "public")
#guard inspect regular [hidden,plain] "public.callee" == some ("00000",some "public")
#guard inspect regular [hidden] "public.callee" == some ("42883",none)
#guard inspect regular [wide,plain] == some ("00000",some "public")
#guard inspect regular [wide] == some ("00000",some "alt")
#guard inspect regular [wide,choice] == some ("00000",some "public")
#guard inspect regular [wide,plain] "callee" "boolean" == some ("42883",none)
#guard inspect ["alt","other","public"] [wide,plain] == some ("00000",some "public")
#guard inspect ["alt","alt"] [] == none
#guard inspect ["alt"] [plain] == none
#guard inspect ["alt"] [] "public.callee" == none
#guard inspect [] [] == none
#guard inspect ["pg_catalog","public"] [] == none
#guard inspect ["$user","public"] [] == none
#guard inspect ["pg_temp","public"] [] == none
#guard inspect ["information_schema"] [] == none
#guard inspect regular [plain,plain] == none
private def optional := "CREATE FUNCTION alt.callee(integer, text DEFAULT NULL) RETURNS boolean LANGUAGE SQL AS 'SELECT FALSE'"
private def proc := "CREATE PROCEDURE alt.callee(integer, boolean DEFAULT NULL) LANGUAGE SQL AS 'SELECT 1'"
private def required := "CREATE FUNCTION alt.callee(integer, text) RETURNS boolean LANGUAGE SQL AS 'SELECT FALSE'"

#guard inspect regular ["CREATE FUNCTION alt.callee(integer DEFAULT NULL) RETURNS int LANGUAGE SQL AS 'SELECT 1'"]
  == some ("00000",some "alt")
#guard inspect regular [optional,plain] == some ("42P13",some "alt")
#guard inspect regular.reverse [optional,plain] == some ("00000",some "public")
#guard inspect regular [proc,plain] == some ("42809",some "alt")
#guard inspect regular [optional,proc,plain] == some ("42725",none)
#guard inspect regular [required,plain] == some ("00000",some "public")
#guard inspect regular [required] == some ("42883",none)

private def noValue := "CREATE FUNCTION alt.callee(integer) RETURNS void LANGUAGE SQL AS 'SELECT 1'"

#guard inspect regular [plain,noValue] == some ("42P13",some "alt")
#guard inspect regular.reverse [plain,noValue] == some ("00000",some "public")
#guard inspect regular ["CREATE FUNCTION alt.callee(VARIADIC integer[]) RETURNS int LANGUAGE SQL AS 'SELECT 1'"] == none

end SQLean.Tests.SQLCalleePaths
