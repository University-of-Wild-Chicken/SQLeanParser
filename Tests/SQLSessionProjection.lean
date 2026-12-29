import SQLean.RoutineContract.SQLSessionProjection

namespace SQLean.Tests.SQLSessionProjection
open Advanced RoutineContract.SQLSessionProjection

private def inspect (body : String) (result := "int") : Option (Option String × Nat) := do
  let sql := "CREATE FUNCTION f(x int) RETURNS " ++ result ++ " LANGUAGE SQL AS $$" ++ body ++ "$$"
  let .ok (.routine r) := Advanced.parse sql | none
  let c ← check? r
  let expected := c.issue.map (·.code)
  match c.verdict with
  | .missing _ => return (expected,0)
  | .invocation _ _ _ _ t => return (expected,t.count)

#guard inspect "SET search_path = s; SELECT true" "bool" == some (none,1)
#guard inspect "SET LOCAL work_mem='2MB'; SHOW work_mem; RESET work_mem; SELECT $1" == some (none,3)
#guard inspect "SHOW work_mem; SET work_mem='63kB'; SHOW unknown.guc; SELECT 7" ==
  some (some "postgresql.22023",1)
#guard inspect "SET work_mem='63kB'; SHOW unknown.guc" == some (some "postgresql.42P13",0)
#guard inspect "SHOW unknown.guc; SET work_mem='63kB'; SELECT 7" == none
#guard inspect "SET work_mem='1MB'; SELECT $2" == none
#guard inspect "SET work_mem='1MB'; SELECT 'bad'" == none
#guard inspect "SET LOCAL work_mem='1MB'; SHOW work_mem" "void" == some (none,2)
#guard inspect "SHOW work_mem; SET work_mem='2MB'; SELECT $1" == some (none,2)

end SQLean.Tests.SQLSessionProjection
