import SQLean.RoutinePropertyContract.Owners
import SQLean.AdvancedParser

namespace SQLean.Tests.RoutinePropertyOwners
open Advanced RoutinePropertyContract

private def row : ObjectOwnerContract.Object :=
  { (default : ObjectOwnerContract.Object) with
    catalog := "pg_proc", oid := 18000, schema := some "public", name := "f", owner := "creator",
    kind := "f", args := [23] }

private def arg : ObjectOwnerContract.Object :=
  {row with catalog := "pg_type", oid := 23, schema := some "pg_catalog", name := "int4", kind := "b", args := []}

private def editor : ObjectOwnerContract.Role := ⟨"editor",false,true,true,false,[],[]⟩
private def owner : ObjectOwnerContract.Role := {editor with name := "creator"}

private def facts : ObjectOwnerContract.State :=
  ⟨"db","editor","editor",[editor,owner],["pg_catalog","app","public"],["pg_catalog","app","public"],
    [row,arg],some [("pg_proc","f"),("pg_type","int4")]⟩

private def outcome (s : ObjectOwnerContract.State) (sql : String) : Option String := do
  let .ok (.routineProperties cmd) := Advanced.parse sql | none
  let source := (Lean.Json.mkObj [("tables",.arr #[]),("objectOwners",Lean.toJson s)]).compress
  let obs ← Owners.inspect? source cmd
  match project obs.objects cmd with
  | .ok p => return toString p.identity.target.oid
  | .error (.invalid d) => return d.code
  | _ => none

#guard outcome facts "ALTER FUNCTION f STRICT" == some "18000"
#guard outcome facts "ALTER ROUTINE public.f(int) COST 1.25" == some "18000"
#guard outcome facts "ALTER FUNCTION f() STRICT" == some "postgresql.42883"
#guard outcome facts "ALTER PROCEDURE f(int) SECURITY DEFINER" == some "postgresql.42809"
#guard outcome facts "ALTER FUNCTION f LEAKPROOF" == some "postgresql.42501"
#guard outcome facts "ALTER FUNCTION f ROWS 3" == none
#guard outcome {facts with closedNames? := some []} "ALTER FUNCTION f STRICT" == none
#guard outcome {facts with roles := [editor,{owner with inherited := false}]} "ALTER FUNCTION f STRICT" ==
  some "postgresql.42501"

private def overload : ObjectOwnerContract.Object := {row with oid := 18001, args := []}
private def both := {facts with objects := [row,arg,overload]}
#guard outcome both "ALTER FUNCTION f STRICT" == some "postgresql.42725"
#guard outcome both "ALTER FUNCTION f(int) STRICT" == some "18000"
#guard outcome both "ALTER ROUTINE f(int) STRICT" == none
#guard outcome {facts with objects := [row,arg,{overload with args := [90000]}]}
  "ALTER FUNCTION f(int) STRICT" == none
#guard outcome {facts with objects := [row,arg,{overload with schema := some "app", kind := "p", args := [23]}]}
  "ALTER FUNCTION f STRICT" == some "postgresql.42883"
#guard outcome {facts with objects := [row]} "ALTER FUNCTION f(int) STRICT" == none
#guard outcome {facts with objects := [row]} "ALTER FUNCTION f STRICT" == some "18000"

end SQLean.Tests.RoutinePropertyOwners
