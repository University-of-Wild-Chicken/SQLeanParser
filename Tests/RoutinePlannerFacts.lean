import SQLean.RoutinePropertyContract.PlannerFacts
import SQLean.AdvancedParser

namespace SQLean.Tests.RoutinePlannerFacts
open Advanced RoutinePropertyContract
open PlannerFacts

private def target : ObjectOwnerContract.Object :=
  { (default : ObjectOwnerContract.Object) with
    catalog := "pg_proc", oid := 18000, schema := some "public", name := "f", owner := "editor",
    kind := "f", args := [] }

private def support := {target with oid := 18001, name := "sup", args := [2281]}
private def pinned := {support with oid := 6242, schema := some "pg_catalog"}
private def actor : ObjectOwnerContract.Role := ⟨"editor",true,true,true,true,[],[]⟩
private def owner : Owner :=
  ⟨"db","editor","editor",[actor],["pg_catalog","public"],["pg_catalog","public"],
    [target,support],some [("pg_proc","f"),("pg_proc","sup")]⟩

private def facts : Facts := ⟨[(18000,true)],[(18001,2281)]⟩

private def run (o : Owner) (data : Facts) (props : String) : Option String := do
  let .ok (.routineProperties cmd) := Advanced.parse ("ALTER FUNCTION f " ++ props) | none
  let source := (Lean.Json.mkObj [("tables",.arr #[]),("objectOwners",Lean.toJson o),
    ("routinePlannerFacts",Lean.toJson data)]).compress
  match ← PlannerFacts.inspect? source cmd with
  | .ok update => return update.compress
  | .error (.invalid d) => return d.code
  | .error _ => none

#guard run owner facts "STRICT" ==
  some "{\"oid\":18000,\"writes\":[{\"strict\":true}]}"
#guard run owner facts "STRICT ROWS 2.5" ==
  some "{\"oid\":18000,\"writes\":[{\"strict\":true},{\"rows\":2.5}]}"
#guard run owner facts "SUPPORT sup" ==
  some "{\"oid\":18000,\"writes\":[{\"support\":18001,\"supportDependency\":18001}]}"
#guard run {owner with objects := [target,support,pinned]} ⟨[],[(6242,2281)]⟩ "SUPPORT sup" ==
  some "{\"oid\":18000,\"writes\":[{\"support\":6242,\"supportDependency\":null}]}"
#guard run owner ⟨[],[]⟩ "ROWS 2" == none
#guard run owner ⟨[],[]⟩ "SUPPORT sup" == none
#guard run owner ⟨[],[]⟩ "SUPPORT unknown_name" == none
#guard run {owner with objects := [target]} ⟨[],[]⟩ "SUPPORT sup" == some "postgresql.42883"
#guard run owner ⟨[(18000,false)],[]⟩ "SUPPORT sup ROWS 2" == some "postgresql.22023"
#guard run owner ⟨[(18000,true),(18000,false)],[]⟩ "ROWS 2" == none
#guard run owner ⟨[],[(18001,23)]⟩ "SUPPORT sup" == some "postgresql.42P17"
#guard run {owner with roles := [{actor with superuser := false}]} facts "SUPPORT sup" ==
  some "postgresql.42501"

private def argument : ObjectOwnerContract.Object :=
  {target with oid := 23, catalog := "pg_type", name := "int4", kind := "b", schema := some "pg_catalog"}
private def procFacts := {owner with
  objects := [{target with kind := "p"},argument],
  closedNames? := some [("pg_proc","f"),("pg_type","int4")]}
private def q : Lookup :=
  ⟨⟨procFacts,[],[],[⟨18000,[23]⟩]⟩,.procedure,["f"],[23]⟩

#guard q.run false == some (.refused "42883")
#guard q.run true == some (.target 18000)
#guard q.certain?.isNone

end SQLean.Tests.RoutinePlannerFacts
