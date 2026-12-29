import SQLean.AdvancedParser
import SQLean.PrivilegeContract.Scope

namespace SQLean.Tests.PrivilegeScope
open Advanced PrivilegeContract PrivilegeContract.Scope

private def base : Partial.Inventory :=
  {database := "store", actor := "alice", sessionUser := "alice"
   roles := [⟨"alice",true,true,true,true,[],[]⟩,⟨"sam",false,false,false,false,[],[]⟩]
   searchPath := ["pg_catalog","warehouse"], usableSchemas := ["pg_catalog","warehouse"]
   objects := [{(default : ObjectOwnerContract.Object) with
      catalog := "pg_namespace", oid := 18000, owner := "alice", name := "warehouse"},
     {(default : ObjectOwnerContract.Object) with
      catalog := "pg_language", oid := 18001, owner := "alice", name := "custom"}]
   closedNames? := some [("pg_language","custom"),("pg_namespace","warehouse")]}

private def facts : Facts :=
  {relationSchemas := [("warehouse",[])],languages := [(18001,true)],defaults := [("pg_language",18001)]}

private def run (sql : String) (scope := facts) (owners := base) : Option String := do
  let .objectPrivileges cmd ← (Advanced.parse sql).toOption | none
  let input := Lean.Json.mkObj [("tables",Lean.Json.arr #[]),("objectOwners",Lean.toJson owners),
    ("privilegeScope",Lean.toJson scope)]
  match (← Scope.check? input.compress cmd 100).result with
  | .ok out => return if out.input.owners == owners then "same" else "write"
  | .error code => return code

private def ownerGrant := "GRANT USAGE ON LANGUAGE custom TO sam"
private def allTables := "GRANT ALL ON ALL TABLES IN SCHEMA warehouse TO PUBLIC WITH GRANT OPTION"

#guard run ownerGrant == some "write"
#guard run ownerGrant {facts with languages := []} == none
#guard run ownerGrant {facts with defaults := []} == none
#guard run ownerGrant {facts with languages := [(18001,false)]} == some "42809"
#guard run ownerGrant {facts with languages := [(18001,true),(18001,false)]} == none
#guard run "GRANT USAGE ON LANGUAGE custom TO PUBLIC WITH GRANT OPTION" == some "0LP01"
#guard run allTables == some "same"
#guard run allTables {facts with relationSchemas := []} == none
#guard run allTables {facts with relationSchemas := [("warehouse",[18002])]} == none

private def item : ObjectOwnerContract.Object :=
  {(default : ObjectOwnerContract.Object) with
   catalog := "pg_class", oid := 18002, schema := some "warehouse", kind := "r",
   name := "item", owner := "alice"}

private def tables := {base with objects := item :: base.objects}
private def catalog := {facts with
    relationSchemas := [("warehouse",[18002])],
    defaults := ("pg_class",18002) :: facts.defaults}

#guard run allTables facts tables == none
#guard run allTables catalog tables == some "0LP01"
#guard run "GRANT ALL ON ALL TABLES IN SCHEMA warehouse TO sam" catalog tables == some "write"
#guard run "GRANT ALL ON ALL SEQUENCES IN SCHEMA warehouse TO sam" catalog tables == some "same"
#guard run "REVOKE SELECT ON ALL TABLES IN SCHEMA warehouse FROM sam" catalog tables == none

example (w : Warning s cmd t) (c : Authority.Completion s.input t) : Authority.Permitted c cmd :=
  w.permits c

example (bad : FieldFailure s cmd rows) (order : rows.Perm (r :: rs)) :
    fieldCode? cmd r = some bad.code ∧ ¬ Valid (OwnerEdits.projection s.input rows) cmd next :=
  ⟨bad.first order,bad.excludes⟩

end SQLean.Tests.PrivilegeScope
