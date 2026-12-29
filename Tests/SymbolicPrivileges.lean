import SQLean.AdvancedParser
import SQLean.PrivilegeContract.Symbolic
import SQLean.PrivilegeContract.Authority

namespace SQLean.Tests.SymbolicPrivileges
open Advanced PrivilegeContract PrivilegeContract.OwnerEdits PrivilegeContract.Symbolic

private def role (n : Name) : ObjectOwnerContract.Role :=
  ⟨n,false,n == "maker",false,false,[],[]⟩

private def row (cat n : Name) : Row :=
  ⟨cat,31,none,n,"maker","",[],none,none,none,false,false,none,false,false⟩

private def ns := row "pg_namespace" "private"
private def field := {row "pg_type" "tag" with schema := some "app",kind := "e"}
private def summary (target : Row) : Partial.Inventory :=
  {database := "shop", actor := "maker", sessionUser := "maker"
   roles := [role "maker",role "buyer",role "seller"]
   searchPath := ["pg_catalog","app"], usableSchemas := ["pg_catalog","app"]
   objects := [target]
   closedNames? := some [(target.catalog,target.name),("pg_authid","absent")]}

private def run (target : Row) (sql : String) (acl : List Entry := []) :
    Option (String × List Entry) := do
  let .objectPrivileges cmd ← (Advanced.parse sql).toOption | none
  let source := (Lean.Json.mkObj [("tables",Lean.Json.arr #[]),("objectOwners",Lean.toJson (summary target))]).compress
  if (Symbolic.badOption? source cmd).isSome then return ("0LP01",acl)
  let result ← Symbolic.check? source cmd 100
  return ("00000",result.apply acl)

private def usage (recipient : Option Name) (option := false) : Entry :=
  ⟨⟨.schema,"private",none⟩,none,"usage",recipient,"maker",option⟩

private def buyer := usage (some "buyer")
private def issuer := usage (some "maker") true
private def pub := usage none

#guard run ns "GRANT USAGE ON SCHEMA private TO buyer" == some ("00000",[buyer])
#guard run ns "GRANT USAGE ON SCHEMA private TO buyer" [pub] == some ("00000",[pub,buyer])
#guard run ns "GRANT USAGE ON SCHEMA private,private TO buyer WITH GRANT OPTION" [buyer,pub] ==
  some ("00000",[{buyer with grantable := true},pub])
#guard run ns "REVOKE GRANT OPTION FOR USAGE ON SCHEMA private FROM CURRENT_ROLE" [buyer,issuer] ==
  some ("00000",[buyer,{issuer with grantable := false}])
#guard run ns "REVOKE ALL ON SCHEMA private FROM CURRENT_USER,PUBLIC CASCADE" [pub,buyer,issuer] ==
  some ("00000",[buyer])
#guard run ns "GRANT ALL ON SCHEMA private TO PUBLIC WITH GRANT OPTION" == some ("0LP01",[])
#guard run field "REVOKE USAGE ON TYPE app.tag FROM PUBLIC" == some ("00000",[])
#guard run {field with kind := "d"} "GRANT USAGE ON TYPE tag TO buyer" ==
  some ("00000",[{buyer with object := ⟨.domain,"tag",some "app"⟩}])
#guard run {field with kind := "c",relationRow := true} "GRANT ALL ON TYPE tag TO CURRENT_ROLE" ==
  some ("00000",[⟨⟨.typeName,"tag",some "app"⟩,none,"usage",some "maker","maker",false⟩])
#guard (run {field with implicitArray := true} "GRANT USAGE ON TYPE tag TO buyer").isNone
#guard (run {ns with owner := "seller"} "GRANT USAGE ON SCHEMA private TO buyer").isNone
#guard (run {ns with acl := some []} "GRANT USAGE ON SCHEMA private TO buyer").isNone
#guard (run ns "GRANT USAGE ON SCHEMA private TO absent, PUBLIC WITH GRANT OPTION").isNone
#guard (run ns "REVOKE ALL ON SCHEMA private FROM buyer").isNone
#guard (run ns "GRANT ALL ON SCHEMA private,unspecified TO CURRENT_ROLE").isNone
#guard (run (row "pg_language" "do_it") "GRANT ALL ON LANGUAGE do_it TO CURRENT_ROLE").isNone
#guard run (row "pg_tablespace" "pg_global") "GRANT ALL ON TABLESPACE pg_global TO CURRENT_ROLE" ==
  some ("00000",[⟨⟨.tablespace,"pg_global",none⟩,none,"create",some "maker","maker",false⟩])

example (action : Action source cmd) (given : Symbolic.Completion action.base acl) :
    Valid {action.base with acl} cmd {action.base with acl := action.apply acl} := action.complete given

example (action : Action source cmd) (given : Symbolic.Completion action.base acl)
    (ok : Valid {action.base with acl} cmd out) : out.acl = action.apply acl := action.unique given ok

example (action : Action source cmd) (h : a.Perm b) :
    (action.apply a).Perm (action.apply b) := action.perm h

example (action : Action source cmd) (old : e ∈ acl)
    (other : ∀ r ∈ action.requests, affected r e = false) :
    e ∈ action.apply acl := action.preserve _ old other

example (h : BadOption source cmd) : ¬ Valid {h.base with acl} cmd out := h.excludes

example (c : Authority.Completion inp t) (witness : Authority.restrictedSchema inp.owners = true) :
    c.member "pg_read_all_data" = false ∧ c.member "pg_write_all_data" = false := by
  have absent : ["pg_read_all_data","pg_write_all_data"].any c.member = false := c.no_data_role witness
  simpa [List.any_cons] using absent

end SQLean.Tests.SymbolicPrivileges
