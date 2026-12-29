import SQLean.AdvancedParser
import SQLean.PrivilegeContract.Authority

namespace SQLean.Tests.PrivilegeAuthority
open Advanced PrivilegeContract PrivilegeContract.OwnerEdits PrivilegeContract.Authority

private def role (n : Name) (inherited := false) : ObjectOwnerContract.Role :=
  ⟨n,false,inherited,false,false,[],[]⟩

private def base : Partial.Inventory :=
  {database := "shop", actor := "client", sessionUser := "owner"
   roles := [role "owner",role "client" true,role "store" true,role "staff",
     role "pg_read_all_data",role "pg_write_all_data"]
   searchPath := ["pg_catalog","app"], usableSchemas := ["pg_catalog","app"]
   objects := []
   closedNames? := some [("pg_class","stock"),("pg_namespace","private"),("pg_authid","missing")]}

private def schema : Row :=
  ⟨"pg_namespace",31,none,"private","owner","",[],none,none,none,false,false,none,false,false⟩

private def stock (acl : Option (List Grant)) : Row :=
  ⟨"pg_class",32,some "app","stock","owner","r",[],none,acl,none,false,false,none,false,false⟩

private def reader := (⟨"owner",some "client","SELECT",false⟩ : Grant)
private def seller := (⟨"owner",some "store","UPDATE",true⟩ : Grant)

private def run (grants : Option (List Grant)) (sql : String) (o := base) :
    Option (String × List Entry) := do
  let .objectPrivileges cmd ← (Advanced.parse sql).toOption | none
  let inv := {o with objects := [schema,stock grants]}
  let source := (Lean.Json.mkObj [("tables",Lean.Json.arr #[]),("objectOwners",Lean.toJson inv)]).compress
  let decision ← Authority.check? source cmd
  match decision.decision with
  | .denied code _ => return (code,[])
  | .granted tr => return ("00000",tr.changes)

private def update : Entry := ⟨⟨.table,"stock",some "app"⟩,none,"update",some "staff","store",false⟩

#guard run none "GRANT ALL ON SCHEMA private TO staff" == some ("42501",[])
#guard run none "GRANT ALL ON SCHEMA private TO PUBLIC WITH GRANT OPTION" == some ("42501",[])
#guard (run none "GRANT ALL ON SCHEMA private TO missing").isNone
#guard (run none "GRANT ALL ON stock TO staff").isNone
#guard run (some []) "GRANT ALL ON stock TO staff" == some ("42501",[])
#guard run (some [reader]) "GRANT UPDATE ON stock TO staff" == some ("00000",[])
#guard run (some [reader]) "GRANT ALL ON stock TO PUBLIC WITH GRANT OPTION" == some ("0LP01",[])
#guard run (some [seller]) "GRANT SELECT, UPDATE ON stock TO staff" == some ("00000",[update])
#guard run (some [reader,seller]) "GRANT ALL ON stock TO staff" == some ("00000",[update])
#guard run (some [reader,seller]) "GRANT SELECT ON stock TO staff" == some ("00000",[])
#guard (run (some [{reader with grantable := true},seller]) "GRANT ALL ON stock TO staff").isNone
#guard (run (some [seller]) "GRANT UPDATE (cost) ON stock TO staff").isNone
#guard (run (some [seller]) "GRANT UPDATE ON stock TO staff WITH GRANT OPTION").isNone
#guard (run (some [seller]) "REVOKE UPDATE ON stock FROM staff").isNone
#guard (run (some []) "GRANT ALL ON stock TO staff"
  {base with roles := base.roles.filter (·.name != "pg_read_all_data")}) == some ("42501",[])
#guard (run (some []) "GRANT ALL ON stock TO staff"
  {base with roles := base.roles.filter (·.name != "pg_read_all_data")
             usableSchemas := "private" :: base.usableSchemas}).isNone
#guard (run (some []) "GRANT ALL ON stock TO staff"
  {base with roles := base.roles.map (fun r => if r.name == "pg_write_all_data" then
    {r with inherited := true} else r)}).isNone
#guard run (some []) "GRANT ALL ON stock TO staff"
  {base with roles := base.roles.map (fun r => if r.name == "pg_write_all_data" then
    {r with inherited := true} else r)
             usableSchemas := "private" :: base.usableSchemas} == some ("00000",[])
#guard (run (some []) "GRANT ALL ON stock TO staff"
  {base with roles := base.roles.map (fun r => if r.name == "owner" then
    {r with inherited := true} else r)}).isNone

example (bad : Denied inp cmd t code) (complete : Completion inp t) :
    ¬ Permitted complete cmd := bad.excludes complete

example (tr : Authority.Transition inp cmd t) (complete : Completion inp t) :
    Permitted complete cmd := tr.permitted complete

example (tr : Authority.Transition inp cmd t)
    (missing : ∀ r ∈ tr.requests, ∀ g ∈ (t.state inp).acl,
      available inp.owners g r.privilege = false) : tr.result = inp := tr.no_option missing

example (tr : Authority.Transition inp cmd t) (complete : Completion inp t)
    (e : Entry) (selected : e ∈ tr.changes) :
    complete.member e.grantor = true ∧ ∃ g ∈ complete.acl, g.grantee = some e.grantor ∧
      g.grantable = true ∧ g.privilege = e.privilege := tr.authorized complete selected

example (tr : Authority.Transition inp cmd t) :
    tr.result.relations = inp.relations := tr.columns

end SQLean.Tests.PrivilegeAuthority
