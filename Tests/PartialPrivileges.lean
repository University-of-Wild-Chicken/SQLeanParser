import SQLean.PrivilegeContract.Partial
import SQLean.RoleContract.Owners

namespace SQLean.Tests.PartialPrivileges
open Advanced PrivilegeContract PrivilegeContract.Partial

private def relation : ObjectOwnerContract.Object :=
  ⟨"pg_class",20001,some "app","item","owner","r",[],none,some [],none,false,false,none,false,false⟩

private def actor (name : Name) : ObjectOwnerContract.Role :=
  ⟨name,false,false,false,false,[],[]⟩

private def owners : Inventory :=
  { database := "db", actor := "owner", sessionUser := "client", roles := [actor "owner",actor "client"]
    searchPath := ["pg_catalog","app"], usableSchemas := ["pg_catalog","app"], objects := [relation]
    closedNames? := some [("pg_class","item"),("pg_class","missing"),("pg_authid","gone"),
      ("pg_namespace","missing")] }

private def grantTo (names : List Name) (recipient : SchemaRole := .currentUser) : ObjectPrivileges :=
  ⟨.grant false,.listed [⟨"select",[]⟩],.objects .table (names.map fun n => { name := n }),[recipient],none⟩

private def failure (cmd : ObjectPrivileges) : Option String :=
  (first? owners cmd (probes cmd)).map Subtype.val

#guard ObjectOwnerContract.legal owners
#guard failure (grantTo ["item","missing"] (.named "gone")) == some "42P01"
#guard failure (grantTo ["item"] (.named "gone")) == some "42704"
#guard failure {grantTo ["missing"] with grantor := some .sessionUser} == some "0A000"
#guard failure {grantTo ["missing"] with grantor := some (.named "gone")} == some "42704"
#guard failure {grantTo ["item"] with targets := .inSchemas false ["app","missing"]} == some "3F000"
#guard failure {grantTo ["item"] with privileges := .listed [⟨"connect",[]⟩]} == some "0LP01"
private def seq : ObjectPrivileges :=
  {grantTo ["item"] with targets := .objects .sequence [{name := "item"}]}

#guard failure seq == some "42809"
#guard failure {seq with grantees := [.named "gone"]} == some "42704"
#guard failure {seq with privileges := .listed [⟨"connect",[]⟩]} == some "0LP01"
#guard (failure (grantTo ["pending","missing"])).isNone
#guard (failure {grantTo ["missing"] with grantor := some (.named "pending")}).isNone
#guard (failure {grantTo ["item"] with grantees := [.named "pending",.named "gone"]}).isNone
#guard (failure {grantTo ["item"] with targets := .inSchemas false ["pg_temp","missing"]}).isNone

private def source (obj : ObjectOwnerContract.Object) :=
  (Lean.Json.mkObj [("tables",Lean.Json.arr #[]),
    ("objectOwners",Lean.toJson {owners with objects := [obj]})]).compress

#guard ((grant? (source relation) (grantTo ["item"] .publicRole) 1).map (·.output)) ==
  some [{relation with acl := some [⟨"owner",none,"SELECT",false⟩]}]
#guard (grant? (source {relation with acl := none}) (grantTo ["item"]) 1).isNone
#guard (grant? (source relation) {grantTo ["item"] with edit := .revoke false false} 1).isNone
#guard (grant? (source relation) {grantTo ["item"] with privileges := .all ["col"]} 1).isNone
#guard (grant? (source relation) (grantTo ["item"]) 0).isNone

example (r : Refusal src cmd) (h : Agrees r.owners s) : ¬ Nonempty (Certificate (some s) cmd) :=
  r.excludes h

example (r : Refusal src cmd) (other : Reject r.owners cmd (probes cmd) code) : r.code = code :=
  r.failure.unique other

example (g : Granted src cmd) (row : ObjectOwnerContract.Object) (mem : row ∈ g.owners.objects)
    (other : row.catalog ≠ g.object.catalog) : row ∈ g.output :=
  g.unchanged row mem (by simp [other])

end SQLean.Tests.PartialPrivileges
