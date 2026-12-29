import SQLean.AdvancedParser
import SQLean.PrivilegeContract.OwnerRevocations

namespace SQLean.Tests.OwnerRevocations
open Advanced PrivilegeContract PrivilegeContract.OwnerEdits

private def role (n : Name) : ObjectOwnerContract.Role :=
  ⟨n,false,false,false,false,[],[]⟩

private def rel (oid : Nat) (name kind : Name) : Row :=
  ⟨"pg_class",oid,some "app",name,"owner",kind,[],none,
   some [⟨"owner",some "owner","SELECT",true⟩],none,false,false,none,false,false⟩

private def owners : Partial.Inventory :=
  { database := "shop", actor := "owner", sessionUser := "client"
    roles := [role "owner",role "client"]
    searchPath := ["pg_catalog","app"], usableSchemas := ["pg_catalog","app"]
    objects := [rel 51 "items" "r",rel 52 "counter" "S",rel 53 "prices" "v"]
    closedNames? := some [("pg_class","items"),("pg_class","counter"),("pg_class","prices"),
      ("pg_class","absent"),("pg_authid","gone")] }

private def source := (Lean.Json.mkObj [("tables",Lean.Json.arr #[]),
  ("objectOwners",Lean.toJson owners)]).compress

private def parse (text : String) : Option ObjectPrivileges := do
  let .objectPrivileges cmd ← (Advanced.parse text).toOption | none
  return cmd

private def action (text : String) : Option ColumnEffect := do
  (← check? source (← parse text) 100).columnEffect?

private def issue (text : String) : Option String := do
  return (← reject? ⟨owners,none⟩ (← parse text)).reason.1

private def grant (column recipient : Option Name) (option : Bool) : Entry :=
  ⟨⟨.table,"items",some "app"⟩,column,"select",recipient,"owner",option⟩

private def held := grant (some "price") (some "owner") true
private def visible := grant (some "price") none false
private def option := grant (some "price") (some "owner") false
private def client := grant (some "price") (some "client") true
private def prior := [held,visible,client]

#guard (action "REVOKE ALL ON items FROM CURRENT_USER CASCADE").map (·.apply prior) ==
  some [visible,client]
#guard (action "REVOKE GRANT OPTION FOR SELECT ON items FROM CURRENT_ROLE RESTRICT").map
  (·.apply prior) == some [option,visible,client]
#guard (action "REVOKE SELECT ON items FROM PUBLIC, owner").map (·.apply prior) == some [client]
#guard (action "REVOKE SELECT (ctid) ON items FROM owner").map (·.apply prior) == some prior
#guard (action "REVOKE ALL (last_value) ON counter FROM PUBLIC").isSome
#guard (action "REVOKE ALL ON items FROM SESSION_USER").isNone
#guard (action "REVOKE SELECT ON items FROM owner,client CASCADE").isNone
#guard (action "REVOKE SELECT (ctid) ON prices FROM PUBLIC").isNone
#guard (action "REVOKE SELECT (price) ON items FROM owner").isNone
#guard (action "REVOKE SELECT ON unknown,items FROM owner").isNone

#guard issue "GRANT SELECT (missing), USAGE ON items TO PUBLIC" == some "0LP01"
#guard issue "GRANT SELECT (missing), nonsense (ctid) ON counter TO PUBLIC" == some "42703"
#guard issue "GRANT nonsense (ctid), SELECT (missing) ON counter TO PUBLIC" == some "42601"
#guard issue "GRANT SELECT (ctid), DELETE (missing) ON items TO PUBLIC" == some "0LP01"
#guard issue "GRANT UPDATE (missing) ON counter TO PUBLIC" == some "42703"
#guard issue "GRANT SELECT (xmax) ON items TO PUBLIC WITH GRANT OPTION" == some "0LP01"
#guard issue "GRANT DELETE (ctid) ON items,absent TO gone" == some "42P01"
#guard issue "GRANT DELETE (ctid) ON items TO gone" == some "42704"
#guard (issue "GRANT SELECT (price), DELETE (ctid) ON items TO owner").isNone
#guard (issue "GRANT SELECT (ctid), DELETE (price) ON prices TO owner").isNone

#guard issue "GRANT nonsense (n), SELECT ON items TO PUBLIC WITH GRANT OPTION" == some "0LP01"
#guard issue "GRANT SELECT, nonsense (n) ON items TO PUBLIC" == some "42601"
#guard issue "GRANT UPDATE, SELECT (absent) ON counter TO PUBLIC WITH GRANT OPTION" == some "0LP01"
#guard issue "GRANT INSERT, SELECT (absent) ON counter TO PUBLIC WITH GRANT OPTION" == some "42703"
#guard issue "GRANT RULE, nonsense (n) ON items TO PUBLIC WITH GRANT OPTION" == some "42601"
#guard issue "GRANT SELECT, nonsense (n) ON items TO gone, PUBLIC WITH GRANT OPTION" == some "42704"

example (bad : RelationOption inp cmd) : ¬ Valid s cmd after := bad.excludes

example (t : Transition src cmd) (action : t.columnEffect? = some effect)
    (profile : Completion (projection t.input t.selected) s cmd) :
    ∃ out, Valid s cmd out ∧ (part false out.acl).Perm t.next.acl ∧
      part true out.acl = effect.apply (part true s.acl) :=
  t.complete_revoke action profile

example (bad : SelectionError inp cmd) (allNames : bad.first.columns = names cmd.privileges)
    (seen : grantTarget s .table bad.ref = some {bad.first with columns := cols}) :
    ¬ Valid s cmd after :=
  bad.excludes_any_columns allNames seen

end SQLean.Tests.OwnerRevocations
