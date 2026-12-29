import SQLean.AdvancedParser
import SQLean.PrivilegeContract.OwnerEdits

namespace SQLean.Tests.OwnerEdits
open Advanced PrivilegeContract PrivilegeContract.OwnerEdits

private def actor (name : Name) : ObjectOwnerContract.Role :=
  ⟨name,false,false,false,false,[],[]⟩

private def owned (name : Name) (oid : Nat) (kind : String) : Row :=
  ⟨"pg_class",oid,some "app",name,"owner",kind,[],none,none,none,false,false,none,false,false⟩

private def owners : Partial.Inventory :=
  { database := "db", actor := "owner", sessionUser := "client", roles := [actor "owner",actor "client"]
    searchPath := ["pg_catalog","app"], usableSchemas := ["pg_catalog","app"]
    objects := [owned "items" 51 "r",owned "seq" 52 "S"]
    closedNames? := some [("pg_class","items"),("pg_class","seq"),("pg_class","missing"),("pg_authid","gone")] }

private def tableDetails : Relation :=
  ⟨51,true,(systemAttributes ++ ["n"]).map fun n => ⟨n,[]⟩⟩

private def sequenceDetails : Relation :=
  ⟨52,true,sequenceAttributes.map fun n =>
    ⟨n,if n == "last_value" || n == "xmax" then [⟨"owner",some "client","SELECT",true⟩] else []⟩⟩

private def input : Input := ⟨owners,some [tableDetails,sequenceDetails]⟩

private def source (inp : Input) :=
  (Lean.Json.mkObj ([("tables",Lean.Json.arr #[]),("objectOwners",Lean.toJson inp.owners)] ++
    inp.relations.toList.map fun rs => ("relationAclColumns",Lean.toJson rs))).compress

private def sql (text : String) : Option ObjectPrivileges := do
  let .objectPrivileges cmd ← (Advanced.parse text).toOption | none
  return cmd

private def run (text : String) (inp : Input := input) : Option Input := do
  return (← check? (source inp) (← sql text) 100).output

private def reason (text : String) (inp : Input := input) : Option String := do
  return (← reject? inp (← sql text)).reason.1

private def columns (text : String) (oid : Nat) : Option (List (Name × Grant)) := do
  let row ← relation (← run text) oid
  return row.columns.flatMap (fun c => c.acl.map (c.name,·))

#guard input? (source input) == some input
#guard (input? (source {input with relations := some [tableDetails,tableDetails]})).isNone
#guard (input? (source {input with relations := some [{sequenceDetails with defaultAcl := false}]})).isNone
#guard (input? (source {input with relations := some [{tableDetails with columns := []}]})).isNone
#guard (input? (source {input with relations := some [{sequenceDetails with oid := 53}]})).isNone
#guard (run "REVOKE SELECT ON seq FROM client" ⟨owners,none⟩).isNone
#guard (run "GRANT SELECT(n) ON items TO PUBLIC" ⟨owners,none⟩).isNone
#guard (run "GRANT SELECT(n) ON items TO absent").isNone
#guard columns "REVOKE ALL ON TABLE seq FROM client CASCADE" 52 == some []
#guard columns "REVOKE SELECT ON SEQUENCE seq FROM client" 52 == some []
#guard columns "REVOKE GRANT OPTION FOR SELECT ON seq FROM client" 52 ==
  some [("xmax",⟨"owner",some "client","SELECT",false⟩),("last_value",⟨"owner",some "client","SELECT",false⟩)]
#guard columns "REVOKE SELECT(xmax) ON seq FROM client" 52 ==
  some [("last_value",⟨"owner",some "client","SELECT",true⟩)]
#guard columns "GRANT SELECT(xmax) ON items,seq TO PUBLIC" 51 ==
  some [("xmax",⟨"owner",none,"SELECT",false⟩)]
#guard columns "GRANT ALL(n) ON items TO PUBLIC" 51 ==
  some (columnMask.map fun p => ("n",⟨"owner",none,p.toUpper,false⟩))
#guard (run "GRANT SELECT (n) ON items TO PUBLIC").map (·.owners.objects) == some owners.objects
#guard (run "GRANT SELECT ON items TO PUBLIC").any (fun out =>
  out.owners.objects.head?.any (·.acl.isSome) && (relation out 51).any (!·.defaultAcl))
#guard reason "GRANT SELECT(n) ON seq TO client" ⟨owners,none⟩ == some "42703"
#guard reason "GRANT SELECT(n) ON seq TO gone" == some "42704"
#guard reason "GRANT SELECT(n) ON seq,missing TO gone" == some "42P01"
#guard reason "GRANT SELECT(n) ON seq TO PUBLIC WITH GRANT OPTION" == some "42703"
#guard reason "GRANT SELECT(n) ON items TO PUBLIC WITH GRANT OPTION" == some "0LP01"
#guard reason "GRANT SELECT(n) ON SEQUENCE seq TO client" == some "0LP01"
#guard reason "GRANT USAGE ON items TO client" == some "0LP01"
#guard (reason "GRANT USAGE ON seq TO client").isNone
#guard reason "GRANT ALL ON SEQUENCE items TO client" == some "42809"
#guard (reason "GRANT SELECT(n) ON seq,unregistered TO gone").isNone
#guard (reason "GRANT SELECT(n) ON seq TO gone GRANTED BY unregistered").isNone
#guard (reason "GRANT SELECT(n) ON items,seq TO client").isNone

example (a b : Transition src cmd) :
    (projection a.output a.result).acl.Perm (projection b.output b.result).acl := a.permutation b

example (bad : SelectionError inp cmd) (known : grantTarget s .table bad.ref = some bad.first) :
    ¬ Valid s cmd after := bad.excludes known

example (bad : PublicOption inp cmd) : ¬ Valid (projection inp bad.selected) cmd after := bad.excludes

end SQLean.Tests.OwnerEdits
