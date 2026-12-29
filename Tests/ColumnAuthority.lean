import SQLean.AdvancedParser
import SQLean.PrivilegeContract.ColumnAuthority

namespace SQLean.Tests.ColumnAuthority
open Advanced PrivilegeContract PrivilegeContract.OwnerEdits PrivilegeContract.ColumnAuthority

private def role (n : Name) (inherited := false) : ObjectOwnerContract.Role :=
  ⟨n,false,inherited,false,false,[],[]⟩

private def base : Partial.Inventory :=
  {database := "shop", actor := "clerk", sessionUser := "owner"
   roles := [role "owner", role "clerk" true, role "store" true, role "writer" true, role "staff",
     role "pg_read_all_data",role "pg_write_all_data"]
   searchPath := ["pg_catalog","app"], usableSchemas := ["pg_catalog","app"]
   objects := []
   closedNames? := some [("pg_class","stock")]}

private def stock (acl : Option (List Grant)) : Row :=
  ⟨"pg_class",32,some "app","stock","owner","r",[],none,acl,none,false,false,none,false,false⟩

private def readCol : Grant := ⟨"owner",some "store","SELECT",true⟩
private def writeCol : Grant := ⟨"owner",some "writer","UPDATE",true⟩
private def editCol : Grant := ⟨"owner",some "clerk","UPDATE",true⟩
private def gift : Grant := ⟨"store",some "staff","SELECT",true⟩
private def record (a b : List Grant) (acl : Option (List Grant)) : OwnerEdits.Relation :=
  ⟨32,acl.isNone,[⟨"sku",a⟩,⟨"cost",b⟩] ++ systemAttributes.map (fun n => ⟨n,[]⟩)⟩

private def run (a b : List Grant) (sql : String) (acl : Option (List Grant) := none) :
    Option (String × List Name) := do
  let .objectPrivileges cmd ← (Advanced.parse sql).toOption | none
  let inv := {base with objects := [stock acl]}
  let source := (Lean.Json.mkObj [("tables",Lean.Json.arr #[]),("objectOwners",Lean.toJson inv),
    ("relationAclColumns",Lean.toJson [record a b acl])]).compress
  match (← ColumnAuthority.check? source cmd).result with
  | .error code => return (code,[])
  | .ok (_,_,entries) => return ("00000",entries.map (·.grantor))

private def give := "GRANT SELECT (sku) ON stock TO staff"
private def option := give ++ " WITH GRANT OPTION"
private def mixed := "GRANT SELECT (sku),UPDATE (sku) ON stock TO staff"
private def revoke := "REVOKE GRANT OPTION FOR SELECT (sku) ON stock FROM staff"
#guard run [] [] give == some ("42501",[])
#guard run [] [readCol] give == some ("42501",[])
#guard run [readCol] [] give == some ("00000",["store"])
#guard run [readCol] [] option == some ("00000",["store"])
#guard run [readCol] [] "GRANT SELECT (sku) ON stock TO store WITH GRANT OPTION" == some ("0LP01",[])
#guard run [] [] option (some [readCol]) == some ("0LP01",[])
#guard run [] [] give (some [readCol]) == some ("00000",["store"])
#guard run [readCol] [writeCol] "GRANT SELECT (sku),UPDATE (cost) ON stock TO staff"
  == some ("00000",["store","writer"])
#guard run [readCol] [] "GRANT SELECT (sku,cost) ON stock TO staff" == some ("42501",[])
#guard run [{readCol with grantable := false}] [] give == some ("00000",[])
#guard run [readCol,writeCol] [] mixed == none
#guard run [readCol,editCol] [] mixed == some ("00000",["clerk"])
#guard run [readCol,{writeCol with grantee := some "store"},editCol] [] mixed
  == some ("00000",["store","store"])
#guard run [editCol,{gift with grantor := "clerk",privilege := "UPDATE"}] []
  "GRANT UPDATE (sku) ON stock TO CURRENT_ROLE WITH GRANT OPTION" == some ("0LP01",[])
#guard run [readCol,gift] [] "REVOKE ALL (cost,sku) ON stock FROM staff" == some ("42501",[])
#guard run [readCol,gift] [] revoke == some ("00000",["store"])
#guard run [readCol,gift,{gift with grantor := "staff",grantee := none,grantable := false}] [] revoke == none
#guard run [] [] "GRANT SELECT (missing) ON stock TO staff" == some ("42703",[])
#guard run [] [] "GRANT DELETE (sku) ON stock TO staff" == some ("0LP01",[])

example (a : best o acl requests c x = true) (b : best o acl requests c y = true) :
    x = y := best.unique a b

example {q : Request s cmd} (p : Plan q) (c : Authority.Completion s.input q.t)
    (seen : n ∈ q.cols) : ordinary c.acl c.member n = true := p.permitted c seen

end SQLean.Tests.ColumnAuthority
