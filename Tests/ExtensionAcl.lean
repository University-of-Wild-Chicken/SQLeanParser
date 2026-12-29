import SQLean.ExtensionContract.Placement

namespace SQLean.Tests.ExtensionAcl
open ExtensionContract ExtensionContract.NamespaceAcl ExtensionContract.Placement

#guard entry? "=C/owner" == some ⟨none,"owner",false,true⟩
#guard entry? "PUBLIC=U/owner" == some ⟨some "PUBLIC","owner",true,false⟩
#guard entry? "\"a=b/c\"\"d\"=U*C*/\"x/y\"" == some ⟨some "a=b/c\"d","x/y",true,true⟩
#guard (entry? "=C*/owner").isNone
#guard (entry? "r=U/x/y").isNone
#guard (entry? "r=UCC/x").isNone
#guard (entry? "\"r=U/x").isNone

private def actor : State :=
  {(default : State) with actor := "owner", superuser := false, ownedRoles := ["parent"]}
private def space : Member :=
  {(default : Member) with object := {(default : CommentContract.Object) with
    catalog := .pgNamespace, name := "dst", owner := some "owner"}}
private def acl (items : List String) := {space with acl := [⟨0,items⟩]}
#guard fromMember actor space == some true
#guard fromMember actor (acl []) == some false
#guard fromMember actor (acl ["=U/owner","parent=C*/owner"]) == some true
#guard fromMember actor (acl ["=U/owner","PUBLIC=C/owner"]) == some false
#guard fromMember actor (acl ["=C/owner"]) == some true
#guard fromMember actor (acl ["unknown"]) == none
#guard create? actor "dst" == none
#guard create? {actor with superuser := true} "dst" == some true

end SQLean.Tests.ExtensionAcl
