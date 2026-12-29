import SQLean.RoleContract.RemovalJson

namespace SQLean.Tests.RoleRemoval
open Advanced RoleContract RoleContract.Removal

private def p : Plan := ⟨.user,"peer",false⟩
private def login : Entry := ⟨"admin",[.createrole],false,false,true,none,none⟩
private def peer : Entry := ⟨"peer",[],true,true,true,none,none⟩
private def schema : SchemaContract.Context :=
  ⟨["admin","peer"],"admin","admin",false,["admin"],[]⟩
private def s : State := ⟨schema,⟨"admin",[login,peer],none,none,none⟩⟩
private def dependency : Membership := ⟨"other","admin","peer",false,true,false⟩
private def member : Membership := ⟨"peer","admin","other",true,true,true⟩
private def g : MembershipGraph := ⟨[member],["peer"],"other",[],false⟩

#guard s.wellFormed
#guard (check? p.command).isSome
#guard (effect p s login).any fun out => out.roles.entries == [login]
#guard (effect p s {login with flags := []}).isNone
#guard (effect {p with name := "missing"} s login).isNone
#guard effect {p with name := "missing", ifExists := true} s login == some s
#guard (effect {p with name := "missing", ifExists := true} s {login with flags := []}).isNone
#guard (effect {p with name := "admin"} s login).isNone
#guard (exclude? schema {p with name := "admin"}.command).isSome
#guard (exclude? {schema with namespaces := [⟨"owned","peer"⟩]} p.command).isSome
#guard (exclude? schema p.command).isNone
#guard (detach g "peer").edges.isEmpty
#guard releasable g "peer"
#guard !releasable {g with edges := [dependency,member]} "peer"
#guard !releasable {g with objectClear := []} "peer"

end SQLean.Tests.RoleRemoval
