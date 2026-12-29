import SQLean.RoleContract.CreationJson

namespace SQLean.Tests.RoleCreation
open Advanced RoleContract RoleContract.Creation

private def p : Plan := ⟨.user,"u",[(.inheritRole,false),(.createdb,true)]⟩
private def admin : Entry := ⟨"a",[.superuser],true,false,true,none,none⟩
private def manager : Entry := ⟨"m",[.createrole,.createdb],false,false,true,none,none⟩
private def s : State := ⟨⟨["a","m"],"a","a",true,["a"],[]⟩,⟨"a",[admin,manager],none,none,none⟩⟩

#guard s.wellFormed
#guard p.entry.flags == [.createdb,.login]
#guard (check? none p.command).isSome
#guard (check? (some s.schema) p.command).isNone
#guard (effect p s admin).any fun out => out.schema.roles == ["a","m","u"]
#guard (effect p s manager).isNone
#guard (effect {p with name := "a"} s admin).isNone
#guard (effect {p with name := "pg_private"} s admin).isNone
#guard (check? none {p with options := [(.login,false),(.login,true)]}.command).isNone
#guard (check? (some s.schema) ⟨.role,.drop "u" false⟩).isSome
#guard (check? (some s.schema) ⟨.role,.drop "u" true⟩).isNone
#guard (check? none ⟨.role,.drop "u" false⟩).isNone

end SQLean.Tests.RoleCreation
