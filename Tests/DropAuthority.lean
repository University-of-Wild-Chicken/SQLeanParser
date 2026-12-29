import SQLean.ObjectDropContract.Lookup

namespace SQLean.Tests.DropAuthority
open Advanced ObjectDropContract

private def guest : ObjectOwnerContract.Role := ⟨"reader",false,false,false,false,[],[]⟩
private def row (cat name : String) (schema : Option String) : ObjectOwnerContract.Object :=
  ⟨cat,42,schema,name,"reader","r",[],none,none,none,false,false,none,false,false⟩
private def base : ObjectOwnerContract.State :=
  ⟨"postgres","reader","reader",[guest],["public"],["public"],[row "pg_class" "t" (some "public")],
   some [("pg_namespace","public"),("pg_class","t")]⟩
private def complete := {base with objects := row "pg_namespace" "public" none :: base.objects}

#guard !Lookup.authority base
#guard Lookup.authority complete
#guard !Lookup.authority {complete with closedNames? := some [("pg_class","t")]}
#guard Lookup.authority {base with roles := [{guest with superuser := true}]}
#guard !Lookup.authority {base with roles := [guest,{guest with name := "admin",superuser := true}]}

example (blocked : BlockedIndex settings cmd) (s : State)
    (active : s.inTransactionBlock = some true) :
    transition s cmd = .error (.sql "25001") :=
  concurrent_blocked active blocked.index

example (c : DropRoutine) :
    c.asRemoval.first.path = c.schema.toList ++ [c.name] ∧
    c.asRemoval.kind = c.kind ∧ c.asRemoval.ifExists = c.ifExists ∧
    c.asRemoval.cascade = c.cascade := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end SQLean.Tests.DropAuthority
