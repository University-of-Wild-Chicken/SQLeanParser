import SQLean.RelationLookup

namespace SQLean.Tests.RelationOwnerLookup
open Advanced RelationLookup SQLean.RelationOwnerLookup

private def rowOf (ns kind : String) (oid : Nat) : ObjectOwnerContract.Object :=
  {(default : ObjectOwnerContract.Object) with catalog := "pg_class", name := "t", owner := "manager", kind, schema := some ns, oid}

private def state : ObjectOwnerContract.State :=
  ⟨"db","a","a",[⟨"a",false,true,true,false,[],[]⟩,⟨"manager",false,true,false,false,[],[]⟩],
    ["pg_catalog","shadow","public"],["shadow","public","pg_catalog"],
    [rowOf "public" "r" 20000,rowOf "shadow" "v" 20001],
    some [("pg_class","t"),("pg_class","u"),("pg_tablespace","cold")]⟩

#guard ObjectOwnerContract.legal state
#guard lookup? state none none "t" == some (some ⟨"shadow","t","v",true,false⟩)
#guard lookup? state (some "db") (some "public") "t" == some (some ⟨"public","t","r",true,false⟩)
#guard lookup? state (some "other") (some "public") "t" == none
#guard lookup? state none none "u" == some none
#guard lookup? state none (some "inaccessible") "u" == none
#guard lookup? state none none "unknown" == none
#guard spaces? state "cold" "cold" == some ([],false)
#guard spaces? state "cold" "unknown" == none

private def decideSetting (a : RelationSetting) :=
  let t := Settings.ownerTarget ⟨"public","t","r",true,true⟩
  (Settings.decide? ⟨.table,false,{name := "t"},[a]⟩ (some t)).map Subtype.val

#guard (decideSetting (.rowSecurity false true) matches some (.edited (.rowSecurity false true)))
#guard (decideSetting (.replicaIdentity .full) matches some (.edited (.identity "f")))
#guard (decideSetting .withoutOids matches some (.edited .unchanged))
#guard (decideSetting (.storage "x" none)).isNone
#guard (decideSetting (.statistics (.named "x") 10)).isNone
#guard (decideSetting (.trigger .all .disabled)).isNone
#guard (decideSetting (.logged true)).isNone

example {α : Type} (missing : lookup? o db schema n = some none) (full : Name → Option α)
    (covers : ∀ ns ∈ path o schema, ∀ r, full ns = some r → (row o ns n).isSome) :
    (path o schema).findSome? full = none := RelationOwnerLookup.no_row missing full covers

end SQLean.Tests.RelationOwnerLookup
