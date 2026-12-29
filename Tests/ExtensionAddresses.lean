import SQLean.ExtensionContract.Addresses

namespace SQLean.Tests.ExtensionAddresses
open Advanced ExtensionContract ExtensionContract.Addresses

private def installed : Installed :=
  ⟨"tools","alice","app","1",true,[],some "old",[]⟩

private def rel (schema owner : String) (oid : Nat) : Member :=
  ⟨⟨.pgClass,oid,"t",some schema,some owner,some "r",[⟨"x",2⟩]⟩,none,[],[]⟩

private def state : State :=
  ⟨"db","alice",false,false,[],["app","public","denied"],some "app",["app","public"],
    ["app","public"],[],[],[installed],["t"],[rel "public" "bob" 30001,rel "app" "alice" 30002]⟩
private def column : CommentContract.Ref := ⟨"t",none,none,some "x"⟩

#guard legal state
#guard authority state "tools" == some true
#guard blocked (authority state "missing") == some "42704"
#guard blocked (authority {state with actor := "bob"} "tools") == some "42501"
#guard blocked (authority {state with actor := "bob",ownedRoles := ["alice"]} "tools") == none
#guard (describe state "tools" (some "")).installed == [{installed with comment := none}]
#guard (describe state "tools" (some "after")).installed == [{installed with comment := some "after"}]
#guard Relation.check state .column column matches some (.write ⟨.pgClass,30002,2⟩)
#guard Relation.check state .column {column with schema := some "public"} matches some (.reject "42501")
#guard Relation.check state .column {column with column := some "gone"} matches some (.reject "42703")
#guard Relation.check state .column {column with schema := some "denied"} matches some (.reject "42501")
#guard Relation.check state .column {column with schema := some "absent"} matches some (.reject "3F000")
#guard Relation.check state .column {column with schema := some "absent",database := some "other"}
  matches some (.reject "0A000")
#guard Relation.check state .column {column with column := some "ctid"} |>.isNone
#guard Relation.check state .index {column with column := none} matches some (.reject "42809")

example (same : Agrees state f "missing") :
    ¬ Nonempty (CatalogObjectContract.Certificate (some f)
      (.extensionMember "missing" true (.named .language ["plpgsql"]))) :=
  member_excluded (code := "42704") same rfl

end SQLean.Tests.ExtensionAddresses
