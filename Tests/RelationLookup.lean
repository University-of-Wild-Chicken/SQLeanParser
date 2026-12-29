import SQLean.RelationLookup
namespace SQLean.Tests.RelationLookup
open SQLean.RelationLookup

#guard Alter.first .table true none [] == some .skipped
#guard Alter.first .table false none [] == some (.rejected "42P01")
#guard Alter.first .table false (some ⟨"r",false,none⟩) [] == some (.rejected "42501")
#guard Alter.first .index false (some ⟨"r",true,none⟩) [] == some (.rejected "42809")
#guard Alter.first .index false (some ⟨"r",false,none⟩) [] == none
#guard Alter.move ["archive"] true "archive" "archive" [.currentRole] == some .unchanged
#guard Alter.move ["archive"] false "archive" "archive" [.currentRole] == none
#guard Alter.move ["archive"] true "old" "archive" [] == some (.rejected "42704")
#guard Alter.move ["pg_global"] true "pg_global" "pg_global" [] == some (.rejected "22023")

private def target : Settings.Target := ⟨"public","t","r",true,true,true,true,[("k",3)],none,none⟩
#guard (Settings.steps? target [.logged true,.statistics (.named "k") 20000]).isSome
#guard (Settings.steps? target [.logged true,.storage "missing" none]).isSome
#guard (Settings.steps? target [.logged true,.storage "k" none]).isSome
#guard (Settings.steps? target [.logged true,.compression "ctid" none]).isNone
#guard (Settings.steps? {target with permanent := false} [.logged true]).isNone
#guard (Settings.steps? target [.logged false,.logged true]).isNone

private def heap : Alter.Target := ⟨"r",true,some ["i"]⟩
#guard Alter.first .table false (some heap) [.dropExpression "y" true] == some (.rejected "42703")
#guard Alter.first .table false (some heap) [.changeIdentity "i" []] == none
#guard Alter.first .table false (some heap) [.dropIdentity "xmin" true] == none
#guard (Settings.steps? target [.compression "k" none]).isSome
#guard (Settings.steps? target [.storage "k" (some "main")]).isNone
#guard (Settings.steps? target [.trigger .all .disabled]).isSome
#guard (Settings.steps? {target with superuser := false} [.trigger .all .disabled]).isNone
#guard (Settings.steps? target [.rule "r" .origin]).isNone
#guard (Settings.triggerResult [("t",true)] false .all .disabled matches .failed .privilege)
#guard (Settings.triggerResult [("t",true)] false .user .disabled matches .edited _)
#guard (Settings.triggerResult [] true (.named "t") .origin matches .failed .unknown)
#guard (Settings.ruleResult ["r"] "r" .replica matches .edited (.rule "r" .replica))
#guard (Settings.ruleResult ["r"] "s" .replica matches .failed .unknown)

end SQLean.Tests.RelationLookup
