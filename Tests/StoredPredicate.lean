import SQLean.StoredPredicate
import SQLean.RoutineContract.SettingStack

namespace SQLean.Tests.StoredPredicate
open Advanced
open SQLean.StoredPredicate
open RoutineContract.SettingStack

example : Misplaced (.unary .not (.pattern .setToDefault .null true)) :=
  .negated .like

example : Misplaced (.unary .not (.inList .setToDefault [.literal (.int 2)])) :=
  .negated .inList

example {cmd : PolicyDDL} (h : cmd.checkExpr = some (.unary .not (.isNull .setToDefault true))) :
    ¬ Nonempty (RowPolicyContract.Certificate p tables state policies cmd composites) :=
  RowPolicyContract.impossible_check h (.negated .nullTest)

example {cmd : TriggerDefinition} (h : cmd.condition = some (.expression (.binary .eq .setToDefault .null))) :
    ¬ Nonempty (TriggerContract.Certificate p tables state cmd) :=
  TriggerContract.not_certified_of_misplaced h .binary

example : release (write (write ⟨"1MB",none⟩ .session "2MB") .localScope "3MB")
    ⟨"10MB","9MB","8MB"⟩ = ⟨"3MB","2MB","8MB"⟩ := rfl

example : release (write ⟨"1MB",none⟩ .localScope "2MB")
    ⟨"10MB","9MB","8MB"⟩ = ⟨"10MB","9MB","8MB"⟩ := rfl

end SQLean.Tests.StoredPredicate
