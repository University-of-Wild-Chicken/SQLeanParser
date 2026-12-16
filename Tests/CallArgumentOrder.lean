import SQLean.CallContract.Spec

namespace SQLean.Tests.CallArgumentOrder
open CallContract CallContract.ArgumentAnalysis

example : Fails (fun _ => true)
    [.literal (.int 1), .isNull .setToDefault false] .defaultValue :=
  .later (by decide) (.here rfl (by simp [operand]))

example : Fails (fun _ => true)
    [.binary .and (.literal (.int 1)) (.isNull .setToDefault false)] .logicalType :=
  .here (by decide) (by simp [operand])

example : Fails (fun _ => true) [.column none "flag" none] .column :=
  .here (by decide) (by simp [operand])

example : first (fun n => n != "flag") (.column none "flag" none) = none := by decide

example : (check? (fun _ => true) [.parameter (.numbered 1), .setToDefault]).isNone = true := rfl

end SQLean.Tests.CallArgumentOrder
