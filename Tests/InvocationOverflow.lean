import SQLean.PLpgSQL.InvocationFlow

namespace SQLean.Tests.InvocationOverflow
open Advanced PLpgSQL PLpgSQL.InvocationFlow

private def x : Advanced.Expr := .column none "x" none
private def env (a : Option Int) : Scope := ⟨"f",[(some "x",.int a)],[]⟩
private def inc := Advanced.Expr.binary .add x (.literal (.int 1))
private def guarded : PLProgram :=
  .branch (.binary .gt x (.literal (.int 0))) (.returnValue inc .done) .done .done
private def run (a : Option Int) (p : PLProgram) : Option Finish :=
  (execute 8 (env a) p).map Subtype.val

example : IntegerOverflow (env (some 2147483647)) inc :=
  .calculate (a := 2147483647) (b := 1) (result := 2147483648) rfl rfl rfl rfl (by decide)

example : Runs (env (some 2147483647)) guarded (.failed .overflow) := by
  refine .branch (b := true) (before := .failed .overflow) rfl (.valueOverflow ?_) (.abrupt (by decide))
  exact .calculate (a := 2147483647) (b := 1) (result := 2147483648) rfl rfl rfl rfl (by decide)

example (bad : IntegerOverflow ctx e) (v : Option Int) :
    ¬ Runs ctx (.returnValue e .done) (.returned v) := by
  intro run
  cases run with
  | value evaluated => rw [bad.no_value] at evaluated; contradiction

#guard run (some 2147483647) guarded == some (.failed .overflow)
#guard run (some 2147483646) guarded == some (.returned (some 2147483647))
#guard run none guarded == some .normal
#guard run none (.returnValue inc .done) == some (.returned none)
#guard run (some (-2147483648)) (.returnValue (.unary .neg x) .done) == some (.failed .overflow)
#guard run (some (-2147483648)) (.returnValue (.binary .sub x (.literal (.int 1))) .done) == some (.failed .overflow)
#guard run (some 1073741824) (.returnValue (.binary .mul x (.literal (.int 2))) .done) == some (.failed .overflow)
#guard run (some 2147483647) (.returnValue (.binary .sub inc (.literal (.int 1))) .done) == some (.failed .overflow)
#guard run (some 2147483647) (.returnValue (.binary .add inc .null) .done) == none
#guard run (some 2147483647) (.returnValue (.binary .add inc (.literal (.int 2147483648))) .done) == none
#guard run (some 2147483647) (.branch (.literal (.bool false)) (.returnValue inc .done) .done .done) == some .normal
#guard run (some 2147483647) (.branch (.binary .gt inc (.literal (.int 0))) .done .done .done) == some (.failed .overflow)
#guard Fault.overflow.sqlstate == "22003"
#guard (Finish.failed .overflow).issue.map (·.code) == some "postgresql.22003"

end SQLean.Tests.InvocationOverflow
