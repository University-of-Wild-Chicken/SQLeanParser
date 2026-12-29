import SQLean.PLpgSQL.InvocationFlow

namespace SQLean.Tests.InvocationDivision
open Advanced PLpgSQL PLpgSQL.InvocationFlow

private def x : Advanced.Expr := .column none "x" none
private def y : Advanced.Expr := .column none "y" none
private def env (a b : Option Int) : Scope := ⟨"f",[(some "x",.int a),(some "y",.int b)],[]⟩
private def quotient := Advanced.Expr.binary .div x y
private def remainder := Advanced.Expr.binary .mod x y
private def run (a b : Option Int) (e : Advanced.Expr) : Option Finish :=
  (execute 8 (env a b) (.returnValue e .done)).map Subtype.val

example : IntegerFault (env (some 1) (some 0)) quotient .divisionByZero :=
  .zero (a := 1) (.inl rfl) rfl rfl

example : Runs (env (some 0) (some 0)) (.returnValue remainder .done) (.failed .divisionByZero) :=
  .valueFault (.zero (a := 0) (.inr rfl) rfl rfl)

example (zero : IntegerFault ctx e .divisionByZero) (n : Option Int) :
    ¬ Runs ctx (.returnValue e .done) (.returned n) := by
  intro run
  cases run with
  | value evaluated => rw [zero.no_value] at evaluated; contradiction

example (zero : IntegerFault ctx e .divisionByZero) :
    ¬ Runs ctx (.returnValue e .done) (.failed .overflow) := by
  intro run
  have bad := zero.deterministic (return_fault_iff.mp run)
  contradiction

example : IntegerOverflow (env (some (-2147483648)) (some (-1))) quotient :=
  .calculate (a := -2147483648) (b := -1) (result := 2147483648) rfl rfl rfl rfl (by decide)

#guard run (some (-2147483648)) (some (-1)) quotient == some (.failed .overflow)
#guard run (some (-2147483648)) (some (-1)) remainder == some (.returned (some 0))
#guard run (some (-7)) (some 3) quotient == some (.returned (some (-2)))
#guard run (some (-7)) (some 3) remainder == some (.returned (some (-1)))
#guard run (some 7) (some (-3)) quotient == some (.returned (some (-2)))
#guard run (some 7) (some (-3)) remainder == some (.returned (some 1))
#guard run (some 0) (some 0) quotient == some (.failed .divisionByZero)
#guard run (some 0) (some 0) remainder == some (.failed .divisionByZero)
#guard run none (some 0) quotient == some (.returned none)
#guard run none (some 0) remainder == some (.returned none)
#guard run (some 1) none quotient == some (.returned none)
#guard run (some 1) (some 0) (.unary .neg quotient) == some (.failed .divisionByZero)
#guard run (some 1) (some 0) (.binary .mul y remainder) == some (.failed .divisionByZero)
#guard run (some 1) (some 0) (.binary .add .null quotient) == none
#guard run (some 2147483647) (some 0) (.binary .add quotient (.binary .add x (.literal (.int 1)))) == none
#guard Fault.divisionByZero.sqlstate == "22012"
#guard (Finish.failed .divisionByZero).issue.map (·.code) == some "postgresql.22012"

private def bounds (a b : Option Int) :=
  (execute 8 (env a b) (.forRange none "i" false x (.binary .add x (.literal (.int 1)))
    (some (.binary .div (.literal (.int 1)) y)) .done .done)).map Subtype.val

#guard bounds none (some 0) == some (.failed .nullBound)
#guard bounds (some 2147483647) (some 0) == some (.failed .overflow)
#guard bounds (some 0) (some 0) == some (.failed .divisionByZero)
#guard bounds (some 0) none == some (.failed .nullBound)
#guard bounds (some 0) (some 2) == some (.failed .step)
#guard bounds (some 0) (some 1) == some .normal

private def branch (stop : Bool) : PLProgram :=
  .caseStmt none (.whenArm [.literal (.bool stop)] (.returnValue x .done)
    (.whenArm [.unary .not (.isNull quotient false)] .done .missing)) .done

private def trace (p : PLProgram) :=
  (execute 8 (env (some 1) (some 0)) p).map Subtype.val

#guard trace (branch true) == some (.returned (some 1))
#guard trace (branch false) == some (.failed .divisionByZero)
#guard trace (.caseStmt (some quotient) .missing .done) == some (.failed .divisionByZero)
#guard trace (.caseStmt (some x) (.whenArm [remainder] .done .missing) .done) == some (.failed .divisionByZero)
#guard trace (.caseStmt (some x) (.whenArm [x,remainder] .done .missing) .done) == none
#guard trace (.caseStmt (some .null) (.whenArm [remainder] .done .missing) .done) == none

end SQLean.Tests.InvocationDivision
