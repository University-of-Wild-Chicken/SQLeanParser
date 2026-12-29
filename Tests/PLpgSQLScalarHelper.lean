import SQLean.PLpgSQL.ScalarHelper

namespace SQLean.Tests.PLpgSQLScalarHelper
open PLpgSQL.ScalarHelper
open PLpgSQL.BodyTransfer (Comparison)

private def direct : Comparison := ⟨"number_type",true,none⟩
private def substitute : Comparison := ⟨"number_type",false,some 5⟩

-- Two NULLs enter the explicit IF branch unless the helper is strict.
example : evaluate direct false none none = ⟨some true,some false⟩ := rfl
example : evaluate direct true none none = ⟨none,none⟩ := rfl
example : evaluate substitute false none none = ⟨some false,some true⟩ := rfl

-- SQL comparison, COALESCE and strict dispatch can yield three different
-- results with the same missing operand.
example : evaluate direct false none (some 5) = ⟨none,none⟩ := rfl
example : evaluate substitute false none (some 5) = ⟨some true,some false⟩ := rfl
example : evaluate substitute false (some 0) none = ⟨some false,some true⟩ := rfl
example : evaluate substitute true none (some 5) = ⟨none,none⟩ := rfl
example : Execution direct true (some (-2147483648)) (some 2147483647)
    ⟨some false,some true⟩ := evaluate_iff.mp rfl

example (p : Comparison) (strict : Bool) (x y : Option Int) (o : Outcome)
    (h : Execution p strict x y o) (missing : o.inner = none) : o.outer = none := by
  rw [← observation_agrees h,missing]
  rfl

end SQLean.Tests.PLpgSQLScalarHelper
