import SQLean.PLpgSQL.ScalarPlanning

namespace SQLean.Tests.PLpgSQLScalarPlanning
open PLpgSQL.ScalarPlanning

private def direct : Binary := ⟨⟨"myint",true,none⟩,by decide,none⟩
private def substitute : Binary := ⟨⟨"myint",false,some 0⟩,by decide,none⟩
private def boundary : Binary := ⟨⟨"myint",false,some 2147483647⟩,by decide,none⟩
private def wrapper (strict : Bool) : Binary :=
  { substitute with helper := some ("myinteq",strict) }

-- Absence of values and absence of null flags are independent facts.
example : outcomes direct none none = [none,some false,some true] := rfl
example : outcomes direct (some true) (some false) = [none] := rfl
example : outcomes direct (some false) (some false) = [some false,some true] := rfl
example : outcomes direct (some true) (some true) = [some true] := rfl
example : outcomes substitute (some true) (some true) = [some false] := rfl
example : outcomes substitute none none = [some false,some true] := rfl
example : outcomes substitute (some false) (some true) = [some false,some true] := rfl
example : outcomes boundary (some true) (some false) = [some false,some true] := rfl
example : boundary.run none (some 2147483647) = some true := rfl
example : boundary.run none (some (-2147483648)) = some false := rfl

-- STRICT skips the helper's IF branch before the wrapper negates the result.
example : outcomes (wrapper true) (some true) (some true) = [none] := rfl
example : outcomes (wrapper false) (some true) (some true) = [some true] := rfl
example : outcomes (wrapper true) none none = [none,some false,some true] := rfl
example : outcomes (wrapper false) none none = [some false,some true] := rfl
example : outcomes (wrapper true) (some false) (some false) = [some false,some true] := rfl

example : enumValues [] "!" none = [none] := rfl
example : enumInputs [] (some false) = [] := rfl
example : enumValues ["only"] "!" (some false) = [some "only!"] := rfl
example : enumValues ["", "red"] "!" none = [none,some "!",some "red!"] := rfl
example : (integerSet none).contains (some (-2147483648)) := by
  rw [integer_iff]
  simp [InRange,matchesNull]
example : ¬ (integerSet none).contains (some 2147483648) := by
  rw [integer_iff]
  simp [InRange]
example : ¬ (integerSet (some false)).contains none := by
  rw [integer_iff]
  simp [matchesNull]

-- Every reported domain has a witness, even with its argument values unknown.
example (c : Certificate p doc) : ∃ v, c.model.Listed v := by
  obtain ⟨x,hx⟩ := c.inhabited
  obtain ⟨v,run,_⟩ := c.total x
  exact ⟨v,(c.exact v).mpr ⟨x,hx,run⟩⟩

end SQLean.Tests.PLpgSQLScalarPlanning
