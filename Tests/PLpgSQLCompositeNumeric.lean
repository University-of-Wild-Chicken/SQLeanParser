import SQLean.PLpgSQL.CompositeNumeric

namespace SQLean.Tests.PLpgSQLCompositeNumeric
open PLpgSQL.CompositeNumeric

-- Decoding never silently rounds a pre-evaluated argument.
example : read? (.fixed 4 2) ⟨-1230,3⟩ = some ⟨-123,2⟩ := rfl
example : read? (.fixed 4 2) ⟨-1231,3⟩ = none := rfl
example : read? (.fixed 4 2) ⟨100,0⟩ = none := rfl
example : read? .free ⟨100,0⟩ = some ⟨100,0⟩ := rfl

example : narrow (some ⟨-49,2⟩) = .ok (some 0) := rfl
example : narrow (some ⟨-5,1⟩) = .ok (some (-1)) := rfl
example : narrow (some ⟨5,1⟩) = .ok (some 1) := rfl
example : narrow (some ⟨21474836475,1⟩) = .error "22003" := rfl
example : narrow (some ⟨-21474836475,1⟩) = .ok (some (-2147483648)) := rfl
example : divide none (some ⟨0,2⟩) = .ok none := rfl
example : divide (some ⟨0,2⟩) (some ⟨0,2⟩) = .error "22012" := rfl

example : Decimal.headGroup ⟨1,3⟩ = (-1,10) := rfl
example : Decimal.headGroup ⟨-10000,0⟩ = (1,1) := rfl
example : divScale ⟨7,0⟩ ⟨2,0⟩ = 16 := rfl
example : divScale ⟨1,0⟩ ⟨2,0⟩ = 20 := rfl
example : divide (some ⟨-7,0⟩) (some ⟨2,0⟩) = .ok (some (-4)) := rfl

-- The exact fraction is below 0.5. Rounding at display scale 20
-- first produces an exact half which is then cast to 1.
example : divide (some ⟨10^24 - 1,0⟩) (some ⟨2 * 10^24,0⟩) = .ok (some 1) := rfl
example : divide (some ⟨10^18 - 1,0⟩) (some ⟨2 * 10^18,0⟩) = .ok (some 0) := rfl

private def step : PLpgSQL.CompositeTransfer.Plan := .state "avg_state" (.transition "total" "count")
private def row (total : Option Decimal) (count : Option Int) (label : Option String) : Row :=
  [("count",.number (.whole .i2 count)),("label",.extra (.text label)),
   ("total",.number (.decimal (.fixed 4 2) total))]

example : evaluate step (row none none none) (some 7) =
    some (.ok (.state (some (row (some ⟨700,2⟩) (some 1) none)))) := rfl
example : evaluate step (row none none (some "x")) (some 7) =
    some (.ok (.state (some (row none none (some "x"))))) := rfl
example : evaluate step (row (some ⟨9900,2⟩) (some 0) none) (some 1) =
    some (.error "22003") := rfl
example : evaluate step (row (some ⟨9900,2⟩) (some 0) none) none =
    some (.ok (.state none)) := rfl
example : evaluate step (row (some ⟨123,2⟩) (some 32767) none) (some 1) =
    some (.error "22003") := rfl
example : evaluate (.predicate "t" "total" 1) (row (some ⟨101,2⟩) none none) none =
    some (.ok (.predicate (some true))) := rfl

end SQLean.Tests.PLpgSQLCompositeNumeric
