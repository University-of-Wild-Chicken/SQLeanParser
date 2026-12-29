import SQLean.PLpgSQL.AggregateCalls

namespace SQLean.Tests.PLpgSQLAggregateNumeric
open PLpgSQL.AggregateCalls PLpgSQL.CompositeNumeric

#guard initialNumber? "-0.0050" == some ⟨-50,4⟩
#guard initialNumber? "4.20" == some ⟨420,2⟩
#guard (initialNumber? "7.0.1").isNone
#guard initialNumber? "-.5" == some ⟨-5,1⟩
#guard initialNumber? " -001.2240e+2 " == some ⟨-12240,2⟩
#guard initialNumber? "+1_000.1_23" == some ⟨1000123,3⟩
#guard initialNumber? "1.2e4" == some ⟨12000,0⟩
#guard (initialNumber? "1_.2").isNone
#guard (initialNumber? "1__0").isNone
#guard (initialNumber? "-").isNone

example : initialDecimal (.fixed 4 2) ⟨-495,3⟩ = ⟨-50,2⟩ := rfl
example : initialDecimal (.fixed 4 2) ⟨494,3⟩ = ⟨49,2⟩ := rfl
example : initialDecimal .free ⟨12500,4⟩ = ⟨12500,4⟩ := rfl
#guard (initialCell? (.numeric [4,2]) (.str "99.995")).isNone
#guard (initialCell? (.numeric [4,2]) (.str "-99.995")).isNone
#guard (initialCell? (.numeric [4,2]) (.str "-99.994")).map Cell.report == some (.num ⟨-9999,2⟩)
#guard (initialCell? (.numeric [4,2]) (.str "")).map Cell.report == some .null

private def mixed (total : Option Decimal) (count : Option Int) : Row :=
  [("count",.number (.whole .i2 count)),("total",.number (.decimal (.fixed 4 2) total))]

private def average : Functions :=
  ⟨.state "pair" (.transition "total" "count"),.state "pair" (.finish "total" (some "count")),
   mixed none none⟩

private def sum : Functions := {average with finish := .state "pair" (.finish "total" none)}

-- The cast from NUMERIC rounds a half away from zero.
example : run average 0 none [some (-8),some 1] = some (.value 2 (some (-4))) := rfl
example : run average 0 none [some 7,some (-4)] = some (.value 2 (some 2)) := rfl
example : run sum 0 (some (mixed (some ⟨-50,2⟩) none)) [] = some (.value 0 (some (-1))) := rfl
example : run average 0 (some (mixed (some ⟨1,2⟩) (some 0))) [] =
    some (.finalError 0 "22012") := rfl
example : run average 0 (some (mixed none (some 0))) [] = some (.value 0 none) := rfl

-- Both state fields can be responsible for the first failed transition.
example : Group average 0 (some (mixed (some ⟨9899,2⟩) (some 1)))
    [some 1,some 1,none] (.stepError 1 "22003") := run_iff.mp rfl
example : Group average 0 (some (mixed (some ⟨9999,2⟩) (some 32766)))
    [some 0,some 0,none] (.stepError 1 "22003") := run_iff.mp rfl
example : Group average 0 (some (mixed (some ⟨9999,2⟩) (some 32767)))
    [none,some 7] (.value 2 (some 7)) := run_iff.mp rfl

end SQLean.Tests.PLpgSQLAggregateNumeric
