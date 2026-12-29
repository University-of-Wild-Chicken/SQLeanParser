import SQLean.PLpgSQL.AggregateCalls

namespace SQLean.Tests.PLpgSQLAggregateCalls
open PLpgSQL.CompositeNumeric PLpgSQL.AggregateCalls

private def state (x y : Option Int) : Row :=
  [("count",.number (.whole .i2 y)),("total",.number (.whole .i8 x))]

private def average : Functions :=
  ⟨.state "pair" (.transition "total" "count"),.state "pair" (.finish "total" (some "count")),
   state none none⟩

private def sum : Functions := {average with finish := .state "pair" (.finish "total" none)}

example : run average 0 none [] = some (.value 0 none) := rfl
example : run average 0 none [some (-8),some 1] = some (.value 2 (some (-3))) := rfl
example : run sum 0 none [some 9,none,some 3,some 2] = some (.value 4 (some 5)) := rfl
example : run average 0 (some (state (some 1) (some 0))) [] = some (.finalError 0 "22012") := rfl
example : run average 0 (some (state (some 1) (some 0))) [none] = some (.value 1 none) := rfl

-- A narrow count can overflow in an early transition. A later NULL
-- would reset the row if it were reached.
example : Group average 0 (some (state (some 7) (some 32766)))
    [some 1,some 2,none] (.stepError 1 "22003") :=
  run_iff.mp rfl

example : Group sum 0 none [some 2147483647,some 1] (.finalError 2 "22003") :=
  run_iff.mp rfl
example : Group average 0 none [some 2147483647,some 1] (.value 2 (some 1073741824)) :=
  run_iff.mp rfl

example (f : Functions) (i : Nat) (s : Option Row) (xs : List (Option Int)) (n : Nat)
    (e : String) (rejected : Group f i s xs (.stepError n e)) :
    i ≤ n ∧ n < i + xs.length :=
  rejected.progress

end SQLean.Tests.PLpgSQLAggregateCalls
