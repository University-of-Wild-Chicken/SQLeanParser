import SQLean.PLpgSQL.CompositeTransfer

namespace SQLean.Tests.PLpgSQLCompositeArithmetic
open PLpgSQL.CompositeArithmetic PLpgSQL.CompositeTransfer

-- Division is evaluated before assignment to the int4 function result.
example : divide .i2 .i2 (some (-32768)) (some (-1)) = .error "22003" := rfl
example : divide .i2 .i4 (some (-32768)) (some (-1)) = .ok (some 32768) := rfl
example : divide .i4 .i8 (some (-2147483648)) (some (-1)) = .error "22003" := rfl
example : divide .i8 .i2 (some (-7)) (some 3) = .ok (some (-2)) := rfl
example : divide .i4 .i2 (some 0) (some 0) = .error "22012" := rfl
example : divide .i4 .i2 none (some 0) = .ok none := rfl
example : divide .i8 .i2 (some 9223372036854775807) none = .ok none := rfl

-- int2 + int4 yields int4, but the state field still requires int2.
example : increment .i2 (some 32767) 1 = .error "22003" := rfl
example : increment .i4 (some 32767) 1 = .ok (some 32768) := rfl
example : increment .i8 (some 9223372036854775807) 1 = .error "22003" := rfl
example : increment .i2 none 2147483647 = .ok none := rfl

private def step : Plan := .state "avg_state" (.transition "total" "count")
private def row (label : Option String) (count total : Option Int) : Row :=
  [("count",.number .i4 count),("label",.text label),("total",.number .i2 total)]

example : evaluate step (row none none none) (some 2) =
    some (.ok (.state (some (row none (some 1) (some 2))))) := rfl

-- A single non-null ancillary field keeps the function on its update branch.
example : evaluate step (row (some "x") none none) (some 2) =
    some (.ok (.state (some (row (some "x") none none)))) := rfl

example : evaluate step (row none (some 4) (some 32767)) none =
    some (.ok (.state none)) := rfl
example : evaluate step (row none (some 4) (some 32767)) (some 1) =
    some (.error "22003") := rfl
example : evaluate step (row none (some 2147483647) (some 0)) (some 1) =
    some (.error "22003") := rfl
example : evaluate step (row none none none) (some 32768) =
    some (.error "22003") := rfl

-- Missing and non-numeric fields supply no derivation.
example : evaluate step [("total",.number .i2 none)] (some 1) = none := rfl
example : evaluate step [("count",.flag none),("total",.number .i2 none)] (some 1) = none := rfl
example : evaluate (.predicate "v" "total" 0) (row none none (some 1)) none =
    some (.ok (.predicate (some true))) := rfl
example : evaluate (.predicate "v" "total" 0) (row none none none) none =
    some (.ok (.predicate none)) := rfl

end SQLean.Tests.PLpgSQLCompositeArithmetic
