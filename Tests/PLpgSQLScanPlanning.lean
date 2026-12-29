import SQLean.PLpgSQL.ScanPlanning

namespace SQLean.Tests.PLpgSQLScanPlanning
open Advanced SelectContract PLpgSQL PLpgSQL.ScanPlanning
open Lean (Json)

private def field (n : Name) (t : ScalarType) : OutputColumn := ⟨n,⟨t,true⟩,none⟩
private def program (m : PLConflict) : BodyTransfer.Conflict := ⟨"t","x","y",42,m⟩
private def narrow := [field "x" .smallInt,field "y" .text]
private def wide := [field "x" .int64,field "y" .text]
private def seen : View := .bag [[1,"one"],[2,"one"]]
private def code : Option RowCalls.Outcome → Option String
  | some (.error state) => some state
  | some (.ok _) => some "00000"
  | none => none

example : code (conflict (program .error) narrow (.emptyOnly true)) = some "42702" := by decide
example : code (conflict (program .useColumn) [field "x" .int32] (.emptyOnly true)) =
    some "42703" := by decide
example : code (conflict (program .useVariable) narrow (.emptyOnly true)) = some "00000" := by decide
example : code (conflict (program .useVariable) narrow (.emptyOnly false)) = some "42804" := by decide
example : code (conflict (program .useVariable) wide seen) = some "00000" := by decide
example : code (conflict (program .useColumn) wide seen) = none := by decide
example : code (into narrow "x" (.known (some 32768)) (.emptyOnly false)) = some "00000" := by decide
example : code (into narrow "x" (.known (some 32767)) (.emptyOnly false)) = none := by decide
example : code (into narrow "x" (.known (some (-32768))) (.emptyOnly false)) = none := by decide
example : code (into narrow "x" (.known (some (-32769))) (.emptyOnly false)) = some "00000" := by decide
example : code (into wide "y" (.known none) (.emptyOnly true)) = some "42883" := by decide
example : code (into wide "z" (.known none) (.emptyOnly true)) = some "42703" := by decide
example : code (into wide "x" .unknown seen) = none := by decide
example : code (into wide "x" (.known (some 1)) (.bag [[1,"a"],[1,"a"]])) = some "00000" := by decide
example : code (into wide "x" (.known (some 1)) (.bag [[1,"a"],[1,"b"]])) = none := by decide
example : code (into wide "x" .unknown (.bag [[2147483648,"a"],[.null,"b"]])) =
    some "00000" := by decide
example : code (into wide "x" .unknown (.bag [[2147483647,"a"],[.null,"b"]])) = none := by decide
example : sameCell 6 (.arr #[.arr #[.null,1]]) (.arr #[.arr #[.null,1]]) = true := by decide
example : sameCell 6 (.arr #[.bool true]) (.arr #[1]) = false := by decide

example : Premise.plan? wide (.project (program .useColumn) seen) = some (.success (some 2)) := by rfl
example : Premise.plan? wide (.project (program .useVariable) (.emptyOnly false)) =
    some (.success none) := by rfl
example : Premise.plan? narrow (.firstRow "x" .unknown seen) = some (.success (some 1)) := by rfl
example : Premise.plan? wide (.twice seen (.emptyOnly true)) = some (.success (some 2)) := by rfl
example : Premise.plan? wide (.twice seen (.emptyOnly false)) = some (.success none) := by rfl
example : Premise.plan? [field "x" .date] (.firstRow "x" .unknown seen) = none := by rfl

example (p : RowEntry.Plan r) (c : Certificate p catalog types doc) : c.input.Sound c.columns c.decision :=
  c.sound

end SQLean.Tests.PLpgSQLScanPlanning
