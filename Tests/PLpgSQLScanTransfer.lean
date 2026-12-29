import SQLean.PLpgSQL.RowCalls

namespace SQLean.Tests.PLpgSQLScanTransfer
open SQLean Advanced SelectContract PLpgSQL PLpgSQL.BodyTransfer PLpgSQL.ScanTransfer
open Lean (Json toJson)

private def cell (s : String) : Json := (Json.parse s).toOption.getD .null
private def field (name : Name) (t : ScalarType) : OutputColumn := ⟨name,⟨t,true⟩,none⟩
private def pair (mode : PLConflict) := Conflict.mk "t" "q1" "q2" 42 mode
private def classify (mode : PLConflict) (cols : List OutputColumn) (rows : Rows) : Json :=
  match evaluate (pair mode) cols rows with
  | .error state => .str state
  | .ok data => toJson data
private def swapped := [field "q2" .int64,field "q1" .int64]
private def narrow := [field "q1" .smallInt,field "q2" .text]
private def one := [[toJson 9,toJson 3]]

#guard classify .error swapped [] == .str "42702"
#guard classify .useColumn swapped one == cell "[[3,9]]"
#guard classify .useVariable swapped one == cell "[[42,9]]"
#guard classify .useVariable narrow [] == cell "[]"
#guard classify .useVariable narrow [[toJson 1,toJson "x"]] == .str "42804"
#guard classify .useColumn narrow [[toJson 1,toJson "x"]] == cell "[[1,\"x\"]]"
#guard classify .useColumn [field "x" .int64,field "q2" .int64] one == cell "[[42,3]]"
#guard classify .error [field "q1" .int64] [] == .str "42702"
#guard classify .useVariable [field "q1" .int64] [] == .str "42703"
#guard classify .error [field "q2" .int64] [] == cell "[]"
#guard classify .useColumn [field "q2" .int64] [[toJson 3]] == .str "42804"
#guard integerKey .smallInt
#guard integerKey .int64
#guard !noEquality .int32
#guard noEquality (.array .int32)
#guard noEquality (.varchar [3])
#guard !noEquality .date
#guard matching 0 none [[.null],[toJson 1]] == []
#guard matching 0 (some 1) [[.null],[toJson 1],[toJson 2]] == [[toJson 1]]
#guard supports (.array .int32) (cell "[[1,null],[2,3]]")
#guard supports (.array .int32) (cell "[]")
#guard supports (.array .int32) (cell "[[[[[[1]]]]]]")
#guard !supports (.array .int32) (cell "[[[[[[[1]]]]]]]")
#guard !supports (.array .int32) (cell "[[1],[2,3]]")
#guard !supports (.array .int32) (cell "[[1],null]")
#guard !supports (.array .int32) (cell "[[]]")
#guard !supports (.array .int32) (cell "1")
#guard supports (.array .smallInt) (cell "[-32768,32767]")
#guard !supports (.array .smallInt) (cell "[32768]")
#guard !supports (.array .bool) (cell "[1]")
#guard supports (.varchar [3]) (toJson "é好𐌀")
#guard !supports (.varchar [2]) (toJson "é好𐌀")
#guard supports (.char [3]) (toJson "x  ")
#guard !supports (.char [3]) (toJson "x")

example (h : shape? t 6 v = some dims) : Shape t v dims ∧ dims.length ≤ 6 := rectangular h
example (p : ScanTransfer.Projection) (cols : List OutputColumn) :
    transfer p cols [] = .ok [] := rfl
example (h : resolve p cols = .error code) : evaluate p cols [] = .error code := name_first h []

example (h : evaluate p cols rows = .ok result) : result.length = rows.length := preserves_count h

end SQLean.Tests.PLpgSQLScanTransfer
