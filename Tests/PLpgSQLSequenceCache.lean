import SQLean.PLpgSQL.SequenceCache

namespace SQLean.Tests.PLpgSQLSequenceCache
open SQLean PLpgSQL.SequenceCache

private def p : SequenceContract.Parameters := {min := -5, max := 6, increment := 2, start := -4, last := -4, cache := 3}
private def warm : SequenceContract.Parameters := {p with called := true,last := 0}
private def fresh : State := ⟨p,[]⟩

#guard next? fresh == some (-4,⟨warm,[-2,0]⟩)
#guard next? ⟨warm,[-2,0]⟩ == some (-2,⟨warm,[0]⟩)
#guard next? ⟨warm,[0]⟩ == some (0,⟨warm,[]⟩)
#guard next? ⟨warm,[]⟩ == some (2,⟨{warm with last := 6},[4,6]⟩)
#guard (validate? warm [-2,0]).isSome
#guard (validate? warm [0]).isSome
#guard (validate? warm [-4,-2,0]).isNone
#guard (validate? warm [-1,0]).isNone
#guard (validate? warm [-2]).isNone
#guard (validate? {warm with last := -4} [-4]).isNone
-- The immediate predecessor fits, but an entire three-value block cannot.
#guard (validate? {warm with last := -2} [-2]).isNone
#guard (validate? {warm with last := 5,cache := 12} [3,5]).isSome
#guard (validate? {warm with called := false} [-2,0]).isNone

-- Reaching a limit truncates the block even when a future call may cycle.
private def cyclic : SequenceContract.Parameters := {warm with cycle := true, last := 3, cache := 7}
#guard next? ⟨cyclic,[]⟩ == some (5,⟨{cyclic with last := 5},[]⟩)
#guard (loop true [1,2,3] ⟨cyclic,[]⟩).consumed == [5,-5,-3]
#guard (loop true [1,2,3] ⟨cyclic,[]⟩).after == ⟨{cyclic with last := 5},[-1,1,3,5]⟩
#guard (validate? {cyclic with last := -3} [5,-5,-3]).isNone
#guard (loop true [1,2,3] ⟨{cyclic with increment := -2,last := -3},[]⟩).consumed == [-5,6,4]

-- The transfer consumes one value before failing. Reusing its backend
-- then exhausts the sequence after five additional successes.
private def rejected := loop false [0,1,2] fresh
private def failed := loop true [0,1,2,3,4,5] rejected.after
#guard rejected.outcome matches .error "42804"
#guard rejected.consumed == [-4]
#guard rejected.after == ⟨warm,[-2,0]⟩
#guard failed.outcome matches .error "2200H"
#guard failed.consumed == [-2,0,2,4,6]
#guard failed.after == ⟨{warm with last := 6},[]⟩
#guard (loop false [1] failed.after).outcome matches .error "2200H"
#guard (loop false [] failed.after).outcome matches .ok []

example : Next fresh (-4) ⟨warm,[-2,0]⟩ := next_iff.mpr rfl
example (h : Valid s) : Valid (loop fits xs s).after :=
  (loop_iff.mpr rfl).preserves h

end SQLean.Tests.PLpgSQLSequenceCache
