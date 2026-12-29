import SQLean.CursorContract.Session

namespace SQLean.Tests.CursorSession
open Advanced CursorContract

private def q (body : QueryBody) (cap : Nat) : Advanced.Query :=
  {body := body, limit := some (.literal (.int cap))}

private def rows : QueryBody := .values [[.literal (.int 1)],[.literal (.int 2)]]
private def agg : QueryBody := .select {items := [.expression .countAll none]}

example : knownRows (q rows 1) = some 1 := by decide
example : knownRows (q (.set .union true (q rows 1) (q rows 2)) 4) = some 3 := by decide
example : knownRows (q (.set .union false (q rows 1) (q rows 2)) 4) = none := by decide
example : rowLimit (q (.fetchWithTies (q rows 1)) 1) = none := by decide
example : knownRows (q agg 2) = some 1 := by decide
example : knownRows (q agg 0) = some 0 := by decide
example : knownRows {q agg 2 with offset := some (.literal (.int 1))} = some 0 := by decide

example (size k : Nat) (h : size ≤ 2) (p : k ≤ size + 1) :
    absoluteNeed k 4 = .no := above_ceiling size 2 k 4 false h p (by decide)
example (size : Nat) (h : size ≤ 2) :
    destination size k move (.absolute 3) = size + 1 := beyond_end size 2 k move 3 h (by decide)
example (s : State) (failed : s.transaction = .failed) :
    ¬ Nonempty (Certificate p c params (some s) cmd) :=
  Session.Derives.excludes (by rw [failed]; exact .failed) (code := "25P02") (action := .aborted) rfl
example (s : State) (valid : StateValid p c s) (live : s.transaction ≠ .failed) :
    Nonempty (Certificate p c params (some s) (.close none)) :=
  Session.Derives.complete (.close live) valid

end SQLean.Tests.CursorSession

