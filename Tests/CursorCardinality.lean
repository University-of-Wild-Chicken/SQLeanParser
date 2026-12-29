import SQLean.CursorContract.Session

namespace SQLean.Tests.CursorCardinality
open Advanced CursorContract CursorContract.Cardinality

private def two : Advanced.Query := {body := .values [[.literal (.int 1)], [.literal (.int 1)]]}
private def unknown : Advanced.Query :=
  {body := .select {items := [.all], source := some (.table "t")}}
private def combine (op : SetOp) (all : Bool) (l r : Advanced.Query) : Advanced.Query :=
  {body := .set op all l r}

#guard knownRows (combine .union true two (combine .union true two two)) == some 6
#guard maximumRows (combine .union false two two) == some 4
#guard knownRows (combine .union false two two) == none
#guard (plan (combine .union false unknown two)).lower == 1
#guard maximumRows (combine .intersect true unknown two) == some 2
#guard maximumRows (combine .intersect false two unknown) == some 2
#guard maximumRows (combine .except false unknown two) == none
#guard maximumRows (combine .except true two unknown) == some 2
#guard maximumRows {body := .fetchWithTies {two with limit := some (.literal (.int 1))}} == some 2
#guard knownRows {body := .fetchWithTies {two with limit := some (.literal (.int 1))}} == none
#guard maximumRows {body := .fetchWithTies {unknown with limit := some (.literal (.int 1))}} == none
#guard knownRows {combine .intersect false unknown two with offset := some (.literal (.int 3))} == some 0
#guard (query 0 two false).upper == none
#guard (query 1 {two with limit := some (.literal (.int 0))} false).exact? == some 0

private def group : Advanced.Query :=
  {body := .select {items := [.expression .countAll none], source := some (.derived two "s" ["id"]),
                    groupBy := [.column none "id"]}}
#guard maximumRows group == some 2
#guard knownRows group == none
#guard (plan group).lower == 1

example (h : Rows (plan group) n) : absoluteNeed (n+1) 2 = .yes :=
  end_rewind h (by decide)

example (h : Rows (plan group) n) (pos : k ≤ n+1) : absoluteNeed k 4 = .no :=
  above_query (onRow := false) (cap := 2) h (by decide) pos (by decide)

example (h : Rows (plan two) n) : n = 2 := h.exact (by decide)

end SQLean.Tests.CursorCardinality
