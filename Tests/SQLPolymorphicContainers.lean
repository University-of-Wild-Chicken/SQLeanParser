import SQLean.RoutineContract.SQLPolymorphicContainers

namespace SQLean.Tests.SQLPolymorphicContainers
open Advanced RoutineContract.SQLPolymorphicContainers

private def vector : Storage Nat := ⟨[(-1,3)],[some 1,none,some 2],by decide,by decide⟩
private def grid : Storage Nat := ⟨[(0,2),(8,2)],[some 1,none,some 2,some 3],by decide,by decide⟩
private def cube : Storage Nat := ⟨[(0,2),(1,1),(1,2)],grid.cells,by decide,by decide⟩

#guard vector.vector.index 1 == some 2
#guard vector.vector.index (-1) == some 1
#guard vector.scan .one == vector.cells
#guard vector.scan .two == []
#guard grid.vector.index 1 == none
#guard grid.pair 0 8 == some 1
#guard grid.pair 1 9 == some 3
#guard grid.pair 0 7 == none
#guard cube.pair 0 1 == none
#guard grid.scan .one == [none,none]
#guard grid.scan .two == grid.cells
#guard cube.scan .two == [none,none]

private def inspect (source : String) : Option (Nat × Nat) := do
  let .ok stmt := Advanced.parse source | none
  let checked ← certify? source stmt
  return (checked.plan.dimensions,checked.plan.shapes.length)

private def func (signature body : String) :=
  "CREATE FUNCTION f" ++ signature ++ " LANGUAGE sql AS $$SELECT " ++ body ++ "$$"

#guard inspect (func "(anyelement) RETURNS anyarray" "ARRAY[$1]") == some (0,1)
#guard inspect (func "(anyarray) RETURNS anyelement" "$1[4]") == some (0,1)
#guard inspect (func "(anymultirange) RETURNS anyarray" "ARRAY[lower($1),upper($1)]") == some (0,1)
#guard inspect (func "(anycompatiblerange) RETURNS anycompatiblemultirange" "multirange($1)") == some (0,1)
#guard inspect (func "(anycompatiblemultirange) RETURNS anycompatiblerange" "range_merge($1)") == some (0,1)
#guard inspect (func "(anyarray) RETURNS SETOF anyelement" "$1[i] FROM generate_subscripts($1,1) s(i)") == some (1,1)
#guard inspect (func "(anyarray) RETURNS SETOF anyelement"
  "$1[i][j] FROM generate_subscripts($1,1) a(i), generate_subscripts($1,2) b(j)") == some (2,1)
#guard inspect "CREATE PROCEDURE p(a anyelement,OUT b anyelement,OUT c anyarray) LANGUAGE sql AS 'SELECT $1,array[$1]'" ==
  some (0,2)
#guard inspect (func "(anyelement) RETURNS anyarray" "ARRAY[$2]") == none
#guard inspect (func "(anyarray) RETURNS anyelement" "$1") == none
#guard inspect (func "(anyelement,anycompatible) RETURNS anyarray" "ARRAY[$2]") == none
#guard inspect (func "(anyarray) RETURNS SETOF anyelement" "$1[i] FROM generate_subscripts($1,2) s(i)") == none
#guard inspect (func "(anyarray,anyarray) RETURNS SETOF anyelement" "$1[i] FROM generate_subscripts($2,1) s(i)") == none
#guard inspect (func "(anyarray,anyelement) RETURNS anyarray" "$1 || $2") == none

end SQLean.Tests.SQLPolymorphicContainers
