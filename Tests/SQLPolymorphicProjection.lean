import SQLean.RoutineContract.SQLPolymorphicProjection

namespace SQLean.Tests.SQLPolymorphicProjection
open Advanced RoutineContract.SQLPolymorphicProjection

private def inspect (source : String) : Option (List String) := do
  let .ok stmt := Advanced.parse source | none
  let checked ← certify? source stmt
  return checked.proof.body.targets.tokens

private def func (signature body : String) :=
  "CREATE FUNCTION f" ++ signature ++ " LANGUAGE sql AS $$SELECT " ++ body ++ "$$"

#guard inspect (func "(a anyelement) RETURNS anyelement" "a") == some ["input:1"]
#guard inspect (func "(OUT x anyarray, IN a anyarray, OUT y anyarray)" "$1,a") == some ["input:1","input:1"]
#guard inspect (func "(anycompatible, anycompatiblearray) RETURNS anycompatiblearray" "$2") == some ["input:2"]
#guard inspect (func "(bool, anyelement, anyelement) RETURNS anyelement" "CASE WHEN $1 THEN $2 ELSE $3 END") ==
  some ["case:1,2,3"]
#guard inspect "CREATE PROCEDURE p(a anyelement) LANGUAGE sql AS 'SELECT NULL::int'" == some ["null:integer"]
#guard inspect (func "(anyelement) RETURNS anyelement" "$2") == none
#guard inspect (func "(anyelement) RETURNS anyarray" "$1") == none
#guard inspect (func "(anyelement) RETURNS anyarray" "ARRAY[$1]") == none
#guard inspect (func "(anyelement) RETURNS anyelement" "$1 FROM unknown_table") == none
#guard inspect (func "(anyelement) RETURNS anyelement" "$1+$1") == none
#guard inspect (func "(anyelement,anycompatible) RETURNS anycompatible" "$1") == none

end SQLean.Tests.SQLPolymorphicProjection
