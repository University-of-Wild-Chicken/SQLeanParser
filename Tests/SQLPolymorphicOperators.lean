import SQLean.RoutineContract.SQLPolymorphicOperators

namespace SQLean.Tests.SQLPolymorphicOperators
open Advanced RoutineContract RoutineContract.SQLPolymorphicOperators
open RoutineContract.OutputShape RoutineContract.ContainerBody

private def inspect (source : String) : Option (List SelectContract.ScalarType) := do
  let .ok stmt := Advanced.parse source | none
  let proof ← certify? source stmt
  return admitted proof.binding.formal proof.body.action

private def func (signature body : String) :=
  "CREATE FUNCTION f" ++ signature ++ " LANGUAGE sql AS $$SELECT " ++ body ++ "$$"

private def allNumbers : List SelectContract.ScalarType :=
  [.smallInt,.int32,.int64,.numeric [],.real,.doublePrecision]

#guard inspect (func "(anyelement) RETURNS anyelement" "$1+$1") == some allNumbers
#guard inspect (func "(anycompatible,anycompatible) RETURNS anycompatible" "$1+$2") == some allNumbers
#guard inspect (func "(anymultirange) RETURNS anyelement" "lower($1) + upper($1)") ==
  some [.int32,.int64,.numeric []]
#guard inspect (func "(anyrange,anyarray) RETURNS anyelement" "lower($1) + $2[1]") ==
  some [.int32,.int64,.numeric []]
#guard inspect (func "(anyelement) RETURNS anyelement" "$1+1") ==
  some [.int32,.int64,.numeric [],.doublePrecision,.date]
#guard inspect (func "(anyarray) RETURNS anyarray" "array[$1[1]+1,$1[2]+2]") ==
  some [.int32,.int64,.numeric [],.doublePrecision,.date]
#guard inspect (func "(anyarray) RETURNS anyelement" "min($1[i]) FROM generate_subscripts($1,1) g(i)") ==
  some (allNumbers ++ [.text,.date])
#guard inspect (func "(anyelement,anyarray) RETURNS anyelement"
  "least($1,min($2[i])) FROM generate_subscripts($2,1) g(i)") == some (allNumbers ++ [.text,.date])
#guard inspect (func "(anycompatible,anycompatible) RETURNS anycompatible" "greatest($1,$2)") ==
  some (allNumbers ++ [.text,.date,.bool])
#guard inspect (func "(anyelement) RETURNS boolean" "$1 IS NOT DISTINCT FROM $1") ==
  some (allNumbers ++ [.text,.date,.bool])
#guard inspect "CREATE PROCEDURE p(INOUT a anyelement,INOUT b anyelement) LANGUAGE sql AS 'SELECT $1,1'" ==
  some (allNumbers ++ [.text])
#guard inspect (func "(anyelement) RETURNS anyelement" "$1+2147483648") == none
#guard inspect (func "(anyelement,anycompatible) RETURNS anyelement" "$1+$2") == none
#guard inspect (func "(anyarray,anyarray) RETURNS anyelement" "min($1[i]) FROM generate_subscripts($2,1) g(i)") == none
#guard inspect (func "(anyarray) RETURNS anyelement" "$1[i] FROM generate_subscripts($1,1) g(i)") == none
#guard inspect (func "(anyarray) RETURNS SETOF record" "i,$1[i] FROM generate_subscripts($1,1) g(i)") == none
#guard inspect (func "(anyelement) RETURNS anyelement" "$1") == none
#guard inspect (func "(anyelement) RETURNS anyelement" "$1+$1+$1+$1") == none

private def frame (r : Routine) (xs : List (Option Int)) : SQLPolymorphicContainers.Frame r Signed where
  read := fun {s} x => match s with
    | .elem _ => xs[x.index]?.join
    | _ => none
  display := fun _ v => toString v
  asText := fun _ v => toString v
  storage := fun _ => none
  image := by intros; rfl

private def evaluated (sql : String) (k : Width) (xs : List (Option Int)) :
    Option (List (Option Int) × Option String) := do
  let .ok stmt := Advanced.parse sql | none
  let p ← certify? sql stmt
  guard ((admitted p.binding.formal p.body.action).contains k.type)
  let f := frame p.binding.routine xs
  let .enterBody := p.action f | return ([],none)
  let trace := stages f p.body.action
  match entered k f p.body.action with
  | .ok _ => return (trace,none)
  | .error code => return (trace,some code)

private def triple :=
  func "(anyelement,anyelement,anyelement) RETURNS anyelement" "$1+$2+$3"

#guard evaluated triple .int2 [some 32767,some 1,some (-1)] == some ([some 32768,some 32767],some "22003")
#guard evaluated triple .int2 [some (-32768),some 0,some (-1)] == some ([some (-32768),some (-32769)],some "22003")
#guard evaluated triple .int4 [none,some 1,some 2] == some ([none,none],none)
#guard evaluated triple .int8 [some 9223372036854775807,some 1,none] ==
  some ([some 9223372036854775808,none],some "22003")
#guard evaluated (triple ++ " STRICT") .int8 [some 9223372036854775807,some 1,none] == some ([],none)
#guard evaluated (func "(anyelement) RETURNS anyarray" "array[$1+1,$1+2]") .int4 [some 2147483646] ==
  some ([some 2147483647,some 2147483648],some "22003")
#guard Width.int2.fits (some (-32768))
#guard !Width.int2.fits (some 32768)
#guard Width.int4.fits (some 2147483647)
#guard !Width.int4.fits (some (-2147483649))
#guard Width.int8.fits none
#guard GuardedBody.minimum (fun x y : Int => x < y) [none,some 7,some (-1),none,some 3] == some (-1)
#guard GuardedBody.minimum (fun x y : Int => x < y) [none,none] == none

end SQLean.Tests.SQLPolymorphicOperators
