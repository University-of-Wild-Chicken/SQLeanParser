import SQLean.RoutineContract.SQLPolymorphicFrames

namespace SQLean.Tests.SQLPolymorphicFrames
open Advanced RoutineContract
open RoutineContract.SQLPolymorphicFrames
open RoutineContract.SQLPolymorphicContainers (Storage)

private def inspect (source : String) (nulls : List Bool := []) :
    Option (String × NullInputAction) := do
  let .ok stmt := Advanced.parse source | none
  let proof ← certify? source stmt
  return (proof.plan.scope,proof.action nulls)

private def func (signature body : String) :=
  "CREATE FUNCTION f" ++ signature ++ " LANGUAGE sql AS $$SELECT " ++ body ++ "$$"

private def edit := "(anyarray,anyelement) RETURNS anyarray"
private def scan := "(anyarray) RETURNS SETOF record"

#guard inspect (func edit "$1 || $2") [true,false] == some ("ordinary-vectors", .enterBody)
#guard inspect (func edit "array_append($1,$2) || array_append($1,$2)") ==
  some ("ordinary-vectors", .enterBody)
#guard inspect (func "(anyelement,VARIADIC anyarray) RETURNS anyarray STRICT" "array_prepend($1,$2)")
  [false,true] == some ("ordinary-vectors", .returnNull)
#guard inspect (func "(anycompatible,anycompatiblearray) RETURNS anycompatiblearray" "ARRAY[$1] || $2") ==
  some ("ordinary-vectors", .enterBody)
#guard inspect (func "(text,anyelement) RETURNS text" "coalesce($1,'') || '+' || quote_nullable($2)") ==
  some ("stock-text-conversions", .enterBody)
#guard inspect (func "(anyelement DEFAULT 'World'::text) RETURNS text" "'Hi ' || $1::text") ==
  some ("stock-text-conversions", .enterBody)
#guard inspect (func "(text,VARIADIC anyarray) RETURNS text STRICT" "array_to_string($2,$1)")
  [true,false] == some ("stock-text-conversions", .returnNull)
#guard inspect (func scan "n,$1[n] FROM generate_subscripts($1,1) g(n)") ==
  some ("indexed-record", .enterBody)
#guard inspect (func (scan ++ " STRICT") "i,$1[i] FROM generate_subscripts($1,1) i")
  [true] == some ("indexed-record", .returnEmptySet)
#guard (inspect (func edit "array_append($1,$3)")).isNone
#guard (inspect (func edit "other.array_append($1,$2)")).isNone
#guard (inspect (func "(anyarray,anycompatible) RETURNS anyarray" "array_append($1,$2)")).isNone
#guard (inspect (func scan "i,$1[i] FROM generate_subscripts($1,2) i")).isNone
#guard (inspect (func scan "i,$1[i] FROM generate_subscripts($1,1) i WHERE i=2")).isNone
#guard (inspect (func "(anyarray,anyarray) RETURNS SETOF record"
  "i,$1[i] FROM generate_subscripts($2,1) i")).isNone

private def vector : Storage Nat :=
  ⟨[(-1,3)],[some 7,none,some 3],by decide,by decide⟩
private def matrix : Storage Nat :=
  ⟨[(0,2),(2,2)],[some 6,some 9,none,some 3],by decide,by decide⟩
private def empty : Storage Nat := ⟨[],[],by decide,by decide⟩

#guard indexed vector == [(-1,some 7),(0,none),(1,some 3)]
#guard indexed matrix == [(0,none),(1,none)]
#guard indexed empty == []
#guard (linear matrix).cells.filterMap id == [6,9,3]
#guard (ContainerBody.push true (some 1) (some (linear vector))).lower == -1
#guard ContainerBody.quoteNullable (some "a\\b'c") == "E'a\\\\b''c'"
#guard ContainerBody.quoteNullable none == "NULL"

end SQLean.Tests.SQLPolymorphicFrames
