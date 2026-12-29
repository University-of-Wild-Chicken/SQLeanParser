import SQLean.PLpgSQL.PolymorphicOperator
import SQLean.RoutineContract.UnknownArguments

namespace SQLean.Tests.PolymorphicArrays
open SQLean SQLean.RoutineContract SQLean.RoutineContract.UnknownArguments
open Lean (Json toJson)

private def inspect (signature result : String) (types : List (Option String)) : Option Json := do
  let sql := "CREATE FUNCTION f(" ++ signature ++ ") RETURNS " ++ result ++ " AS 'SELECT 1' LANGUAGE sql"
  let .ok (.routine r) := Advanced.parse sql | none
  let decision ← decide? r (Json.mkObj [("tables",.arr #[]),("routineInvocationTypes",toJson types)])
  return decision.report

private def diagnostic (code family : String) : Option Json :=
  let stage := if code == "42883" then "candidate-lookup" else "argument-resolution"
  some (Json.mkObj [("stage",stage),("sqlstate",code),("family",family)])

private def success (types : List String) : Option Json :=
  some (Json.mkObj [("stage","argument-resolution"),("sqlstate","00000"),("resolvedTypes",toJson types)])

-- An array concrete type can fill an element slot. Its rank is immaterial.
#guard inspect "anyelement, anyelement" "anyelement" [none,some "int[][3]"] ==
  success ["integer[]","integer[]"]
#guard inspect "anyelement, anyarray" "anyelement" [some "int[]",none] ==
  diagnostic "42704" "simple"
#guard inspect "anyelement" "anyarray" [some "int[]"] == diagnostic "42704" "simple"
#guard inspect "anyelement, anyarray" "anyelement" [some "int[]",some "int[][]"] ==
  diagnostic "42883" "simple"
#guard inspect "anyarray" "anyarray" [some "interval"] == diagnostic "42883" "shape"
#guard inspect "anyrange" "anyelement" [some "int4range[]"] == diagnostic "42883" "shape"
#guard inspect "anymultirange" "anyelement" [some "int4multirange[]"] == diagnostic "42883" "shape"
#guard inspect "anycompatible, anycompatiblenonarray" "int" [some "int[]",none] ==
  diagnostic "42883" "shape"

-- A surviving compatible array cannot supply a second array OID.
#guard inspect "anycompatible, anycompatible" "anycompatiblearray" [some "integer[]",some "bigint[]"] ==
  diagnostic "42704" "compatible"
#guard inspect "anycompatible, anycompatible, anycompatible" "anycompatible"
    [some "time[]",some "interval[]",none] == success ["interval[]","interval[]","interval[]"]
#guard inspect "anycompatible, anycompatible" "anycompatible" [some "time",some "interval"] ==
  diagnostic "42883" "compatible"

-- The return type requires an array before a missing compatible range
-- could be diagnosed. Removing that requirement exposes the range error.
#guard inspect "anycompatiblerange, anycompatible" "anycompatiblearray" [none,some "int[]"] ==
  diagnostic "42704" "compatible"
#guard inspect "anycompatiblerange, anycompatible" "anycompatible" [none,some "int[]"] ==
  diagnostic "42804" "compatible"
#guard inspect "anycompatible, anycompatible" "int" [some "public.custom[]",none] == none
#guard inspect "anycompatible, anycompatible" "int" [some "int[2147483648]",none] == none

#guard inspect "anyelement, anyarray, anyrange" "anyelement" [some "integer[]",none,none] ==
  diagnostic "42704" "simple"
#guard inspect "anyelement, anyrange, anyarray" "anyelement" [some "integer[]",none,none] ==
  diagnostic "42804" "simple"
#guard inspect "anyelement, anyrange, anycompatible, anycompatiblearray" "anyelement"
  [some "integer",none,some "integer[]",none] == diagnostic "42704" "compatible"
#guard inspect "anyelement, anymultirange, anycompatible, anycompatiblearray" "anyelement"
  [none,none,some "integer[]",none] == diagnostic "42804" "simple"

example (a : UnknownArguments.Assignment r) (seen : observesArray (a.family common) = true)
    (oid : SelectContract.ScalarType) :
    ¬ Selects common (a.family common) (.bound oid.arrayElement) :=
  fun selection => no_array_oid seen oid selection.bound_accepts

example (w : PLpgSQL.PolymorphicOperator.MissingOffset r t) :
    nullInputAction? r [true] = nullInputAction? r [false] :=
  (w.enters true).trans (w.enters false).symm

end SQLean.Tests.PolymorphicArrays
