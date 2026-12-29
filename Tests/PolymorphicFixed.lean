import SQLean.RoutineContract.UnknownArguments

namespace SQLean.Tests.PolymorphicFixed
open SQLean SQLean.RoutineContract SQLean.RoutineContract.UnknownArguments
open Lean (Json toJson)

private def inspect (signature : String) (types : List (Option String)) (strict := false) :
    Option (Json × Bool) := do
  let sql := "CREATE FUNCTION f(" ++ signature ++ ") RETURNS int AS 'SELECT 1' LANGUAGE sql" ++
    (if strict then " STRICT" else "")
  let .ok (.routine r) := Advanced.parse sql | none
  let result ← decide? r (Json.mkObj [("tables",.arr #[]),("routineInvocationTypes",toJson types)])
  let skip := match result with
    | .resolved a .. => (skips? a).isSome
    | _ => false
  return (result.report,skip)

private def refusal (family : String) : Option (Json × Bool) :=
  some (Json.mkObj [("stage","candidate-lookup"),("sqlstate","42883"),("family",family)],false)

private def selected (types : List String) (skip := false) : Option (Json × Bool) :=
  some (Json.mkObj [("stage","argument-resolution"),("sqlstate","00000"),("resolvedTypes",toJson types)],skip)

-- A fixed-position rejection precedes both unknown family and STRICT decisions.
#guard inspect "integer, anyelement" [some "bigint",none] true == refusal "fixed"
#guard inspect "anyarray, boolean" [none,some "text"] == refusal "fixed"
#guard inspect "integer[], anycompatible" [some "smallint[]",none] ==
  selected ["integer[]","text"]
#guard inspect "text, anycompatible" [some "varchar(9)",none] true == selected ["text","text"] true
#guard inspect "text, anycompatible" [some "varchar(9)",none] == selected ["text","text"]
#guard inspect "anyenum" [some "date"] == refusal "shape"
#guard inspect "anyenum" [some "public.mood"] == none
#guard inspect "text, anycompatible" [some "varchar(0)",none] == none
#guard inspect "anyelement, anyarray" [none,some "varchar(9)[2147483647]"] ==
  selected ["varchar","varchar[]"]
#guard inspect "anyelement, anyarray" [none,some "varchar(9)[2147483648]"] == none
#guard inspect "anyelement, anyarray" [none,some "int ARRAY[2147483648]"] == none
#guard inspect "anyelement, anyarray" [none,some "int[][2147483648]"] == none
#guard inspect "integer, anyelement" [some "integer"] == none
#guard inspect "anyelement, anyarray" [some "int4range",none] ==
  selected ["int4range","int4range[]"]
#guard inspect "anyarray, anyelement" [some "int4multirange[]",none] ==
  selected ["int4multirange[]","int4multirange"]
#guard inspect "anyelement, anyrange" [none,some "int4range"] ==
  selected ["integer","int4range"]
#guard inspect "anycompatible, anycompatible" [none,some "time"] == selected ["time","time"]
#guard inspect "anyelement, anyelement" [some "interval",none] == selected ["interval","interval"]
#guard inspect "anyelement, anyelement" [none,none] true ==
  some (Json.mkObj [("stage","argument-resolution"),("sqlstate","42804"),("family","simple")],false)

example {a : UnknownArguments.Assignment r} (h : Skips a) (arity : a.raw.length = 3) (x y : Bool) :
    nullInputAction? r [x,true,y] = some .returnNull :=
  h.all_images (by simp [arity]) (by simp)

end SQLean.Tests.PolymorphicFixed
