import SQLean.RoutineContract.PositionalArguments

namespace SQLean.Tests.PolymorphicPositional
open SQLean SQLean.RoutineContract SQLean.RoutineContract.PositionalArguments
open Lean (Json toJson)

private def inspect (sql : String) (types : List (Option String)) : Option (String × Option Json) := do
  let .ok (.routine r) := Advanced.parse sql | none
  let raw ← decode? (Json.mkObj [("tables",.arr #[]),("routinePositionalTypes",toJson types)])
  let d ← PositionalArguments.decide? r raw
  return (d.stage,d.inputs.map labels)

private def packed (ts : List (Option String)) : Option (String × Option Json) :=
  some ("packed",some (toJson ts))

private def fn (signature : String) : String :=
  "CREATE FUNCTION f(" ++ signature ++ ") RETURNS int AS 'SELECT 1' LANGUAGE sql"

private def simple := fn "anyelement, variadic anyarray"
private def common := fn "anycompatible, variadic anycompatiblearray"

#guard inspect simple [] == some ("arity",none)
#guard inspect simple [some "int"] == some ("arity",none)
#guard inspect simple [none,none] == some ("argument-resolution",none)
#guard inspect common [none,none] == packed [none,some "text[]"]
#guard inspect simple [some "int",some "bigint"] == some ("candidate-lookup",none)
#guard inspect common [some "int",some "bigint"] == packed [some "bigint",some "bigint[]"]
#guard inspect common [some "int[]",some "bigint[]"] == some ("variadic-packing",none)
#guard inspect simple [some "int[]",some "bigint[]"] == some ("candidate-lookup",none)
#guard inspect simple [none,some "integer",none] == packed [none,some "integer[]"]
#guard inspect simple [some "integer",none,none] == packed [some "integer",some "integer[]"]
#guard inspect simple [some "unlisted",none] == none
#guard inspect simple [some "int[2147483648]",none] == none

private def withDefault := fn "a anyelement, b anyelement = null, c bool = true"
#guard inspect withDefault [] == some ("arity",none)
#guard inspect withDefault [some "int"] ==
  some ("positional",some (labels [some .int32,none,some .bool]))

private def proc := "CREATE PROCEDURE p(a anyelement, OUT b anyelement) LANGUAGE sql AS 'SELECT $1'"
#guard inspect proc [some "int"] == some ("arity",none)
#guard inspect proc [some "int",none] == some ("positional",some (labels [some .int32]))
#guard inspect proc [some "int",some "int"] == none

example (p q : Packed e) : p.types = q.types := p.unique q
example (p : Packed e) (leading : List Bool) (tail : List Bool) :
    variadicNullAction? p.instance_ leading (.expanded (true :: tail)) =
    variadicNullAction? p.instance_ leading (.packed false) := p.strict leading (by simp)
example (p : TypedSkip r) : nullInputAction? r p.flags = some .returnNull := p.skipped

end SQLean.Tests.PolymorphicPositional
