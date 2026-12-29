import SQLean.RoutineContract.UnknownArguments

namespace SQLean.Tests.PolymorphicMixed
open SQLean SQLean.RoutineContract.UnknownArguments
open Lean (Json toJson)

private def simple : List Member :=
  [⟨⟨false,.array⟩,some .int32⟩, ⟨⟨false,.element⟩,some .int64⟩]

private def linked : List Member :=
  [⟨⟨true,.range⟩,some .int32⟩, ⟨⟨true,.element⟩,some .int64⟩]

example (ht : t ∈ stockTypes) : ¬ Selects false simple (.bound t) :=
  noTarget_excludes_selection (by decide) ht

example (ht : t ∈ stockTypes) : ¬ Selects true linked (.bound t) :=
  noTarget_excludes_selection (by decide) ht

private def report? (signature : String) (types : List (Option String)) : Option Json := do
  let sql := "create function f(" ++ signature ++ ") returns int as 'select 1' language sql"
  let .ok (.routine r) := Advanced.parse sql | none
  let d ← decide? r (Json.mkObj [("tables",.arr #[]),("routineInvocationTypes",toJson types)])
  return d.report

private def refused (family : String) : Option Json :=
  some (Json.mkObj [("stage","candidate-lookup"),("family",family),("sqlstate","42883")])

private def rangeArgs := "anycompatiblerange, anycompatible, anycompatible"
#guard report? rangeArgs [some "int4range",some "bigint",none] == refused "compatible"
#guard report? rangeArgs [some "int8range",some "integer",none] ==
  some (Json.mkObj [("stage","argument-resolution"),("sqlstate","00000"),
                    ("resolvedTypes",toJson ["int8range","bigint","bigint"])])
#guard report? rangeArgs [none,some "integer",some "bigint"] ==
  some (Json.mkObj [("stage","argument-resolution"),("family","compatible"),("sqlstate","42804")])
#guard report? "anyarray, anyelement" [some "date[]",some "timestamp"] == refused "simple"
#guard report? "anycompatiblenonarray, anycompatible" [some "integer[]",none] == refused "shape"
#guard report? "anyarray" [some "integer"] == refused "shape"
#guard report? "anyarray" [some "no_such_type"] == none
#guard report? "anyarray, anyelement" [some "integer"] == none
#guard report? "anyelement, anyelement" [some "integer[]",none] ==
  some (Json.mkObj [("stage","argument-resolution"),("sqlstate","00000"),
                    ("resolvedTypes",toJson ["integer[]","integer[]"])])

end SQLean.Tests.PolymorphicMixed
