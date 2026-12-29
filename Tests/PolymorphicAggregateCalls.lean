import SQLean.RoutineContract.PolymorphicAggregateCalls

namespace SQLean.Tests.PolymorphicAggregateCalls
open Advanced SelectContract RoutineContract PolymorphicAggregateCalls
open Lean (Json toJson)

private def step :=
  "CREATE FUNCTION public.collect_one(anyarray,anyelement) RETURNS anyarray LANGUAGE SQL AS 'SELECT $1 || $2'"
private def finish :=
  "CREATE FUNCTION public.done(anyarray) RETURNS anyarray LANGUAGE SQL AS 'SELECT $1'"
private def concrete :=
  "CREATE FUNCTION public.ints_only(int[]) RETURNS int[] LANGUAGE SQL AS 'SELECT $1'"

private def definition (inputs state : String) (last := "done") :=
  "CREATE AGGREGATE collected(" ++ inputs ++ ") (sfunc=collect_one, stype=" ++ state ++
  ", finalfunc=" ++ last ++ ", initcond='{}')"

private def doc (funcs : List String) :=
  Json.mkObj [("tables",.arr #[]),("routineRegistry",Json.mkObj [
    ("searchPath",toJson ["public"]),("definitions",toJson funcs)])]

private def create (sql : String) : Option String := do
  let .ok (.callableDefinition cmd) := Advanced.parse sql | none
  let d ← create? (doc [step,finish,concrete]) cmd
  return (d.decision.issue.map Prod.fst).getD "created"

#guard create (definition "int" "int[]") == some "created"
#guard create (definition "anyelement" "anyarray") == some "created"
#guard create (definition "int" "anyarray" "ints_only") == some "state"
#guard create (definition "anyelement" "int[]") == some "transition"
#guard create (definition "anyelement" "anyarray" "ints_only") == some "final"
#guard create (definition "int" "int[]" "absent") == none
#guard create (definition "text" "text[]") == none
#guard create (definition "int" "int[]" |>.replace "initcond" "other") == none
#guard create (definition "int" "int[]" |>.replace "sfunc=" "sfunc=done,sfunc=") == none

private def use (sql : String) (func := step) : Option (List ScalarType) := do
  let table : CatalogTable := {name := "items",columns := [
    {name := "id",type := ScalarType.int32.dataType},
    {name := "category",type := ScalarType.text.dataType}]}
  let .ok (.query q) := Advanced.parse sql | none
  let env := (doc [func,finish]).setObjVal! "aggregateDefinition" (.str (definition "anyelement" "anyarray"))
  let inv ← direct? .basicV37 [table] env q
  return inv.checked.columns.map (·.type.base)

private def groupCall := "SELECT category, collected(id) FROM items GROUP BY category ORDER BY category"

#guard use groupCall == some [.text,.array .int32]
#guard use "SELECT collected(id + 1) FROM items" == some [.array .int32]
#guard use (groupCall ++ " DESC") == none
#guard use (groupCall.replace "collected(id)" "collected(category)") == none
#guard use (groupCall.replace "collected(id)" "collected(*)") == none
#guard use (groupCall.replace "collected(id)" "collected(unknown_field)") == none
#guard use groupCall (step.replace "SELECT $1 || $2" "SELECT $2") == none
#guard use "SELECT collected(id) FROM items WHERE id > 0" == none

end SQLean.Tests.PolymorphicAggregateCalls
