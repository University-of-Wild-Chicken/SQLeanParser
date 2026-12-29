import SQLean.RoutineContract.SearchPath
import SQLean.RoutineContract.MixedValues
import SQLean.RoutineContract.RangeProjection

namespace SQLean.Tests.PolymorphicSearchPath
open Advanced RoutineContract RoutineContract.NamedArguments
open Lean (Json toJson)

private def src (n : String) := "CREATE FUNCTION " ++ n ++
  "(x anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT x'"

private def schema (sql : String) (registry : Option (List String)) : Json :=
  Json.mkObj ([("tables",.arr #[]),("routineNamedCall",toJson sql)] ++
    registry.toList.map fun defs => ("routineRegistry", Json.mkObj [
      ("searchPath",toJson ["public"]),("definitions",toJson defs)]))

private def lookup (name sql : String) (defs : Option (List String)) : Option (Name × Bool) := do
  let .ok (.routine r) := Advanced.parse (src name) | none
  let q ← SearchPath.select? r (schema sql defs) sql
  return (q.request.cmd.name,q.search.isSome)

private def single := some [src "public.f"]

#guard lookup "f" "SELECT public.f(1)" none == some ("f",false)
#guard lookup "f" "SELECT f(1)" single == some ("f",true)
#guard lookup "f" "SELECT f(x=>1)" single == some ("f",true)
#guard lookup "f" "SELECT x, pg_typeof(x) FROM f(1) x" single == some ("f",true)
#guard lookup "f" "SELECT * FROM f(1) AS t(n)" single == some ("f",true)
#guard lookup "f" "SELECT f(x) FROM (VALUES (1), (NULL)) v(x)" single == some ("f",true)
#guard lookup "f" "SELECT f(1)" none == none
#guard lookup "f" "SELECT f(1)" (some []) == none
#guard lookup "f" "SELECT f(1)" (some [src "public.f",src "public.f"]) == none
#guard lookup "f" "SELECT f(1)" (some [src "public.g"]) == none
#guard lookup "f" "SELECT f(1)" (some [src "other.f"]) == none
#guard lookup "f" "SELECT g(1)" single == none
#guard lookup "f" "SELECT f(1); SELECT f(2)" single == none
#guard lookup "f" "SELECT 3, f(1)" single == none
#guard lookup "concat" "SELECT concat(1)" (some [src "public.concat"]) == none
#guard lookup "int4" "SELECT int4(1)" (some [src "public.int4"]) == none

private def inputs (expr : String) (extra := "") : Option (List String × List Bool) := do
  let .ok (.routine r) := Advanced.parse (src "f") | none
  let sql := "SELECT f(" ++ expr ++ ")" ++ extra
  let q ← SearchPath.select? r (schema sql single) sql
  let .ok call ← q.request.uniform? | none
  let d ← decide? call
  let (types,flags) ← d.inputs
  return (types.map UnknownArguments.label,flags)

#guard inputs "multirange(int4range(1,2))" == some (["int4multirange"],[false])
#guard inputs "multirange(pg_catalog.int8range(2,2))" == some (["int8multirange"],[false])
#guard inputs "pg_catalog.multirange(numrange(0.12,1.2))" == some (["nummultirange"],[false])
#guard inputs "numrange(numrange(0.1,0.2))" == some (["numrange"],[false])
#guard inputs "int4range(int8range(1,2))" == none
#guard inputs "multirange(numrange(1.2,0.12))" == none
#guard inputs "multirange(int4range(1,2),int4range(3,4))" == none
#guard inputs "array_append(ARRAY[v.x],y)" " FROM (VALUES (NULL::int,NULL::int)) v(x,y)" ==
  some (["integer[]"],[false])
#guard inputs "pg_catalog.array_append(ARRAY[x],v.y)" " FROM (VALUES (1,2),(3,4)) v(x,y)" ==
  some (["integer[]"],[false])
#guard inputs "array_append(ARRAY[x],y)" " FROM (VALUES (1,TRUE)) v(x,y)" == none

example {q : Request r sql} (w : SearchPath.Witness doc source q) :
    CallContract.visibleNamed w.registry q.cmd =
      CallContract.visibleNamed w.registry {q.cmd with schema := none} :=
  w.visible.2.trans w.visible.1.symm

end SQLean.Tests.PolymorphicSearchPath
