import SQLean.RoutineContract.ConcreteInvocation
import SQLean.RoutineContract.InputCalls

namespace SQLean.Tests.ConcreteInvocation
open Advanced RoutineContract RoutineContract.NamedArguments
open Lean (Json toJson)

private def scalar (name : String) := "CREATE FUNCTION " ++ name ++
  "(x anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT x'"

private def caller (sql : String) (path defs : List String) : Json := Json.mkObj [
  ("tables",.arr #[]),("routineNamedCall",toJson sql),("routineRegistry",Json.mkObj [
    ("searchPath",toJson path),("definitions",toJson defs)])]

private def inspect (src sql : String) (doc : Json) : Option (Bool × List String) := do
  let .ok (.routine r) := Advanced.parse src | none
  let sel ← ConcreteInvocation.select? r doc sql
  let .ok call ← sel.base.request.uniform? | none
  let checked ← InputCalls.evaluate? sel.base call
  let (types,_) ← checked.decision.inputs
  return (sel.witness.isSome,types.map UnknownArguments.label)

private def lookup (src sql : String) (path defs : List String) :=
  inspect src sql (caller sql path defs)

private def path := ["pg_catalog","public"]
private def entry := [scalar "public.f"]
private def exampleCall := "SELECT f(7)"

#guard lookup (scalar "f") exampleCall path entry == some (true,["integer"])
#guard lookup (scalar "f") "SELECT public.f(7)" path entry == some (true,["integer"])
#guard lookup (scalar "f") "SELECT f(x=>true)" path entry == some (true,["boolean"])
#guard lookup (scalar "f") "SELECT * FROM f(ARRAY[7])" path entry == some (true,["integer[]"])
#guard lookup (scalar "app.f") exampleCall ["app"] [scalar "app.f"] == some (true,["integer"])
#guard lookup (scalar "app.f") exampleCall ["pg_catalog","app"] [scalar "app.f"] ==
  some (true,["integer"])
#guard lookup (scalar "f") exampleCall ["public"] entry == some (false,["integer"])

private def packed := "CREATE FUNCTION app.packed(x anyelement, VARIADIC y anyarray) " ++
  "RETURNS anyelement LANGUAGE SQL AS 'SELECT x'"
#guard lookup packed "SELECT packed(1,VARIADIC ARRAY[2,3])" ["app"] [packed] ==
  some (true,["integer","integer[]"])
private def proc := "CREATE PROCEDURE public.p(INOUT a anyelement, OUT b anyelement) " ++
  "LANGUAGE SQL AS 'SELECT $1,$1'"
#guard lookup proc "CALL p(3,NULL)" path [proc] == some (true,["integer"])

#guard lookup (scalar "f") exampleCall ["public","pg_catalog"] entry == none
#guard lookup (scalar "f") exampleCall ["other","public"] entry == none
#guard lookup (scalar "f") exampleCall path (entry ++ entry) == none
#guard lookup (scalar "f") exampleCall path [scalar "app.f"] == none
#guard lookup (scalar "f") exampleCall path [scalar "public.g"] == none
#guard lookup (scalar "f") exampleCall path [(scalar "public.f").replace "SELECT x" "SELECT NULL"] == none
#guard lookup (scalar "f") "SELECT other.f(7)" path entry == none
#guard lookup (scalar "f") "SELECT f(7); SELECT f(8)" path entry == none
#guard lookup (scalar "int4") "SELECT int4(7)" path [scalar "public.int4"] == none
#guard lookup (scalar "abs") "SELECT abs(7)" path [scalar "public.abs"] == none
#guard inspect (scalar "f") exampleCall
    ((caller exampleCall path entry).setObjVal! "routineInvocationTypes" (toJson ["text"])) == none
#guard inspect (scalar "f") exampleCall (caller "SELECT f(true)" path entry) == none

example {q : Request r sql} (w : ConcreteInvocation.Witness doc source q) :
    CallContract.visibleNamed w.registry q.cmd =
      CallContract.visibleNamed w.registry {q.cmd with schema := none} :=
  w.visible.2.trans w.visible.1.symm

end SQLean.Tests.ConcreteInvocation
