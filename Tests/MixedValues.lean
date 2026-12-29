import SQLean.RoutineContract.MixedValues

namespace SQLean.Tests.MixedValues
open Advanced RoutineContract RoutineContract.NamedArguments
open RoutineContract.NamedArguments.MixedValues

private def plan (params result behavior args rows : String) :
    Option (List String × List (List Bool × NullInputAction) × Bool) := do
  let src := "CREATE FUNCTION f(" ++ params ++ ") RETURNS " ++ result ++ " " ++
    behavior ++ " LANGUAGE SQL AS 'SELECT $1'"
  let .ok (.routine r) := Advanced.parse src | none
  let caller := "SELECT public.f(" ++ args ++ ") FROM (VALUES " ++ rows ++ ") AS v(x,y)"
  let q ← request? r caller
  let scan ← check? q
  let types ← scan.selected.types
  let calls ← scan.entries.mapM fun e => do
    let (_,flags) ← e.decision.inputs
    return (flags,← e.action)
  return (types.map UnknownArguments.label,calls,scan.selected.enters)

private def strict := plan "a anyelement,b anyelement" "anyelement" "STRICT"

#guard strict "b=>y,a=>x" "(NULL,2),(3,NULL),(4,5)" ==
  some (["integer","integer"], [([true,false],.returnNull),
    ([false,true],.returnNull),([false,false],.enterBody)],true)
#guard strict "x,v.y" "(NULL,2),(3,NULL)" ==
  some (["integer","integer"],[([true,false],.returnNull),([false,true],.returnNull)],false)
#guard strict "x,x" "(NULL,2),(1,NULL)" ==
  some (["integer","integer"],[([true,true],.returnNull),([false,false],.enterBody)],true)
#guard plan "a anyelement" "setof anyelement" "STRICT" "v.x" "(NULL,3),(1,NULL)" ==
  some (["integer"],[([true],.returnEmptySet),([false],.enterBody)],true)
#guard plan "a anycompatible,b anycompatible" "anycompatible" "" "x,y" "(NULL,1),(2::bigint,NULL)" ==
  some (["bigint","bigint"],[([true,false],.enterBody),([false,true],.enterBody)],true)
#guard plan "VARIADIC a anyarray" "anyelement" "STRICT" "x,y" "(NULL,NULL),(1,2)" ==
  some (["integer[]"],[([false],.enterBody),([false],.enterBody)],true)
#guard plan "VARIADIC a anyarray" "anyelement" "STRICT" "VARIADIC x" "(NULL,NULL),(ARRAY[1],2)" ==
  some (["integer[]"],[([true],.returnNull),([false],.enterBody)],true)
#guard (strict "x,y" "(NULL,1),(2::bigint,NULL)").isNone
#guard (strict "x,y" "(1,NULL),('bad',2)").isNone

private def missing : Option String := do
  let src := "CREATE FUNCTION f(anyelement,anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT $1'"
  let .ok (.routine r) := Advanced.parse src | none
  let .error e ← readResult? r "SELECT public.f(x,missing) FROM (VALUES (1),(NULL)) v(x)" | none
  return e.failure.state
#guard missing == some "42703"

example (b : Batch q) (skipped : b.selected.action ≠ some .enterBody) :
    ∀ entry ∈ b.entries, entry.action ≠ some .enterBody :=
  fun entry mem h => skipped (b.enter_iff.mpr ⟨entry,mem,h⟩)

end SQLean.Tests.MixedValues

