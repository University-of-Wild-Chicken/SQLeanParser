import SQLean.RoutineContract.TargetList

namespace SQLean.Tests.PolymorphicTargetList
open Advanced RoutineContract RoutineContract.TargetList
open Lean (Json toJson)

private def inspect (sql : String) (strict := false) (install := false) :
    Option (String × List (Name × String × Bool)) := do
  let src := "CREATE FUNCTION public.f(a anyelement) RETURNS anyelement LANGUAGE SQL " ++
    (if strict then "STRICT " else "") ++ "AS 'SELECT a + 1'"
  let .ok (.routine r) := Advanced.parse src | none
  let direct := Json.mkObj [("tables",.arr #[]),("routineNamedCall",toJson sql)]
  let doc := if install then direct.setObjVal! "routineRegistry" (Json.mkObj
    [("searchPath",toJson ["public"]),("definitions",toJson [src])]) else direct
  let b ← TargetList.check? r doc sql
  if let some issue := b.issue then return (issue.code,[])
  let names ← b.slots.mapM fun s => do
    let .ready _ _ _ p a _ := s.binding | none
    return (p.name,UnknownArguments.label p.column.type.base,a != .enterBody)
  return ("ok",names)

#guard inspect "SELECT public.f(42) AS a, public.f(4.5) AS a" ==
  some ("ok",[("a","integer",false),("a","numeric",false)])
#guard inspect "SELECT f(1), f(2), f(3)" false true ==
  some ("ok",[("f","integer",false),("f","integer",false),("f","integer",false)])
#guard inspect "SELECT public.f(NULL::boolean), public.f(2)" true ==
  some ("ok",[("f","boolean",true),("f","integer",false)])
#guard inspect "SELECT public.f(NULL::boolean), public.f(2)" ==
  some ("postgresql.42883",[])
#guard inspect "SELECT public.f(TRUE), public.f(2)" ==
  some ("postgresql.42883",[])
#guard inspect "SELECT public.f(TRUE), public.f(NULL)" ==
  some ("postgresql.42804",[])
#guard inspect "SELECT public.f(), public.f(NULL)" == some ("postgresql.42883",[])
#guard inspect "SELECT public.f(NULL), public.f()" == some ("postgresql.42804",[])
#guard inspect "SELECT f(1), f(missing(2,3))" false true == some ("postgresql.42883",[])
#guard inspect "SELECT f(1), f(multirange(missing(2,3)))" false true == some ("postgresql.42883",[])
#guard inspect "SELECT f(1), f(missing(2))" false true == none
#guard inspect "SELECT f(1), f(2)" == none
#guard inspect "SELECT public.f(1)" == none
#guard inspect "SELECT public.f(1), public.g(2)" == none
#guard inspect "SELECT public.f(1), 2" == none
#guard inspect "SELECT public.f(1), public.f(2) FROM t" == none
#guard inspect "SELECT public.f(1), public.f(2) ORDER BY 1" == none
#guard inspect "SELECT public.f(1), public.f(2) LIMIT 0" == none
#guard inspect "SELECT public.f(1), public.f(2) WHERE false" == none
#guard inspect "SELECT public.f(1), public.f(2); SELECT 3" == none
#guard inspect "SELECT public.f(TRUE), public.f(FALSE)" == none

example (b : Batch r doc sql) (ok : b.issue = none) (i : Nat) (item : Advanced.SelectItem)
    (seen : b.items[i]? = some item) :
    ∃ x : Slot r doc, b.slots[i]? = some x ∧ x.item = item ∧ x.binding.Valid :=
  b.atPosition ok seen

end SQLean.Tests.PolymorphicTargetList
