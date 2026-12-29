import SQLean.RoutineContract.RangeOrder

namespace SQLean.Tests.RangeOrder
open RoutineContract RoutineContract.RangeOrder SelectContract

private inductive Expected where
  | ok (keys : List (Site × Option Nat × ScalarType))
  | error (index : Nat) (code : String)
  | overflow (code : String)
  deriving BEq

private def query (targets tail : String) : Option Expected := do
  let src := "CREATE FUNCTION f(a anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT $1'"
  let .ok (.routine r) := Advanced.parse src | none
  let call ← NamedArguments.read? r ("SELECT " ++ targets ++
    " FROM public.f(1) WITH ORDINALITY AS t(a,k) " ++ tail)
  let d ← NamedArguments.decide? call
  let range ← DeclaredRange.certify? d
  let p ← RangeProjection.project? call.tree (RangeProjection.visible? range.2)
  let order ← RoutineContract.RangeOrder.check? p
  match order.result with
  | .failed i code _ => return .error i code
  | .wide .. => return .overflow (← order.result.sqlstate)
  | .ordered ks _ _ => return .ok (ks.map fun k => (k.site,k.index,k.column.type.base))

#guard query "DISTINCT *" "" == some (.ok [])
#guard query "k AS a" "ORDER BY a DESC, t.a NULLS FIRST, k" ==
  some (.ok [(.label,some 0,.int64),(.input,none,.int32),(.input,none,.int64)])
#guard query "t.*, t.a" "ORDER BY 3, a" ==
  some (.ok [(.ordinal,some 2,.int32),(.label,some 0,.int32)])
#guard query "DISTINCT t.a" "ORDER BY a" == some (.ok [(.label,some 0,.int32)])
#guard query "DISTINCT t.a" "ORDER BY t.a" == some (.ok [(.input,none,.int32)])
#guard query "DISTINCT t.a" "ORDER BY k" == some (.overflow "42P10")
#guard query "DISTINCT t.a" "ORDER BY k, missing" == some (.error 1 "42703")
#guard query "a" "ORDER BY k, 2" == some (.error 1 "42P10")
#guard query "a" "ORDER BY 0" == some (.error 0 "42P10")
#guard query "a" "ORDER BY -1" == some (.error 0 "42P10")
#guard query "a" "ORDER BY -2147483648" == some (.error 0 "42601")
#guard query "a" "ORDER BY '1'" == some (.error 0 "42601")
#guard query "a" "ORDER BY FALSE" == some (.error 0 "42601")
#guard query "t.*,t.k AS a" "ORDER BY a" == some (.error 0 "42702")
#guard query "a AS n" "ORDER BY n IS NULL" == some (.error 0 "42703")
#guard query "k AS n" "ORDER BY t.a IS NULL" == some (.ok [(.input,none,.bool)])
#guard query "a" "ORDER BY t.a, k, NOT t.k" == some (.error 2 "42804")
#guard query "k" "WHERE FALSE ORDER BY o.x" == some (.error 0 "42P01")
#guard query "NULL AS x, NULL AS x" "ORDER BY x,x" == some (.error 1 "42702")
#guard query "NULL AS x, NULL AS x" "ORDER BY 2,x" == some (.error 1 "42702")
#guard query "NULL AS x, NULL AS x" "ORDER BY 1,2,x" ==
  some (.ok [(.ordinal,some 0,.text),(.ordinal,some 1,.text),(.label,some 0,.text)])
#guard query "a" "ORDER BY a USING >" == some (.ok [(.label,some 0,.int32)])
#guard query "a" "ORDER BY k USING OPERATOR(pg_catalog.<)" == some (.ok [(.input,none,.int64)])
#guard (query "a" "ORDER BY a USING =").isNone
#guard query "a" "ORDER BY k LIMIT 1" == some (.ok [(.input,none,.int64)])
#guard (query "k" "ORDER BY t.unbound").isNone
-- DISTINCT ON has a separate certificate in RangeDistinctOn.
#guard (query "DISTINCT ON (a) a,k" "ORDER BY a").isNone
#guard query "a IS NULL AS x, k IS NULL AS x" "ORDER BY x" == some (.error 0 "42702")
#guard query "DISTINCT a" "ORDER BY a IS NULL" == some (.overflow "42P10")
#guard query "DISTINCT a IS NULL" "ORDER BY NULL IS NOT DISTINCT FROM t.a" ==
  some (.ok [(.input,none,.bool)])
#guard query "DISTINCT t IS NULL" "ORDER BY t IS NOT DISTINCT FROM NULL" == some (.overflow "42P10")
#guard (query "k" "ORDER BY (a IS NULL) AND (k IS NULL)").isSome
#guard (query "DISTINCT k" "ORDER BY (a IS NULL) AND (k IS NULL)").isNone

end SQLean.Tests.RangeOrder
