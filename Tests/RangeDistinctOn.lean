import SQLean.RoutineContract.RangeDistinctOn

namespace SQLean.Tests.RangeDistinctOn
open RoutineContract RoutineContract.RangeDistinctOn

private inductive Expected where
  | resolved (wanted sorted : List Nat) (width : Nat) (state : Option String := none)
  | order (index : Nat) (code : String)
  | key (index : Nat) (code : String)
  deriving BEq

private def query (keys targets tail : String) : Option Expected := do
  let src := "CREATE FUNCTION f(a anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT $1'"
  let .ok (.routine r) := Advanced.parse src | none
  let call ← NamedArguments.read? r ("SELECT DISTINCT ON (" ++ keys ++ ") " ++ targets ++
    " FROM public.f(1) WITH ORDINALITY AS t(a,k) " ++ tail)
  let d ← NamedArguments.decide? call
  let range ← DeclaredRange.certify? d
  let p ← RangeProjection.project? call.tree (RangeProjection.visible? range.2)
  let cert ← RoutineContract.RangeDistinctOn.check? p
  match cert.result with
  | .badOrder i code _ => return .order i code
  | .badKey _ _ i code _ => return .key i code
  | .resolved sort onKeys .. =>
    let refs := references (RangeOrder.context call.tree cert.proof) sort onKeys
    return .resolved refs.wanted refs.sorted refs.width refs.sqlstate

#guard query "k" "*" "" == some (.resolved [1] [] 2)
#guard query "a" "*" "ORDER BY 1" == some (.resolved [0] [0] 2)
#guard query "a,k" "*" "ORDER BY k" == some (.resolved [0,1] [1] 2)
#guard query "a,k" "*" "ORDER BY k,t,a" == some (.resolved [0,1] [1,2,0] 3 (some "42P10"))
#guard query "k" "a AS k" "ORDER BY k" == some (.resolved [0] [0] 1)
#guard query "k" "a AS k" "ORDER BY t.k" == some (.resolved [0] [1] 2 (some "42P10"))
#guard query "2" "a,a" "ORDER BY t.a" == some (.resolved [1] [0] 2 (some "42P10"))
#guard query "2,1" "a,a" "ORDER BY t.a,2" == some (.resolved [1,0] [0,1] 2)
#guard query "a,a" "k" "ORDER BY a,k,a" == some (.resolved [1,1] [1,0,1] 2)
#guard query "a IS NULL" "k" "ORDER BY NULL IS NOT DISTINCT FROM t.a" == some (.resolved [1] [1] 2)
#guard query "t IS NULL" "k" "ORDER BY t IS NOT DISTINCT FROM NULL" ==
  some (.resolved [2] [1] 3 (some "42P10"))
#guard query "1,x" "NULL AS x,NULL AS x" "" == some (.resolved [0,0] [] 2)
#guard query "1,x" "NULL AS x,NULL AS x" "ORDER BY 1" == some (.key 1 "42702")
#guard query "1,x" "NULL AS x,NULL AS x" "ORDER BY 1,2" == some (.resolved [0,0] [0,1] 2)
#guard query "0" "a" "ORDER BY k,bad" == some (.order 1 "42703")
#guard query "a,missing" "a" "ORDER BY k" == some (.key 1 "42703")
#guard query "x" "a AS x,k AS x" "" == some (.key 0 "42702")
#guard query "0" "a" "" == some (.key 0 "42P10")
#guard query "2147483648" "a" "" == some (.key 0 "42601")
#guard query "t.a" "k" "ORDER BY a USING OPERATOR(pg_catalog.>)" == some (.resolved [1] [1] 2)
#guard (query "t.a" "k" "ORDER BY a USING OPERATOR(public.>)").isNone
#guard (query "a" "k" "ORDER BY a USING =").isNone
#guard (query "k IS NULL AND a IS NULL" "a" "").isNone

end SQLean.Tests.RangeDistinctOn
