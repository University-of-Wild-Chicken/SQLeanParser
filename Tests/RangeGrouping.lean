import SQLean.RoutineContract.RangeGrouping

namespace SQLean.Tests.RangeGrouping
open RoutineContract RoutineContract.RangeGrouping

private def query (head tail : String) : Option (Stage × Option String × Option Nat) := do
  let src := "CREATE FUNCTION f(a anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT $1'"
  let .ok (.routine r) := Advanced.parse src | none
  let call ← NamedArguments.read? r ("SELECT " ++ head ++ " FROM public.f(1) WITH ORDINALITY AS t(a,k) " ++ tail)
  let decision ← NamedArguments.decide? call
  let range ← DeclaredRange.certify? decision
  let projection ← RangeProjection.project? call.tree (RangeProjection.visible? range.2)
  let cert ← RoutineContract.RangeGrouping.check? projection
  let out := cert.result.outcome
  return (out.stage,out.state,out.idx)

#guard query "a AS k" "GROUP BY k" == some (.ungrouped,some "42803",none)
#guard query "a AS k" "GROUP BY 1 ORDER BY k" == some (.bound,none,none)
#guard query "a AS x" "GROUP BY x HAVING x IS NULL" == some (.having,some "42703",none)
#guard query "a AS x" "GROUP BY x HAVING a IS NULL" == some (.bound,none,none)
#guard query "a AS x,k AS x" "GROUP BY x" == some (.groupKey,some "42702",some 0)
#guard query "a AS x,a AS x" "GROUP BY x" == some (.bound,none,none)
#guard query "a" "GROUP BY 1,missing,0" == some (.groupKey,some "42703",some 1)
#guard query "a" "GROUP BY 0 ORDER BY k,other" == some (.order,some "42703",some 1)
#guard query "a" "GROUP BY missing HAVING k ORDER BY 0" == some (.having,some "42804",none)
#guard query "a" "GROUP BY a ORDER BY k" == some (.ungrouped,some "42803",none)
#guard query "a" "GROUP BY (a,k) ORDER BY k" == some (.bound,none,none)
#guard query "DISTINCT a" "GROUP BY k ORDER BY k" == some (.prefix,some "42P10",none)
#guard query "DISTINCT ON (k) a" "GROUP BY a" == some (.ungrouped,some "42803",none)
#guard query "DISTINCT ON (k) a" "GROUP BY a,k ORDER BY k" == some (.bound,none,none)
#guard query "DISTINCT ON (a,missing) a" "GROUP BY k" == some (.distinctKey,some "42703",some 1)
#guard query "a" "GROUP BY a IS NULL" == some (.ungrouped,some "42803",none)
#guard query "a IS NULL" "GROUP BY NULL IS NOT DISTINCT FROM a" == some (.bound,none,none)
#guard query "a IS NULL" "GROUP BY a" == some (.bound,none,none)
#guard query "TRUE" "GROUP BY ()" == some (.bound,none,none)
#guard query "a" "HAVING TRUE" == some (.ungrouped,some "42803",none)
#guard query "TRUE" "HAVING a IS NULL" == some (.ungrouped,some "42803",none)
#guard query "NULL AS x,NULL AS x" "GROUP BY 1,x" == some (.groupKey,some "42702",some 1)
#guard query "NULL AS x,NULL AS x" "GROUP BY 1,2,x" == some (.bound,none,none)
#guard (query "a" "GROUP BY CUBE(a)").isNone
#guard (query "a" "GROUP BY ROLLUP(a)").isNone
#guard (query "a" "GROUP BY GROUPING SETS ((a),())").isNone
#guard (query "a" "GROUP BY a HAVING a IS NULL AND k IS NULL").isNone

end SQLean.Tests.RangeGrouping
