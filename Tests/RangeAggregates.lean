import SQLean.RoutineContract.RangeAggregates

namespace SQLean.Tests.RangeAggregates
open RoutineContract RoutineContract.RangeAggregates

private def plan (head tail : String) : Option Outcome := do
  let src := "CREATE FUNCTION f(a anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT $1'"
  let .ok (.routine r) := Advanced.parse src | none
  let call ← NamedArguments.read? r ("SELECT " ++ head ++ " FROM public.f(1) WITH ORDINALITY AS t(a,k) " ++ tail)
  let decision ← NamedArguments.decide? call
  let range ← DeclaredRange.certify? decision
  let cert ← RoutineContract.RangeAggregates.check? call.tree (RangeProjection.visible? range.2)
  return cert.result.outcome

private def check (head : String) (tail := "") : Option (Stage × Option String × Option Nat) := do
  let out ← plan head tail
  return (out.stage,out.state,out.index)

#guard check "count(*),count(DISTINCT a)" == some (.bound,none,none)
#guard check "sum(missing) FILTER (WHERE x.k)" == some (.argument,some "42703",some 0)
#guard check "count(*),sum(a IS NULL) FILTER (WHERE x.k)" == some (.filter,some "42P01",some 1)
#guard check "sum(a IS NULL) FILTER (WHERE k)" == some (.filter,some "42804",some 0)
#guard check "sum(a IS NULL) FILTER (WHERE false)" == some (.signature,some "42883",some 0)
#guard check "count(*),absent, count(x.a)" == some (.projection,some "42703",some 1)
#guard check "t.*,count(a)" "GROUP BY a" == some (.ungrouped,some "42803",none)
#guard check "t.*,count(a)" "GROUP BY a,k" == some (.bound,none,none)
#guard check "count(*) AS n" "GROUP BY n,unknown" == some (.aggregateKey,some "42803",some 0)
#guard check "k,count(a)" "GROUP BY 1,2" == some (.aggregateKey,some "42803",some 1)
#guard check "k,count(a)" "GROUP BY 3" == some (.group,some "42P10",some 0)
#guard check "k AS a,count(a)" "GROUP BY a" == some (.ungrouped,some "42803",none)
#guard check "k IS NULL,count(a)" "GROUP BY k" == some (.bound,none,none)
#guard check "k,count(a)" "GROUP BY k IS NULL" == some (.ungrouped,some "42803",none)
#guard (plan "sum(NULL)" "").isNone
#guard (plan "count(*)" "WHERE FALSE").isNone
#guard (plan "count(*)" "ORDER BY 1").isNone
#guard (plan "count(*)" "GROUP BY ROLLUP(a)").isNone

private def row := plan "count(a),sum(a),avg(k),min(a),max(a)" ""
#guard row.map (fun o => o.columns.map (·.type.base)) ==
  some [.int64,.int64,.numeric [],.int32,.int32]
#guard row.map (fun o => o.columns.map (·.type.nullable)) ==
  some [false,true,true,true,true]
#guard (plan "t.*,count(*)" "GROUP BY 1,2").map (·.calls) == some [2]

end SQLean.Tests.RangeAggregates
