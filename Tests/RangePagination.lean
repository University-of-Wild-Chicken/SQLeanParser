import SQLean.RoutineContract.RangePagination
import SQLean.RoutineContract.RangeDistinctOn

namespace SQLean.Tests.RangePagination
open RoutineContract RoutineContract.RangePagination

private inductive Expected where
  | error (stage : Stage) (offset : Bool) (code : String)
  | ready (zero ties offsetFirst : Bool)
  deriving BEq

private def query (tail : String) : Option Expected := do
  let src := "CREATE FUNCTION f(a anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT $1'"
  let .ok (.routine r) := Advanced.parse src | none
  let call ← NamedArguments.read? r ("SELECT DISTINCT ON (a) a AS x FROM public.f(1) " ++
    "WITH ORDINALITY t(a,k) WHERE k IS NOT NULL ORDER BY a " ++ tail)
  let d ← NamedArguments.decide? call
  let range ← DeclaredRange.certify? d
  let p ← RangeProjection.project? call.tree (RangeProjection.visible? range.2)
  guard (← RangeFilters.check? p).issue.isNone
  guard (← RangeDistinctOn.check? p).issue.isNone
  let c ← RoutineContract.RangePagination.check? p
  if let some bad := c.result.failure then return .error bad.stage bad.offset bad.code
  return .ready c.result.zero c.request.ties c.request.offsetFirst

#guard query "OFFSET 0" == some (.ready false false false)
#guard query "LIMIT ALL OFFSET NULL" == some (.ready false false false)
#guard query "OFFSET 1 LIMIT 0" == some (.ready true false true)
#guard query "LIMIT -0.49" == some (.ready true false false)
#guard query "LIMIT +0.50" == some (.ready false false false)
#guard query "LIMIT -5e-1" == some (.error .execution false "2201W")
#guard query "LIMIT -1 OFFSET -1" == some (.error .execution true "2201X")
#guard query "LIMIT 0 OFFSET -1" == some (.error .execution true "2201X")
#guard query "LIMIT -9223372036854775808" == some (.error .execution false "2201W")
#guard query "LIMIT 9223372036854775808 OFFSET -1" == some (.error .coercion false "22003")
#guard query "LIMIT TRUE OFFSET 9223372036854775808" == some (.error .binding false "42804")
#guard query "LIMIT absent OFFSET TRUE" == some (.error .binding true "42804")
#guard query "OFFSET TRUE LIMIT absent" == some (.error .binding true "42804")
#guard query "LIMIT x" == some (.error .binding false "42703")
#guard query "LIMIT t.a" == some (.error .binding false "42P10")
#guard query "LIMIT t" == some (.error .binding false "42804")
#guard query "OFFSET k IS NULL" == some (.error .binding true "42804")
#guard query "FETCH NEXT ROW ONLY" == some (.ready false false false)
#guard query "OFFSET 2 ROWS FETCH NEXT (0) ROWS WITH TIES" == some (.ready true true true)
#guard query "FETCH FIRST NULL ROWS ONLY" == some (.ready false false false)
#guard query "FETCH FIRST NULL ROWS WITH TIES" == some (.error .binding false "2201W")
#guard query "OFFSET -1 FETCH FIRST NULL ROWS WITH TIES" == some (.error .binding false "2201W")
#guard query "OFFSET k FETCH FIRST NULL ROWS WITH TIES" == some (.error .binding true "42P10")
#guard (query "LIMIT 1+1").isNone
#guard (query "LIMIT t.missing").isNone
#guard (query "LIMIT 0 FOR UPDATE").isNone
#guard (query "FETCH FIRST ROW WITH TIES FOR UPDATE").isNone

#guard rows 1 (some 1) (some (· == ·)) [1,2,2,3] == [2,2]
#guard rows 1 (some 1) none [1,2,2,3] == [2]
#guard rows 1 (some 0) (some (· == ·)) [1,2,2,3] == []
#guard rows 1 none none [1,2,2,3] == [2,2,3]

end SQLean.Tests.RangePagination
