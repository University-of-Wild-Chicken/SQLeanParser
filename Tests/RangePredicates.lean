import SQLean.RoutineContract.RangeProjection

namespace SQLean.Tests.RangePredicates
open SQLean.RoutineContract
open SQLean.RoutineContract.NamedArguments
open SQLean.SelectContract

private inductive Result where
  | ok (cols : List (Name × ScalarType × Bool))
  | error (failure : Nat × String)
  deriving BEq

private def query (items source : String) : Option Result := do
  let fn := "CREATE FUNCTION f(a anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT $1'"
  let .ok (.routine r) := Advanced.parse fn | none
  let call ← read? r ("SELECT " ++ items ++ " FROM " ++ source)
  let d ← NamedArguments.decide? call
  let range ← DeclaredRange.certify? d
  let p ← RangeProjection.project? call.tree (RangeProjection.visible? range.2)
  match p.result with
  | .bound cols _ => return .ok (cols.map fun c => (c.name,c.type.base,c.type.nullable))
  | .failed i code _ => return .error (i,code)

private def row := "public.f(1) WITH ORDINALITY AS t(a,k)"
private def flag := "public.f(NULL::boolean) AS t(b)"

#guard query "a IS NULL, t IS NOT NULL AS complete, t IS DISTINCT FROM NULL" row ==
  some (.ok [("?column?",.bool,false),("complete",.bool,false),("?column?",.bool,false)])
#guard query "t, NOT t AS negated, b AND t.b IS UNKNOWN AS both" flag ==
  some (.ok [("t",.bool,true),("negated",.bool,true),("both",.bool,true)])
#guard query "NULL, NULL OR FALSE, NOT NULL, NULL IS TRUE" row ==
  some (.ok [("?column?",.text,true),("?column?",.bool,true),("?column?",.bool,true),("?column?",.bool,false)])
#guard query "NULL IS NOT DISTINCT FROM t, NOT (t IS NULL OR k IS NOT NULL)" row ==
  some (.ok [("?column?",.bool,false),("?column?",.bool,false)])
#guard query "t.*, t IS FALSE, x.m" row == some (.error (1,"42804"))
#guard query "x.m IS TRUE OR k" row == some (.error (0,"42P01"))
#guard query "a AND x.m IS TRUE" row == some (.error (0,"42804"))
#guard query "a IS NOT NULL OR k" row == some (.error (0,"42804"))
#guard query "t.b IS FALSE, FALSE AND absent" flag == some (.error (1,"42703"))
#guard query "NOT (t.b IS NULL)" "public.f(false) WITH ORDINALITY AS t(b,b)" ==
  some (.error (0,"42702"))
#guard (query "t.length IS NULL" "public.f('value'::text) AS t(a)").isNone
#guard (query "t IS DISTINCT FROM NULL::boolean" flag).isNone
#guard query "b IS TRUE" (flag ++ " WHERE TRUE") == some (.ok [("?column?",.bool,false)])
#guard query "b IS TRUE" (flag ++ " WHERE TRUE ORDER BY 1") == some (.ok [("?column?",.bool,false)])
#guard query "b IS TRUE" (flag ++ " WHERE TRUE ORDER BY 1 LIMIT 1") == some (.ok [("?column?",.bool,false)])

end SQLean.Tests.RangePredicates
