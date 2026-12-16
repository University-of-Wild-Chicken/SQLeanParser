import SQLean.AdvancedParser
import SQLean.OrderedAggregateContract
import Tests.ContractSupport

namespace SQLean.Tests

open OrderedAggregateContract

example (v : Vars) : Vars.merge v .current = .current := by cases v <;> rfl

example (v : Vars) : Vars.merge .constant v = v := by cases v <;> rfl

example (s p : SelectContract.Scope) (arg pred : Advanced.Expr)
    (h : variables s p arg = some .current) (k : variables s p pred = some .parent) :
    aggregateVars s p (.filteredAggregate (.aggregate .count arg false) pred) = some .current := by
  simp [aggregateVars, bareVars, h,k,Vars.merge]

example (s p : SelectContract.Scope) (pred : Advanced.Expr) (k : variables s p pred = some .parent) :
    aggregateVars s p (.filteredAggregate .countAll pred) = some .parent := by
  simp [aggregateVars,bareVars,k,Vars.merge]

private def nestedColumns (sql : String) : IO (List SelectContract.OutputColumn) := do
  let q ← expectOk sql (Advanced.parseQuery sql)
  let some cert := OrderedAggregateContract.check q | throw (IO.userError sql)
  have _valid : OrderedAggregateContract.Valid q cert.val := cert.property
  return cert.val

def orderedAggregateContractTests : IO Nat := do
  let mut count := 0
  for (sql,columns) in ([
      ("SELECT ARRAY(SELECT SUM(x+y) s FROM generate_series(1,3) y GROUP BY y ORDER BY s) FROM generate_series(1,3) x",
        [⟨"array",⟨.array .int64,false⟩,none⟩]),
      ("SELECT (SELECT count(*) FILTER (WHERE a.x > 0) FROM (VALUES(1)) b(x)) AS n FROM (VALUES(2)) a(x)",
        [⟨"n",⟨.int64,true⟩,none⟩]),
      ("SELECT (SELECT count(x) FILTER (WHERE a.x > 0) FROM (VALUES(1)) b(x)) FROM (VALUES(2)) a(x)",
        [⟨"count",⟨.int64,true⟩,none⟩]),
      ("SELECT SUM((SELECT SUM(y+x) FROM (VALUES(2)) b(y))) FROM (VALUES(1)) a(x)",
        [⟨"sum",⟨.numeric [],true⟩,none⟩]),
      ("SELECT string_agg(DISTINCT 'a',','), SUM((SELECT SUM(1) FROM (VALUES(1)) b(id) WHERE a.id=b.id)) FROM unnest(array[1]) a(id)",
        [⟨"string_agg",⟨.text,true⟩,some .databaseDefault⟩,⟨"sum",⟨.numeric [],true⟩,none⟩]),
      ("SELECT ARRAY(SELECT percentile_disc(a) WITHIN GROUP (ORDER BY x) FROM (VALUES(0.3,1)) v(a,x) GROUP BY a) FROM generate_series(1,5) g(x)",
        [⟨"array",⟨.array .int32,false⟩,none⟩])
    ] : List (String × List SelectContract.OutputColumn)) do
    SQLean.Tests.assert (sameOutputTypes (← nestedColumns sql) columns) sql
    count := count + 1
  for (sql,expected) in [
      ("select array(select percentile_disc(a) within group (order by x)\n               from (values (0.3),(0.7)) v(a) group by a)\n  from generate_series(1,5) g(x);","42803"),
      ("select rank(sum(x)) within group (order by x) from generate_series(1,5) x;","42803"),
      ("SELECT SUM((SELECT SUM(x) FROM (VALUES(2)) b(y))) FROM (VALUES(1)) a(x)","42803"),
      ("SELECT SUM((SELECT COUNT(*) FILTER (WHERE x <> 0) FROM (VALUES(1)) b(y))) FROM (VALUES(1)) a(x)","42803"),
      ("SELECT rank(max(x)) WITHIN GROUP (ORDER BY x) FROM generate_series(1,5) x","42803"),
      ("SELECT percentile_cont(x,x) FROM generate_series(1,5) x","42809"),
      ("SELECT sum() WITHIN GROUP (ORDER BY x) FROM generate_series(1,5) x","42809"),
      ("SELECT (SELECT percentile_cont(a) WITHIN GROUP (ORDER BY x) FROM (VALUES(0.3)) v(a) GROUP BY a) FROM generate_series(1,5) g(x)","42803"),
      ("SELECT SUM((SELECT SUM(x) FROM (VALUES (1)) b(y) WHERE y > 0)) FROM (VALUES(2)) a(x)","42803")] do
    let q ← expectOk sql (Advanced.parseQuery sql)
    let some ⟨.rejected issue,_⟩ := OrderedAggregateContract.statement? (.query q)
      | throw (IO.userError s!"missing aggregate refutation for {sql}")
    SQLean.Tests.assert (issue.sqlstate == expected) sql
    count := count + 1
  for sql in [
      "SELECT ARRAY(SELECT SUM(y+x) FROM (VALUES(1)) b(y) GROUP BY x) FROM (VALUES(1)) a(x)",
      "SELECT (SELECT sum(a.x) FROM (VALUES(1)) a(y)) FROM (VALUES(2)) a(x)",
      "SELECT (SELECT sum(x) FROM (VALUES(1,2)) b(x,x)) FROM (VALUES(2)) a(x)",
      "SELECT (SELECT count(*) FILTER (WHERE x <> 0) FROM (VALUES(1)) b(y) WHERE x = y) FROM (VALUES(2)) a(x)",
      "SELECT SUM((SELECT SUM('abc'::int) FROM (VALUES (1)) a(x)))"] do
    let q ← expectOk sql (Advanced.parseQuery sql)
    SQLean.Tests.assert (OrderedAggregateContract.statement? (.query q)).isNone sql
    count := count + 1
  return count

end SQLean.Tests
