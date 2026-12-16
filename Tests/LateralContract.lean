import SQLean.AdvancedParser
import SQLean.LateralContract.Refutation
import Tests.ContractSupport

namespace SQLean.Tests

open LateralContract

/-- A local column hides the outer name even when the local and outer
types disagree. The enclosing relation remains available by its alias. -/
private def outerBinding := SelectContract.Scope.ofOutput "outer_q" [⟨"x",⟨.int32,false⟩,none⟩]
private def innerBinding := SelectContract.Scope.ofOutput "inner_q" [⟨"x",⟨.bool,false⟩,none⟩]

example : (CorrelatedContract.overlay [innerBinding,outerBinding]).columns none =
    [⟨"x",⟨.bool,false⟩,none⟩] := by decide

example : (CorrelatedContract.overlay [innerBinding,outerBinding]).columns (some "outer_q") =
    [⟨"x",⟨.int32,false⟩,none⟩] := by decide

example : rightSafe .full .empty innerBinding [outerBinding] = false := by decide

example (s t : SelectContract.Scope) :
    (CorrelatedContract.overlay [s,t]).starColumns none = s.starColumns none := by
  simp [CorrelatedContract.overlay,SelectContract.Scope.starColumns]

private def scopedColumns (sql : String) : IO (List SelectContract.OutputColumn) := do
  let q ← expectOk sql (Advanced.parseQuery sql)
  let some checked := LateralContract.check q | throw (IO.userError s!"missing scoped derivation for {sql}")
  have _valid : LateralContract.Valid q checked.val := checked.property
  return checked.val

def lateralContractTests : IO Nat := do
  let mut count := 0
  for (sql,columns) in ([
      ("SELECT * FROM (VALUES (1)) v(x), LATERAL (SELECT x+1 AS y) q",
        [⟨"x",⟨.int32,false⟩,none⟩,⟨"y",⟨.int32,false⟩,none⟩]),
      ("SELECT * FROM (VALUES (1)) v(x) LEFT JOIN LATERAL (SELECT x+1 AS y) q ON TRUE",
        [⟨"x",⟨.int32,false⟩,none⟩,⟨"y",⟨.int32,true⟩,none⟩]),
      ("SELECT q.* FROM (VALUES (1)) v(x), LATERAL (SELECT x, v.x AS y FROM (VALUES(TRUE)) w(x)) q",
        [⟨"x",⟨.bool,false⟩,none⟩,⟨"y",⟨.int32,false⟩,none⟩]),
      ("SELECT q.* FROM (VALUES (1)) v(x), LATERAL (SELECT * FROM (VALUES(TRUE)) w(x)) q",
        [⟨"x",⟨.bool,false⟩,none⟩]),
      ("SELECT q.* FROM (VALUES (1)) v(x), LATERAL (SELECT v.* FROM (VALUES(TRUE)) w(x)) q",
        [⟨"x",⟨.int32,false⟩,none⟩]),
      ("SELECT * FROM (VALUES (1)) v(x), LATERAL (VALUES(x)) q(y)",
        [⟨"x",⟨.int32,false⟩,none⟩,⟨"y",⟨.int32,false⟩,none⟩]),
      ("SELECT (SELECT y FROM (SELECT v.x AS y) q) AS z FROM (VALUES(1)) v(x)",
        [⟨"z",⟨.int32,true⟩,none⟩]),
      ("SELECT q.n FROM (VALUES(1)) v(x), LATERAL (SELECT sum(x+y) AS n FROM (VALUES(2)) t(y) GROUP BY y) q",
        [⟨"n",⟨.int64,true⟩,none⟩]),
      ("SELECT count(*) > 0 AS any_files FROM (SELECT pg_ls_waldir()) q",
        [⟨"any_files",⟨.bool,false⟩,none⟩])
    ] : List (String × List SelectContract.OutputColumn)) do
    SQLean.Tests.assert (sameOutputTypes (← scopedColumns sql) columns) sql
    count := count + 1
  for (sql,state) in [
      ("SELECT * FROM (VALUES(1)) v(x) FULL JOIN LATERAL (SELECT v.x) q ON true","42P10"),
      ("SELECT * FROM (VALUES(1)) v(x), LATERAL (SELECT 1 FROM (VALUES(2)) w(x) OFFSET x) q","42P10"),
      ("SELECT * FROM (VALUES(1)) v(x), LATERAL (SELECT v.x FROM (VALUES(2)) v(y)) q","42703"),
      ("SELECT * FROM (VALUES(1,2)) v(x,x), LATERAL (SELECT x) q","42702"),
      ("SELECT * FROM (VALUES(1)) v(x), LATERAL (SELECT *) q","42601"),
      ("SELECT * FROM (VALUES(1)) v(x), LATERAL (SELECT x) v","42712"),
      ("SELECT * FROM (VALUES(1)) v(x), LATERAL (SELECT x FROM no_table_here) q","42P01"),
      ("SELECT no_receiver(i) FROM (SELECT generate_series(1,5) i) q","42883")] do
    let q ← expectOk sql (Advanced.parseQuery sql)
    let some ⟨.rejected issue,_⟩ := LateralContract.statement? (.query q)
      | throw (IO.userError s!"missing scope refutation for {sql}")
    SQLean.Tests.assert (issue.sqlstate == state) sql
    count := count + 1
  for sql in [
      "SELECT * FROM (VALUES(1)) v(x), LATERAL (SELECT SUM(x) FROM (VALUES(2)) s(y) GROUP BY y) q",
      "SELECT * FROM (VALUES(1)) v(x), LATERAL (SELECT * FROM (VALUES(2)) s(x) FULL JOIN generate_series(1,x) t ON true) q",
      "SELECT * FROM (VALUES('bad'::int)) t(i), LATERAL (SELECT * FROM no_table_here) q"] do
    let q ← expectOk sql (Advanced.parseQuery sql)
    SQLean.Tests.assert (LateralContract.statement? (.query q)).isNone sql
    count := count + 1
  return count

end SQLean.Tests
