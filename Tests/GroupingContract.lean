import SQLean.AdvancedParser
import SQLean.GroupingContract
import Tests.ContractSupport

namespace SQLean.Tests

open GroupingContract

example (e : Advanced.Expr) (frame : GroupingContract.Frame) (parents : List GroupingContract.Frame)
    (present : frame.shape.keys.contains e = true) : owner? e (frame :: parents) = some 0 := by
  simp [owner?,present]

example (n : Name) (frame : GroupingContract.Frame) (parents : List GroupingContract.Frame)
    (absent : frame.shape.keys.contains (.column none n none) = false)
    (bound : frame.scope.output.any (·.name == n) = true) :
    owner? (.column none n none) (frame :: parents) = none := by
  simp [owner?,absent,bound,guard]

example (frame : GroupingContract.Frame) (n : Name)
    (key : frame.shape.keys.contains (.column none n none) = true)
    (optional : frame.shape.mandatory.contains (.column none n none) = false) :
    coverage frame (.column none n none) = some false := by
  simp only [coverage,key,optional]
  rfl

private def maskColumns (sql : String) : IO (List SelectContract.OutputColumn) := do
  let q ← expectOk sql (Advanced.parseQuery sql)
  let some cert := GroupingContract.check 128 [] q | throw (IO.userError sql)
  have _valid : GroupingContract.Valid [] q cert.val := cert.property
  return cert.val

def groupingContractTests : IO Nat := do
  let mut count := 0
  for (sql,columns) in ([
      ("SELECT GROUPING(x),x FROM (VALUES (1)) v(x) GROUP BY ROLLUP(x)",
        [⟨"grouping",⟨.int32,false⟩,none⟩,⟨"x",⟨.int32,true⟩,none⟩]),
      ("SELECT (SELECT GROUPING(a.x) FROM (VALUES(2)) b(x)) FROM (VALUES(1)) a(x) GROUP BY CUBE(a.x)",
        [⟨"grouping",⟨.int32,true⟩,none⟩]),
      ("SELECT (SELECT (SELECT GROUPING(x) FROM (VALUES(1)) t(z)) FROM (VALUES(1)) u(y) GROUP BY y) FROM (VALUES(1)) v(x) GROUP BY ROLLUP(x)",
        [⟨"grouping",⟨.int32,true⟩,none⟩]),
      ("SELECT (x+y)*1, sum(z) FROM (SELECT 1 x, 2 y, 3 z) s GROUP BY GROUPING SETS(x+y,x)",
        [⟨"?column?",⟨.int32,true⟩,none⟩,⟨"sum",⟨.int64,true⟩,none⟩]),
      ("SELECT g AS alias1, g AS alias2 FROM generate_series(1,3) g GROUP BY alias1, ROLLUP(alias2)",
        [⟨"alias1",⟨.int32,false⟩,none⟩,⟨"alias2",⟨.int32,false⟩,none⟩]),
      ("SELECT CASE WHEN GROUPING(v||'a') = 1 THEN 1 ELSE 0 END, COUNT(*) FROM unnest(array[1,1], array['a','b']) u(i,v) GROUP BY ROLLUP(i,v||'a')",
        [⟨"case",⟨.int32,false⟩,none⟩,⟨"count",⟨.int64,false⟩,none⟩])
    ] : List (String × List SelectContract.OutputColumn)) do
    SQLean.Tests.assert (sameOutputTypes (← maskColumns sql) columns) sql
    count := count + 1
  for (sql,expected) in [
      ("SELECT (SELECT GROUPING(x)) FROM (VALUES (1,2)) v(x,y) GROUP BY ROLLUP(y)","42803"),
      ("SELECT (SELECT GROUPING(x) FROM (VALUES (2)) b(x)) FROM (VALUES (1)) a(x) GROUP BY CUBE(x)","42803"),
      ("SELECT (SELECT GROUPING(x,y) FROM (VALUES (2)) b(y) GROUP BY y) FROM (VALUES (1)) a(x) GROUP BY CUBE(x)","42803"),
      ("SELECT GROUPING(a) FROM (VALUES (1,2)) t(a,b) GROUP BY GROUPING SETS (a + b,b)","42803"),
      ("SELECT GROUPING(x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x) FROM (VALUES(1)) v(x) GROUP BY ROLLUP(x)","54023"),
      ("SELECT GROUPING(x) FROM (VALUES(1)) v(x) GROUP BY CUBE(x,x,x,x,x,x,x,x,x,x,x,x,x)","54011")] do
    let q ← expectOk sql (Advanced.parseQuery sql)
    let some ⟨.rejected issue,_⟩ := GroupingContract.statement? (.query q)
      | throw (IO.userError s!"missing grouping refutation for {sql}")
    SQLean.Tests.assert (issue.sqlstate == expected) sql
    count := count + 1
  for sql in [
      "SELECT (SELECT GROUPING(a.x) FROM (VALUES (2)) a(y)) FROM (VALUES (1)) a(x) GROUP BY CUBE(x)",
      "SELECT x AS x, y AS x FROM (VALUES (1,2)) v(x,y) GROUP BY ROLLUP(x,y) ORDER BY x",
      "SELECT x AS z, y AS z FROM (VALUES (1,2)) v(x,y) GROUP BY ROLLUP(z)",
      "SELECT x AS y FROM (VALUES (1,2)) v(x,y) GROUP BY ROLLUP(y)",
      "SELECT x AS z FROM (VALUES (1,2)) v(x,y) GROUP BY CUBE(2)"] do
    let q ← expectOk sql (Advanced.parseQuery sql)
    SQLean.Tests.assert (GroupingContract.statement? (.query q)).isNone sql
    count := count + 1
  return count

end SQLean.Tests
