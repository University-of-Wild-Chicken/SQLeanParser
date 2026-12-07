import SQLean.AlterObjectContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced AlterObjectContract

example (c : Certificate ctx cmd) : Transition c.before cmd c.after := c.step

private def fixture : State :=
  ⟨"db","actor",false,["actor"],["a","b"],["a","b"],["b"],["a","b"],["x"],
    [⟨.function,20000,"a","f","actor",none,["integer"]⟩,⟨.procedure,20001,"a","p","actor",none,[]⟩],[]⟩

def alterObjectTests : IO Nat := do
  let mut state := fixture
  for (sql,count,ns) in [
      ("ALTER FUNCTION a.f(int) DEPENDS ON EXTENSION x",1,"a"),
      ("ALTER FUNCTION a.f(integer) SET SCHEMA b",1,"b"),
      ("ALTER ROUTINE b.f NO DEPENDS ON EXTENSION x",0,"b"),
      ("ALTER TABLE IF EXISTS a.missing SET SCHEMA absent",0,"b")] do
    let st ← expectOk sql (Advanced.parse sql)
    let .alterObject cmd := st | throw (IO.userError sql)
    SQLean.Tests.assert ((← expectOk sql (Advanced.parse (renderPostgres st))) == st) sql
    let c ← expectOk sql ((check (some state) cmd 100).mapError reprStr)
    state := c.after
    SQLean.Tests.assert (state.dependencies.length == count && state.objects.head?.any
      (fun o => o.oid == 20000 && o.schema == ns)) sql
  return 4

end SQLean.Tests
