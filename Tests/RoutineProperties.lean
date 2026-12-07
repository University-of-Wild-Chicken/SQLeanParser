import SQLean.RoutinePropertyContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced RoutinePropertyContract

example (c : Certificate catalog facts cmd) : Properties c.objects c.before c.source cmd.properties c.updatedRow := c.valid

def routinePropertyTests : IO Nat := do
  let catalog : AlterObjectContract.State := ⟨"db","actor",false,["actor"],["a"],["a"],["a"],["a"],[],
    [⟨.function,30000,"a","s","actor",none,[]⟩],[]⟩
  let initial : Attributes := ⟨30000,true,"volatile",false,false,false,"unsafe",100,1000,none,none,[]⟩
  let mut state : State := ⟨[initial],[],[("enable_indexscan",false)]⟩
  for (sql,rows,settings) in [
      ("ALTER ROUTINE a.s() STABLE STRICT ROWS 20 SET enable_indexscan FROM CURRENT",20,[("enable_indexscan","off")]),
      ("ALTER FUNCTION a.s SET enable_seqscan TO on RESET enable_indexscan",20,[("enable_seqscan","on")]),
      ("ALTER FUNCTION a.s RESET ALL",20,[])] do
    let st ← expectOk sql (Advanced.parse sql)
    let .routineProperties cmd := st | throw (IO.userError sql)
    SQLean.Tests.assert ((← expectOk sql (Advanced.parse (renderPostgres st))) == st) sql
    let cert ← expectOk sql ((check (some catalog) (some state) cmd 200).mapError reprStr)
    state := cert.after
    SQLean.Tests.assert (state.attributes.head?.any (fun r => r.rows == rows && r.config == settings && r.strict && r.volatility == "stable")) sql
  return 3

end SQLean.Tests
