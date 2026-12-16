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
  let edits := [
    ("COST 2.25 ROWS 16777217 SET work_mem TO '2MB'", Estimate.finite (9 * 2^147), 16777216),
    ("COST 0.1 ROWS 1e-45", Estimate.finite (13421773 * 2^122), Estimate.finite 1),
    ("COST 1e40 ROWS 16777219", Estimate.infinity, 16777220)]
  for (ed,cost,rows) in edits do
    let sql := "ALTER FUNCTION a.s() " ++ ed
    let .routineProperties cmd ← expectOk sql (Advanced.parse sql) | throw (IO.userError sql)
    let cert ← expectOk sql ((check (some catalog) (some state) cmd 200).mapError reprStr)
    state := cert.after
    SQLean.Tests.assert (state.attributes.head?.any (fun r =>
      r.cost == cost && r.rows == rows && r.config == [("work_mem","2MB")])) sql
  return 3 + edits.length

end SQLean.Tests
