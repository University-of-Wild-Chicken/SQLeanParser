import SQLean.WindowContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced WindowContract

example (profile catalog params scope) :
    ItemsValid profile catalog params scope [.expression (.rowNumber {}) none]
      [⟨"row_number", ⟨.int64, false⟩, none⟩] [] :=
  .window .nil (by simp) .nil

private def onePreceding : WindowFrame := ⟨.rows,.preceding,none,none⟩
private def framedSum : WindowApplication := ⟨.aggregate .sum false,false,{},some onePreceding⟩

example : FramedValid profile catalog [] .empty .empty framedSum
    [.literal (.int 10),.literal (.int 1)] ⟨"sum",⟨.int64,true⟩,none⟩ [] := by
  refine ⟨.nil,⟨[some ⟨.int32,false⟩,some ⟨.int32,false⟩],[.none,.none],[.int64],?_,?_,rfl⟩⟩
  · exact .cons (.int (by decide)) (.cons (.int (by decide)) .nil)
  · exact .cons (.atom (.int (by decide)) .int) (.cons (.atom (.int (by decide)) .int) .nil)

example : FramedRefuted profile catalog [] .empty .empty framedSum
    [.literal (.int 10),.literal (.bool true)] "42804" := by
  refine ⟨.nil,⟨[some ⟨.int32,false⟩,some ⟨.bool,false⟩],[.none,.none],[],.datatype,?_,?_,rfl,rfl⟩⟩
  · exact .cons (.int (by decide)) (.cons .bool .nil)
  · exact .cons (.atom (.int (by decide)) .int) (.cons (.atom .bool .bool) .nil)

private def query (sql : String) : IO Advanced.Query := do
  let .query q ← expectOk sql (Advanced.parse sql) | throw (IO.userError "expected a query")
  let rendered := Advanced.render (.query q)
  let parsed ← expectOk rendered (Advanced.parse rendered)
  SQLean.Tests.assert (parsed == .query q) s!"render changed window syntax for {sql}: {rendered}"
  return q

private def catalog : Catalog := [
  {name := "events", columns := [{name := "id", type := ⟨.int, []⟩, nullable := some false},
    {name := "score", type := ⟨.int, []⟩, nullable := some true}]}]

def windowContractTests : IO Nat := do
  let q ← query "SELECT e.id, pg_catalog.row_number() OVER (PARTITION BY e.score ORDER BY e.id DESC NULLS LAST) AS n FROM events e"
  let result ← expectOk "bound window projection" ((WindowContract.check .basicV37 catalog [] q).mapError reprStr)
  SQLean.Tests.assert (result.output == [⟨"id", ⟨.int32, false⟩, none⟩, ⟨"n", ⟨.int64, false⟩, none⟩])
    "expected bound input column and non-null bigint rank"
  let wildcard ← query "SELECT d.*, row_number() OVER (ORDER BY x) FROM (SELECT id AS x FROM events) d"
  let result ← expectOk "window with derived wildcard" ((WindowContract.check .basicV37 catalog [] wildcard).mapError reprStr)
  SQLean.Tests.assert (result.output.map (·.name) == ["x", "row_number"]) "incorrect wildcard or default label"
  let anonymous ← query "SELECT ? AS n, row_number() OVER (ORDER BY x) FROM (SELECT ?::int AS x) d WHERE ?"
  let params : SelectContract.ParameterEnv := [⟨1, ⟨.int, []⟩, false⟩, ⟨2, ⟨.int, []⟩, false⟩,
    ⟨3, ⟨.bool, []⟩, false⟩]
  let bound ← expectOk "window parameters" ((WindowContract.check .basicV37 catalog params anonymous).mapError reprStr)
  SQLean.Tests.assert (bound.output.map (·.name) == ["n", "row_number"]) "window lost a parameterized item"
  for sql in [
      "SELECT row_number() OVER (PARTITION BY missing) FROM events",
      "SELECT row_number() OVER (ORDER BY id) FROM events a JOIN events b ON a.id=b.id",
      "SELECT row_number() OVER () FROM events WHERE row_number() OVER ()=1",
      "SELECT row_number() OVER () FROM events FOR UPDATE",
      "SELECT row_number() OVER () AS " ++ String.ofList (List.replicate 64 'a')] do
    expectError sql (WindowContract.check .basicV37 catalog [] (← query sql))
  let caseExpr ← query "SELECT CASE WHEN id>1 THEN row_number() OVER (ORDER BY id) ELSE 0 END FROM events"
  SQLean.Tests.assert (!WindowContract.handles caseExpr) "nested CASE windows require expression-level typing"
  expectError "zero window budget" (WindowContract.check .basicV37 catalog [] q 0)
  return 10

end SQLean.Tests
