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
  let result ← expectOk "searched CASE with window arm"
    ((WindowContract.check .basicV37 catalog [] caseExpr).mapError reprStr)
  SQLean.Tests.assert (result.output == [⟨"case", ⟨.int64, false⟩, none⟩])
    "the common type of an integer fallback and a ranking arm must be bigint"
  for (sql,nullable) in [
      ("SELECT CASE WHEN id>1 THEN row_number() OVER () END AS n FROM events", true),
      ("SELECT COALESCE(sum(score) OVER (),0) AS n FROM events", false),
      ("SELECT row_number() OVER () + dense_rank() OVER () AS n FROM events", false),
      ("SELECT e.n FROM (SELECT row_number() OVER (ORDER BY id) AS n FROM events) AS e", false),
      ("SELECT row_number() OVER (ORDER BY id) AS n FROM events ORDER BY n LIMIT 1", false),
      ("SELECT rank() OVER (ORDER BY e.id) AS n FROM events AS e GROUP BY id", false)] do
    let result ← expectOk sql ((WindowContract.check .basicV37 catalog [] (← query sql)).mapError reprStr)
    SQLean.Tests.assert (result.output == [⟨"n", ⟨.int64, nullable⟩, none⟩]) sql
  expectError "zero window budget" (WindowContract.check .basicV37 catalog [] q 0)
  for sql in [
      "SELECT DISTINCT row_number() OVER () FROM events ORDER BY 1",
      "SELECT dense_rank() OVER (ORDER BY score) FROM events GROUP BY score ORDER BY 1 DESC"] do
    let checked ← expectOk sql ((WindowContract.check .basicV37 catalog [] (← query sql)).mapError reprStr)
    SQLean.Tests.assert (checked.output.map (·.type) == [⟨.int64,false⟩]) "expected a non-null bigint ranking"
  for (sql,state) in [
      ("SELECT row_number() OVER () FROM events FOR SHARE", "0A000"),
      ("SELECT row_number() OVER () FROM events WHERE row_number() OVER ()=1", "42P20"),
      ("SELECT rank() OVER () FROM events ORDER BY 2", "42P10"),
      ("SELECT sum(score) OVER (ROWS NULL::uuid PRECEDING) FROM events", "42804"),
      ("SELECT nth_value(NULL,1) OVER ()", "42804"),
      ("SELECT lag(id,1,true) OVER (ORDER BY id) FROM events", "42883"),
      ("SELECT ntile('12345678901234') OVER ()", "22003"),
      ("SELECT COALESCE(sum(score) OVER (),true) FROM events", "42804"),
      ("SELECT CASE WHEN id>0 THEN row_number() OVER () ELSE 'bad' END FROM events", "22P02"),
      ("SELECT rank() OVER (ORDER BY score) FROM events GROUP BY id ORDER BY 2", "42P10"),
      ("SELECT rank() OVER (ORDER BY id GROUPS 'bad' PRECEDING) FROM events", "22P02"),
      ("SELECT min(i) OVER () FROM generate_series(now(),now(),'bad interval') i", "22007"),
      ("SELECT min(i) OVER (ORDER BY i RANGE 'bad interval' PRECEDING) FROM generate_series(now(),now(),'1 day') i", "22007"),
      ("SELECT i%2, JSON_ARRAYAGG(i ORDER BY i), rank() OVER (ORDER BY i%3) FROM generate_series(1,2) i GROUP BY i%2", "42803")] do
    let .error (.invalid d) := WindowContract.check .basicV37 catalog [] (← query sql)
      | throw (IO.userError s!"expected window rejection for {sql}")
    SQLean.Tests.assert (d.code == "postgresql." ++ state) s!"expected {state} for {sql}, got {d.code}"
  for sql in [
      "SELECT row_number() OVER (ORDER BY id) FROM events GROUP BY score",
      "SELECT min(missing) OVER (ORDER BY i RANGE 'bad interval' PRECEDING) FROM generate_series(now(),now(),'1 day') i"] do
    let .error (.unsupported _) := WindowContract.check .basicV37 catalog [] (← query sql)
      | throw (IO.userError s!"unproved window decision for {sql}")
  let competing : SelectContract.Profile := {tableFunctions := [
    {name := "generate_series", schema := "public", exposeUnqualified := true,
      inputs := [⟨.timestamp,[]⟩,⟨.timestamp,[]⟩,⟨.text,[]⟩], result := .scalar ⟨.int,[]⟩ none}]}
  let ambiguous ← query "SELECT min(i) OVER () FROM generate_series(now(),now(),'bad interval') i"
  let .error (.unsupported _) := WindowContract.check competing catalog [] ambiguous
    | throw (IO.userError "a visible overload requires separate selection evidence")
  return 35

end SQLean.Tests
