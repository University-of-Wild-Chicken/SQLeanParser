import SQLean.ExplainContract
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced ExplainContract

example {catalog : Catalog} {params} {query inner}
    (body : SelectContract.SelectValid .basicV37 catalog params query inner) :
    Valid .basicV37 catalog params (.explain [.flag .buffers true, .format .xml] query)
      [⟨"QUERY PLAN", .xml, false⟩] := .query (by decide) body

def explainContractTests : IO Nat := do
  for (source, expected) in [
      ("EXPLAIN (BUFFERS, FORMAT JSON) VALUES (1)", PlanType.json),
      ("EXPLAIN ANALYSE VERBOSE SELECT 1", .text),
      ("EXPLAIN (FORMAT XML, FORMAT YAML) SELECT 2", .text)] do
    let stmt ← expectOk "parse EXPLAIN" ((Advanced.parse source).mapError toString)
    let reparsed ← expectOk "reparse EXPLAIN" ((Advanced.parse (Advanced.render stmt)).mapError toString)
    SQLean.Tests.assert (stmt == reparsed) "canonical EXPLAIN changed the typed options or child"
    let .explain options query := stmt | throw (IO.userError "missing typed EXPLAIN wrapper")
    let result ← expectOk "EXPLAIN certificate" ((ExplainContract.check .basicV37 [] [] options query).mapError reprStr)
    SQLean.Tests.assert (result.output == [⟨"QUERY PLAN", expected, false⟩]) "wrong EXPLAIN descriptor"
  pure 3

end SQLean.Tests
