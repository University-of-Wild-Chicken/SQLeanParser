import SQLean.AggregateContract.Checker
import SQLean.AdvancedParser
import Tests.Support

namespace SQLean.Tests
open Advanced AggregateContract

example : BareValid .basicV37 [] [] {} [] .countAll ⟨"count", ⟨.int64, false⟩, none⟩ [] := .star

example : signature .avg (.numeric [10,3]) = some (.numeric []) := rfl
example : signature .min (.char [12]) = some (.char []) := rfl
example : signature .sum .int32 = some .int64 := rfl

def aggregateContractTests : IO Nat := do
  let readQuery := fun sql => do
    let .query q ← expectOk sql (Advanced.parse sql) | throw (IO.userError "expected SELECT")
    return q
  let q ← readQuery "SELECT count(*) FILTER (WHERE id>0), sum(DISTINCT id) AS total FROM items WHERE id<5"
  let tables : Catalog := [{name := "items", columns := [{name := "id", type := ⟨.int, []⟩, nullable := some false}]}]
  let c ← expectOk "aggregate output" ((AggregateContract.check .basicV37 tables [] q).mapError reprStr)
  SQLean.Tests.assert (c.output == [countColumn, ⟨"total", ⟨.int64,true⟩,none⟩]) "wrong aggregate result"
  for sql in ["SELECT count(*) FROM items WHERE count(*)>0", "SELECT sum(count(*)) FROM items",
       "SELECT count(*) FILTER (WHERE sum(id)>0) FROM items",
       "SELECT id,count(*) FROM items GROUP BY 1", "SELECT min(missing) FROM items"] do
    expectError sql (AggregateContract.check .basicV37 tables [] (← readQuery sql))
  let g ← readQuery "SELECT i.id AS key, count(*) FROM items i GROUP BY i.id"
  let grouped ← expectOk "grouped projection" ((AggregateContract.check .basicV37 tables [] g).mapError reprStr)
  SQLean.Tests.assert (grouped.output == [⟨"key", ⟨.int32,false⟩,none⟩,countColumn]) "wrong GROUP BY output"
  let params : SelectContract.ParameterEnv := [⟨1,⟨.int,[]⟩,false⟩,⟨2,⟨.bool,[]⟩,false⟩,
    ⟨3,⟨.int,[]⟩,false⟩,⟨4,⟨.bool,[]⟩,false⟩]
  let marked ← readQuery "SELECT sum(?) FILTER (WHERE ?) FROM (SELECT ? AS n) d WHERE ?"
  let _ ← expectOk "lexical aggregate arguments" ((AggregateContract.check .basicV37 tables params marked).mapError reprStr)
  expectError "zero aggregate budget" (AggregateContract.check .basicV37 tables params marked 0)
  let sorted ← readQuery "SELECT i.id AS key, sum(i.id) FROM items i GROUP BY i.id HAVING count(*)>0 AND i.id>0 ORDER BY sum(i.id) DESC, 1 LIMIT 3"
  let sortResult ← expectOk "aggregate HAVING and ORDER BY" ((AggregateContract.check .basicV37 tables [] sorted).mapError reprStr)
  SQLean.Tests.assert (sortResult.output.map (·.name) == ["key","sum"]) "wrong sorted group output"
  for sql in ["SELECT id AS n,count(*) FROM items GROUP BY id HAVING n>0",
       "SELECT id AS n,count(*) AS n FROM items GROUP BY id ORDER BY n",
       "SELECT count(*) FROM items ORDER BY 0"] do
    expectError sql (AggregateContract.check .basicV37 tables [] (← readQuery sql))
  return 13

end SQLean.Tests
