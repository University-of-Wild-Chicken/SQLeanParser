import SQLean.CorrelatedContract.Checker
import SQLean.AdvancedParser
import Tests.Support

namespace SQLean.Tests
open Advanced CorrelatedContract

example (c : Certificate p tables params q) :
    Derivation p tables params q c.output c.uses ∧ SelectContract.ParameterOrder c.uses := ⟨c.valid,c.notationOK⟩

def correlatedTests : IO Nat := do
  let tables : Catalog := [
    {name := "a", columns := [{name := "id",type := ⟨.int,[]⟩,nullable := some false}]},
    {name := "b", columns := [{name := "fk",type := ⟨.int,[]⟩},{name := "ok",type := ⟨.bool,[]⟩}]}]
  let params : SelectContract.ParameterEnv := [
    ⟨1,⟨.text,[]⟩,true⟩,⟨2,⟨.date,[]⟩,true⟩,⟨3,⟨.bool,[]⟩,true⟩,⟨4,⟨.int,[]⟩,true⟩]
  let sql := "SELECT ?::text FROM a WHERE EXISTS(SELECT ?::date FROM b WHERE fk=id AND ok=?) AND id<?"
  let q ← expectOk sql (Advanced.parseQuery sql)
  let c ← expectOk sql ((CorrelatedContract.check .basicV37 tables params q 128).mapError reprStr)
  SQLean.Tests.assert (c.uses == [.anonymous 1,.anonymous 2,.anonymous 3,.anonymous 4]) "subquery parameter slots lost their source order"
  for text in ["SELECT id FROM a WHERE EXISTS(SELECT 1 FROM b x,b y WHERE fk=a.id)",
      "SELECT id FROM a WHERE EXISTS(SELECT 1 FROM b AS a WHERE a.id=1)",
      "SELECT id FROM a WHERE EXISTS(SELECT 1 FROM b WHERE zz=a.id)"] do
    let q ← expectOk text (Advanced.parseQuery text)
    expectError text (CorrelatedContract.check .basicV37 tables [] q 128)
  expectError "empty correlated analysis budget" (CorrelatedContract.check .basicV37 tables params q 0)
  return 5

end SQLean.Tests
