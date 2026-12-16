import SQLean.CorrelatedContract.Checker
import SQLean.NestedAggregateContract.Checker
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
  let bounds := "SELECT a.id FROM a WHERE EXISTS (SELECT a.id + ?::integer FROM b WHERE b.fk=a.id AND b.ok=? OFFSET ? LIMIT ?)"
  let env : SelectContract.ParameterEnv := [
    ⟨1,⟨.int,[]⟩,false⟩,⟨2,⟨.bool,[]⟩,false⟩,⟨3,⟨.int,[]⟩,false⟩,⟨4,⟨.int,[]⟩,false⟩]
  let bounded ← expectOk bounds (Advanced.parseQuery bounds)
  let checked ← expectOk bounds ((CorrelatedContract.check .basicV37 tables env bounded 128).mapError reprStr)
  SQLean.Tests.assert (checked.uses == [.anonymous 1,.anonymous 2,.anonymous 3,.anonymous 4])
    "projection, predicate and written pagination parameter order changed"
  for text in [
      "SELECT id FROM a WHERE EXISTS (SELECT a.id FROM b WHERE b.fk=a.id LIMIT a.id)",
      "SELECT id FROM a WHERE EXISTS (SELECT 1 FROM b WHERE EXISTS (SELECT a.id WHERE b.fk=a.id))",
      "SELECT EXISTS(SELECT a.id FROM b LIMIT 1) AS present FROM a"] do
    let inner ← expectOk text (Advanced.parseQuery text)
    SQLean.Tests.assert (CorrelatedContract.handles inner) "missing EXISTS projection"
    let _ ← expectOk text ((CorrelatedContract.check .basicV37 tables [] inner 128).mapError reprStr)
  for (suffix,code) in [("LIMIT b.fk","42P10"),("LIMIT b.ok","42804"),
      ("LIMIT false OFFSET b.fk","42P10"),("OFFSET false LIMIT b.fk","42804")] do
    let text := "SELECT id FROM a WHERE EXISTS(SELECT a.id FROM b WHERE b.fk=a.id " ++ suffix ++ ")"
    let child ← expectOk text (Advanced.parseQuery text)
    let .error (.invalid d) := CorrelatedContract.check .basicV37 tables [] child 128
      | throw (IO.userError s!"expected pagination rejection at {suffix}")
    SQLean.Tests.assert (d.code == "postgresql." ++ code) s!"expected {code} at {suffix}, got {d.code}"
  for (text,code) in [
      ("SELECT a.id FROM a WHERE a.id > (SELECT min(b.fk) FROM b AS a)", "42P01"),
      ("SELECT a.id FROM a WHERE a.id > (SELECT min(fk),sum(fk) FROM b WHERE fk=z.id)", "42P01"),
      ("SELECT id,count(*) FROM a WHERE id > (SELECT min(fk),sum(fk) FROM b)", "42601"),
      ("SELECT id,count(*) FROM a WHERE id > (SELECT min(fk) FROM b)", "42803"),
      ("SELECT id FROM a WHERE id > (SELECT min(a.id) FROM b)", "42803")] do
    let child ← expectOk text (Advanced.parseQuery text)
    let some proof := NestedAggregateContract.refute? .basicV37 tables child 128
      | throw (IO.userError s!"missing nested comparison rejection for {text}")
    SQLean.Tests.assert (proof.val == code) s!"expected {code} for {text}, got {proof.val}"
  return 18

end SQLean.Tests
