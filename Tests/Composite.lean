import SQLean.CompositeContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced CompositeContract

example (proof : { t : SelectContract.ExactType // FieldValid catalog expr t }) :
    FieldValid catalog expr proof.val := proof.property

private def castField (raw fieldName : String) : Advanced.Expr :=
  .fieldSelect (.cast (.literal (.text raw)) ⟨.named none "pair",[]⟩) fieldName

def compositeTests : IO Nat := do
  let registry : Registry := [⟨"public","pair",true,true,[⟨"left",.int4⟩,⟨"right",.text⟩]⟩]
  for (raw,fieldName,expected) in [
      ("(-2147483648,a)","left",⟨SelectContract.ScalarType.int32,false⟩),
      ("(,a)","left",⟨.int32,true⟩),("(1,)","right",⟨.text,true⟩),("(,NULL)","right",⟨.text,false⟩)] do
    let typed ← expectOk raw ((checkField (some registry) (castField raw fieldName)).mapError reprStr)
    SQLean.Tests.assert (typed.val == expected) "record field type or nullability differs"
  for raw in ["(2147483648,x)","(bad,x)","(1)","(1,x,y)","(1,\"x,y\")"] do
    expectError raw (checkField (some registry) (castField raw "right"))
  expectError "unbound composite" (checkField none (castField "(0,x)" "left"))
  expectError "unbound field" (checkField (some registry) (castField "(0,x)" "other"))
  let cases := ["SELECT (t).a FROM t", "SELECT ((t).a).b FROM t",
    "SELECT ((t).a)[1].b FROM t","SELECT (ROW(3,4)).f1", "SELECT ('(1,x)'::pair).right"]
  for sql in cases do
    let ast ← expectOk sql (Advanced.parse sql)
    let rendered := renderPostgres ast
    let parsed ← expectOk rendered (Advanced.parse rendered)
    SQLean.Tests.assert (ast == parsed) rendered
    expectError "SQLite composite field control" (Advanced.parseSQLite sql)
  return 16

end SQLean.Tests
