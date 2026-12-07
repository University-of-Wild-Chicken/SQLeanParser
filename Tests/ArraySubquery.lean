import SQLean.SelectContract.Checker
import SQLean.RenderContract.Translation
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced SelectContract

example (child : Advanced.Query) : RenderContract.translateExpr (.arrayQuery child) =
    .arrayQuery (RenderContract.translateParameters child) := by rw [RenderContract.translateExpr]

example (valid : subqueries (CTEEnv.nested env) child [col] uses) :
    ExprValidCore subqueries params env scope (.arrayQuery child) (some ⟨col.type.base.asArray, false⟩) uses :=
  .arrayQuery valid

def arraySubqueryTests : IO Nat := do
  let samples : List (String × ScalarType × Option CollationId) := [
    ("SELECT ARRAY(SELECT 1)", ScalarType.int32.asArray, none),
    ("SELECT ARRAY(SELECT CAST(NULL AS INTEGER) WHERE FALSE)", ScalarType.int32.asArray, none),
    ("SELECT ARRAY(SELECT CAST('x' AS VARCHAR(3)) COLLATE \"C\")", (ScalarType.varchar [3]).asArray, some .c),
    ("SELECT ARRAY(VALUES (ARRAY[1,2]),(ARRAY[3,4]))", ScalarType.int32.asArray, none),
    ("WITH vals(x) AS (VALUES (1),(2)) SELECT ARRAY(TABLE vals)", ScalarType.int32.asArray, none)]
  for (sql, type, coll) in samples do
    let query ← expectOk sql (parseQuery sql)
    let certificate ← expectOk sql ((checkQuery .basicV37 [] [] query 1024).mapError reprStr)
    SQLean.Tests.assert (certificate.output == [⟨"array", ⟨type, false⟩, coll⟩]) "incorrect array subquery descriptor"
    let canonical ← expectOk sql (Advanced.parse (renderPostgres (.query query)))
    SQLean.Tests.assert (canonical == .query query) "array subquery changed on round trip"
    expectError "SQLite array subquery" (Advanced.parseSQLite sql)
  let wrongWidth ← expectOk "syntactic width" (parseQuery "SELECT ARRAY(SELECT 1,2)")
  expectError "array subquery width" (checkQuery .basicV37 [] [] wrongWidth 1024)
  let terms ← expectOk "ANY AST" (parseExpression "1 = ANY(ARRAY(SELECT 1))")
  unless terms matches .quantifiedComparison .eq .any _ (.arrayQuery _) do
    throw (IO.userError "ANY array and ANY subquery shapes were confused")
  expectError "direct postfix subscript" (parseExpression "ARRAY(SELECT 1)[1]")
  let _ ← expectOk "parenthesized subscript" (parseExpression "(ARRAY(SELECT 1))[1]")
  return samples.length + 4

end SQLean.Tests
