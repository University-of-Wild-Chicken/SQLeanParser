import SQLean.PostgresScript
import SQLean.BoundaryContract
import SQLean.SuppliedBoundary
import Tests.ContractSupport

namespace SQLean.Tests

open BoundaryContract

example (base : Advanced.Expr) (bounds : List Advanced.Subscript)
    (h : ExcessDimensions (.subscript base bounds)) : 6 < bounds.length := by
  cases h with
  | array _ _ _ _ excess => exact excess

example (base : Advanced.Expr) (bounds : List Advanced.Subscript)
    (withinLimit : bounds.length ≤ 6) : ¬ ExcessDimensions (.subscript base bounds) := by
  intro h
  cases h with
  | array _ _ _ _ excess => exact (Nat.not_lt_of_le withinLimit) excess

-- A supplied judgment must preserve the length guard even when a
-- malformed input or an invalid bound wins before the limit is checked.
example (base : Advanced.Expr) (indices : List Advanced.Subscript)
    (h : SuppliedBoundary.Excess registry label (.subscript base indices) result) :
    6 < indices.length := by
  cases h with
  | input _ _ _ many | array _ _ _ many _ | document _ _ _ many _
  | integer _ many => exact many

-- No ordinary table declaration closes the signature lookup on its own.
example (n : Name) (tail : List SuppliedBoundary.Part) :
    ¬ SuppliedBoundary.Trace none doc (.value (.call [n] []) :: tail) result :=
  SuppliedBoundary.Trace.blocksUnbound

-- Failure before an unresolved call takes precedence, even with no registry.
example (n : Name) (h : SuppliedBoundary.Trace none doc xs (some code)) :
    SuppliedBoundary.Trace none doc (xs ++ [.value (.call [n] [])]) (some code) :=
  h.stop _

private def boundaryQuery (sql : String) : IO Advanced.Query := do
  let .ok script := PostgresScript.parse sql | throw (IO.userError sql)
  let [item] := script.statements | throw (IO.userError sql)
  let .query q := item.ast | throw (IO.userError sql)
  return q

def boundaryContractTests : IO Nat := do
  let mut count := 0
  for (sql,columns) in ([
      ("SELECT WHERE '1' IN ('1'::int, '3'::int::text)", []),
      ("SELECT WHERE '2' IN ('3'::text, 1)", []),
      ("SELECT '1' IN (1,'3'::text) AS matched", [⟨"matched",⟨.bool,false⟩,none⟩])
    ] : List (String × List SelectContract.OutputColumn)) do
    let q ← boundaryQuery sql
    let some ⟨.projected out,proof⟩ := BoundaryContract.check q | throw (IO.userError sql)
    have _typed : BoundaryContract.Decision q (.projected out) := proof
    SQLean.Tests.assert (sameOutputTypes out columns) sql
    count := count + 1
  for (sql,state) in [
      ("SELECT WHERE 'x' IN ('3'::text, 1)","22P02"),
      ("SELECT WHERE '2147483648' IN ('3'::text, 1)","22003"),
      ("SELECT '(0,0)'::point IN ('(0,0,0,0)'::box)","42883"),
      ("SELECT '(0,0)'::point IN ('(0,0)'::point, '(0,0,0,0)'::box)","42883"),
      ("SELECT '(0,0)'::point IN ('((0,0),(1,1))'::box, point(0,0))","42883"),
      ("SELECT (ARRAY[1])[1][1][1][1][1][1][1]","54000"),
      ("SELECT (ARRAY[1])[1:2][1][1][1][1][1][1]","54000"),
      ("SELECT (ARRAY[1])[1][1][1][1][1][1][1][1]","54000"),
      ("SELECT missing_handler(format('%s',(SELECT repeat(string_agg(to_char(x,'FM9'),''),2) FROM generate_series(1,3) x)))","42883"),
      ("SELECT no_xsl(query_to_xml('not SQL', true, false, '')::text, 'opaque'::text)","42883"),
      ("SELECT no_xsl(query_to_xml('not SQL', true, false, '')::text, 'opaque')","42883"),
      ("SELECT missing_handler(query_to_xml('anything', TRUE, FALSE, '')::text)","42883"),
      ("SELECT point(1,2) IN (point(2,3), '(0,0,1,1)'::box)","42883")] do
    let q ← boundaryQuery sql
    let some ⟨.rejected issue,_⟩ := BoundaryContract.check q | throw (IO.userError sql)
    SQLean.Tests.assert (issue.sqlstate == state) sql
    count := count + 1
  for sql in [
      "SELECT '(0,0)'::point IN ('(0,0,1)'::box, point(0,0))",
      "SELECT '(0,0)'::point IN ('(0,0,1,1)'::box, point(0,'bad'))",
      "SELECT (ARRAY[1])[1][1][1][1][1][1]",
      "SELECT ('{bad}'::integer[])[1][1][1][1][1][1][1]",
      "SELECT ('[]'::jsonb)[1][1][1][1][1][1][1]",
      "SELECT (ARRAY[1])[1][1][1][1][1][1][bad()]",
      "SELECT (ARRAY[1])[TRUE][1][1][1][1][1][1]",
      "SELECT missing_handler(format('%s',(SELECT repeat(string_agg(to_char(y,'FM9'),''),2) FROM generate_series(1,3) x)))",
      "SELECT missing_handler(format('%s',(SELECT repeat(string_agg(to_char(x,'FM9'),''),'no'::integer) FROM generate_series(1,3) x)))",
      "SELECT md5(format('%s',(SELECT repeat(string_agg(to_char(x,'FM9'),''),2) FROM generate_series(1,3) x)))",
      "SELECT md5(query_to_xml('not SQL', true, false, '')::text)",
      "SELECT no_xsl(query_to_xml('not SQL', true, false, '')::text, 'opaque'::int::text)",
      "SELECT length(query_to_xml('not SQL', true, false, '')::text)"] do
    let q ← boundaryQuery sql
    SQLean.Tests.assert (BoundaryContract.check q).isNone sql
    count := count + 1
  let schema := "{\"tables\":[]}"
  for (sql,code) in [
      ("SELECT (ARRAY[1])[true][1][1][1][1][1][bad()]", "42804"),
      ("SELECT (ARRAY[1])[1][1][1][1][1][1][7]", "54000"),
      ("SELECT ('{bad}'::int[])[1][1][1][1][1][1][bad()]", "22P02")] do
    let q ← boundaryQuery sql
    let some proof := SuppliedBoundary.check? schema q | throw (IO.userError sql)
    have _typed : SuppliedBoundary.Valid proof.registry q proof.decision := proof.proof
    let .reject actual := proof.decision | throw (IO.userError sql)
    SQLean.Tests.assert (actual == code) sql
    count := count + 1
  for sql in [
      "SELECT (ARRAY[1])[1][1][1][1][1][1][bad()]",
      "SELECT (ARRAY[1])[1][1][1][1][1][1]",
      "SELECT '(0,0)'::point IN ('(0,0,1,1)'::box)"] do
    let q ← boundaryQuery sql
    SQLean.Tests.assert (SuppliedBoundary.check? schema q).isNone sql
    count := count + 1
  return count

end SQLean.Tests
