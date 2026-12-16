import SQLean.MutationContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced SelectContract

/-- The MERGE certificate retains type and collation for precisely the ON
expression under the union of the two independently checked namespaces. -/
example (h : MutationContract.BodyValidIn p catalog params env (.merge m) output uses) :
    ∃ target source : SelectContract.Scope, ∃ targetUses sourceUses joinUses type coll,
      SourceValid p catalog params [] (some (.table m.table m.alias [] m.schema)) target targetUses ∧
      SourceValid p catalog params env (some m.source) source sourceUses ∧
      ExprValidCore (QueryValid p catalog params) params env (target ++ source) m.on type joinUses ∧
      ExprCollationValidCore (QueryValid p catalog params) p params env (target ++ source) m.on type coll := by
  cases h with
  | merge left _ _ right join _ _ =>
    cases join with
    | expression typed collation => exact ⟨_,_,_,_,_,_,_,left,right,typed,collation⟩

/-- A typed assignment preserves the target width whether a column
takes a default or an expression. -/
example (h : MutationContract.WriteInputs p catalog params env scope exprs columns uses) :
    exprs.length = columns.length := h.width

/-- Only a genuine untyped constant is read by the target input function.
The same textual value already resolved to TEXT has no integer assignment. -/
example (raw : String) :
    MutationContract.projectedInput
      ⟨"x",.unknown false,.none,.unknownConstant,some (some raw,[])⟩ .int32 =
        LiteralInput.classify .int32 raw := rfl

example (raw : String) :
    MutationContract.projectedInput
      ⟨"x",.known ⟨.text,false⟩,.none,.known,some (some raw,[])⟩ .int32 =
        .refused "42804" := rfl

example (raw : String) (cs : List CollationId) :
    MutationContract.projectedInput
      ⟨"x",.unknown false,.none,.unknownWrapper,some (some raw,cs)⟩ .int32 =
        .outside := rfl

example (h : MutationContract.projectedInputs inputs targets = .accepted) :
    inputs.length = targets.length := MutationContract.projectedInputs.width h

/-- A component alias of a JOIN need not differ from the target. The
ordinary expression lookup checks the actual reference when present. -/
example (left right : Advanced.From) (l : MutationContract.namedMergeTree left = true)
    (r : MutationContract.namedMergeTree right = true) :
    MutationContract.mergeNamespace (.join kind left right condition) = some none := by
  simp [MutationContract.mergeNamespace,MutationContract.namedMergeTree,l,r,
    MutationContract.mergeSourceName,guard]

private def table : CatalogTable :=
  {name := "t", columns := [{name := "n", type := ⟨.int, []⟩, nullable := some false}]}
private def col : OutputColumn := ⟨"n", ⟨.int32, false⟩, none⟩

/-- Direct derivation for DELETE FROM t RETURNING *. In particular the
returning row is derived from the resolved target's real column list. -/
private theorem deleteStar :
    MutationContract.BodyValid .basicV36 [table] []
      (.delete {table := "t", returning := [.all none]}) [col] [] := by
  apply MutationContract.BodyValidIn.delete (targetUses := []) (sourceUses := [])
    (whereUses := []) (resultUses := []) (targetScope := SelectContract.Scope.ofTable table.identity none [col])
    (sourceScope := .empty)
  · exact .table (Or.inr rfl) (by simp) rfl (by simp) (.cons rfl .nil)
  · exact .empty
  · decide
  · exact .absent
  · exact .all rfl (by decide) .nil

example : MutationContract.Valid .basicV36 [table] []
    (.delete {table := "t", returning := [.all none]}) [col] := by
  exact .certified (by decide) (by decide) (by decide) deleteStar (by decide)

def mutationContractTests : IO Nat := do
  let target := {table with schema := some "s", primaryKey := ["n"]}
  let catalog := [target, {table with name := "other"}]
  let params : SelectContract.ParameterEnv := [1, 2, 3, 4].map fun n => ⟨n, ⟨.int, []⟩, false⟩
  let cases : List (String × List OutputColumn) := [
    ("INSERT INTO s.t(n) SELECT NULL RETURNING n", [col]),
    ("INSERT INTO s.t(n) SELECT '7' FROM other WHERE other.n=1", []),
    ("UPDATE s.t SET n=1.5 RETURNING n", [col]),
    ("DELETE FROM s.t AS x USING other y RETURNING x.ctid AS tid, y.tableoid, x.*",
      [⟨"tid",⟨.catalogAtom .tid,false⟩,none⟩,⟨"tableoid",⟨.catalogAtom .oid,false⟩,none⟩,col]),
    ("MERGE INTO s.t t USING other a JOIN other b ON a.n=b.n ON t.n=a.n " ++
      "WHEN MATCHED THEN UPDATE SET n=b.n WHEN NOT MATCHED THEN INSERT VALUES (a.n)", []),
    ("MERGE INTO s.t t USING other a JOIN other t ON a.n=t.n ON TRUE WHEN MATCHED THEN DO NOTHING", []),
    ("INSERT INTO s.t VALUES (DEFAULT), (?) RETURNING n", [col]),
    ("DELETE FROM s.t RETURNING *", [col]),
    ("INSERT INTO s.t VALUES (?) ON CONFLICT (n) WHERE n >= ? " ++
      "DO UPDATE SET n=excluded.n WHERE s.t.n = ? RETURNING ? AS marker",
      [⟨"marker", ⟨.int32, false⟩, none⟩]),
    ("MERGE INTO s.t AS x USING other AS y ON x.n = y.n " ++
      "WHEN MATCHED AND y.n = ? THEN UPDATE SET n = ? WHEN MATCHED THEN DELETE " ++
      "WHEN NOT MATCHED THEN INSERT (n) VALUES (y.n)", []),
    ("MERGE INTO t a USING (SELECT ? AS n) b ON FALSE " ++
      "WHEN NOT MATCHED AND b.n = ? THEN INSERT DEFAULT VALUES WHEN MATCHED THEN DO NOTHING", []),
    ("INSERT INTO s.t VALUES (?), (?) RETURNING n", [col]),
    ("UPDATE s.t SET n = ? FROM (SELECT ? AS v) other WHERE other.v = ? RETURNING s.t.n, ? AS marker",
      [col, ⟨"marker", ⟨.int32, false⟩, none⟩]),
    ("DELETE FROM s.t USING other WHERE t.n = other.n RETURNING *", [col, col]),
    ("INSERT INTO s.t (n) SELECT n FROM other ON CONFLICT DO NOTHING RETURNING n", [col]),
    ("UPDATE s.t AS x SET n = NULL RETURNING x.*", [col])]
  for (sql, expected) in cases do
    let ast ← expectOk sql (Advanced.parse sql)
    let checked ← expectOk sql ((MutationContract.check .basicV36 catalog params ast).mapError reprStr)
    have _static := checked.valid
    SQLean.Tests.assert (checked.output == expected) s!"wrong mutation output: {sql}"
    let replay ← expectOk sql (Advanced.parse (Advanced.render ast))
    SQLean.Tests.assert (replay == ast) s!"mutation rendering changed a clause: {sql}"
  let refused := [
    ("INSERT INTO s.t(n) SELECT 'bad'", "postgresql.22P02"),
    ("INSERT INTO s.t(n) SELECT '7' ORDER BY 1", "postgresql.42804"),
    ("UPDATE s.t SET n='bad' WHERE missing", "column_binding"),
    ("INSERT INTO s.t(n) VALUES(1) ON CONFLICT(n) WHERE (SELECT missing) DO NOTHING", "postgresql.0A000"),
    ("DELETE FROM s.t USING other RETURNING ctid", "postgresql.42702"),
    ("MERGE INTO s.t t USING other a JOIN other t ON a.n=t.n ON t.n=a.n WHEN MATCHED THEN DO NOTHING",
      "ambiguous_relation_reference")]
  for (sql,code) in refused do
    let ast ← expectOk sql (Advanced.parse sql)
    let .error (.invalid issue) := MutationContract.check .basicV36 catalog params ast
      | throw (IO.userError s!"missing mutation rejection: {sql}")
    SQLean.Tests.assert (issue.code == code) s!"unexpected mutation diagnostic {issue.code}: {sql}"
  let malformed := Advanced.Statement.update {
    table := "t", assignments := [⟨"n", .parameter (.anonymous 2)⟩],
    returning := [.expression (.parameter (.anonymous 1))]}
  match MutationContract.check .basicV36 catalog params malformed with
  | .error (.invalid d) => SQLean.Tests.assert (d.code == "parameter_notation") "wrong parameter ordering classification"
  | _ => throw (IO.userError "mutation accepted reversed anonymous ordinals")
  pure (cases.length + refused.length + 1)

end SQLean.Tests
