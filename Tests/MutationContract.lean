import SQLean.MutationContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced SelectContract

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
  let malformed := Advanced.Statement.update {
    table := "t", assignments := [⟨"n", .parameter (.anonymous 2)⟩],
    returning := [.expression (.parameter (.anonymous 1))]}
  match MutationContract.check .basicV36 catalog params malformed with
  | .error (.invalid d) => SQLean.Tests.assert (d.code == "parameter_notation") "wrong parameter ordering classification"
  | _ => throw (IO.userError "mutation accepted reversed anonymous ordinals")
  pure (cases.length + 1)

end SQLean.Tests
