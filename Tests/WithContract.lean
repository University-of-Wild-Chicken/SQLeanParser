import SQLean.WithContract.Nominal
import SQLean.MutationTreeContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced

private def tables : Catalog := ["t", "log", "hidden"].map fun name =>
  {name, columns := [{name := "id", type := ⟨.int, []⟩, nullable := some false}]}

private def cases : List (String × List String) := [
  ("WITH moved(k) AS (DELETE FROM t WHERE id = 1 RETURNING id) INSERT INTO log SELECT k FROM moved RETURNING id", ["id"]),
  ("WITH moved(k) AS (DELETE FROM t RETURNING id), copied AS (INSERT INTO log SELECT k FROM moved RETURNING id) SELECT id AS result FROM copied", ["result"]),
  ("WITH ids(k) AS (VALUES (1)) UPDATE t SET id = ids.k FROM ids WHERE t.id = ids.k RETURNING t.id", ["id"]),
  ("WITH ids(k) AS (VALUES (1)) DELETE FROM t USING ids WHERE t.id = ids.k RETURNING ids.k", ["k"]),
  ("WITH erased AS NOT MATERIALIZED (DELETE FROM t) SELECT 1 AS a", ["a"]),
  ("WITH RECURSIVE erased AS (DELETE FROM t) SELECT 1 AS a", ["a"]),
  ("WITH hidden AS (DELETE FROM hidden) INSERT INTO hidden VALUES (1)", []),
  ("WITH gone AS (DELETE FROM t) SELECT (WITH gone(x) AS (VALUES (3)) SELECT x FROM gone) AS n", ["n"])]

private def parseWith (sql : String) : IO WithStatement := do
  let .withStatement cmd ← expectOk sql (Advanced.parse sql) | throw (IO.userError "expected top-level WITH statement")
  let canonical ← expectOk sql (Advanced.parse (Advanced.renderPostgres (.withStatement cmd)))
  SQLean.Tests.assert (canonical == .withStatement cmd) "canonical WITH changed the original typed body"
  return cmd

def withContractTests : IO Nat := do
  for (sql, names) in cases do
    let cmd ← parseWith sql
    let cert ← expectOk sql ((WithContract.check .basicV37 tables [] cmd).mapError reprStr)
    SQLean.Tests.assert (cert.output.map (·.name) == names && cert.uses.isEmpty) "wrong WITH output/parameters"
  for sql in ["WITH hidden AS (DELETE FROM t) SELECT 1 FROM hidden",
      "WITH hidden AS (DELETE FROM t) SELECT 1 WHERE EXISTS (SELECT 1 FROM hidden)",
      "WITH hidden AS (DELETE FROM t), copied AS (SELECT id FROM hidden) SELECT 1",
      "WITH hidden AS (DELETE FROM t) INSERT INTO log SELECT 1 FROM hidden",
      "WITH hidden AS (DELETE FROM t) UPDATE t SET id = (SELECT 1 FROM hidden)",
      "WITH hidden AS (DELETE FROM t) DELETE FROM t USING hidden",
      "WITH erased(x) AS (DELETE FROM t) SELECT 1",
      "WITH a AS (DELETE FROM t), a AS (SELECT 1) SELECT 1",
      "WITH RECURSIVE t AS (DELETE FROM t) SELECT 1"] do
    expectError sql (WithContract.check .basicV37 tables [] (← parseWith sql))
  let paramSql := "WITH moved(k) AS (DELETE FROM t WHERE id = $1 RETURNING id) SELECT k + $2 AS n FROM moved"
  let params : SelectContract.ParameterEnv := [⟨1, ⟨.int, []⟩, false⟩, ⟨2, ⟨.int, []⟩, false⟩]
  let cmd ← parseWith paramSql
  let cert ← expectOk paramSql ((WithContract.check .basicV37 tables params cmd).mapError reprStr)
  SQLean.Tests.assert (cert.uses == [.numbered 1, .numbered 2]) "parameter occurrence order changed"
  expectError "missing WITH argument" (WithContract.check .basicV37 tables [] cmd)
  expectError "bounded WITH list" (WithContract.check .basicV37 tables params cmd 1)
  expectError "SQLite writable CTE" (Advanced.parseSQLite cases.head!.1)
  let nested := "SELECT * FROM (WITH d AS (DELETE FROM t RETURNING id) SELECT * FROM d) AS q"
  let .mutationTree tree ← expectOk nested (Advanced.parse nested) | throw (IO.userError "expected a nested write")
  let .error (.invalid diag) := MutationTreeContract.check .basicV37 tables [] tree 1024
    | throw (IO.userError "expected a placement error for the nested write")
  SQLean.Tests.assert (diag.code == "postgresql.0A000") "wrong nested write diagnostic"
  let mixed : Catalog := [{name := "job", schema := some "app", exposeUnqualified := true, columns := [
    {name := "id", type := ⟨.bigInt,[]⟩, nullable := some false},
    {name := "state", type := ⟨.named (some "app") "state",[]⟩, nullable := some false}]}]
  let enum : NominalContract.EnumType := ⟨⟨"app","state"⟩,["ready","busy"]⟩
  let reg : NominalContract.Snapshot := ⟨["app","pg_catalog"],[enum],[⟨"app","job"⟩],[],[],some "app",none⟩
  let q ← parseWith "WITH a(k,s) AS (SELECT id,state FROM job WHERE state != 'busy' FOR UPDATE SKIP LOCKED), d AS (DELETE FROM job WHERE id IN (SELECT k FROM a) RETURNING id,state) SELECT state FROM job WHERE id IN (SELECT id FROM d)"
  let proof ← expectOk "registered enum WITH" ((WithContract.checkRegistered .basicV37 mixed [] (some reg) q).mapError reprStr)
  SQLean.Tests.assert (proof.fields == [.named ⟨"state",⟨.enumeration enum,false⟩,false⟩]) "WITH lost registered enum identity"
  expectError "missing registry" (WithContract.checkRegistered .basicV37 mixed [] none q)
  expectError "absent enum" (WithContract.checkRegistered .basicV37 mixed [] (some {reg with enums := []}) q)
  expectError "short WITH fuel" (WithContract.checkRegistered .basicV37 mixed [] (some reg) q 1)
  let typedParams : SelectContract.ParameterEnv := [⟨1,⟨.bool,[]⟩,true⟩,⟨2,⟨.named (some "app") "state",[]⟩,true⟩]
  let stmt ← expectOk "enum CASE" (Advanced.parse
    "UPDATE job SET state=CASE WHEN $1 THEN $2::app.state ELSE state END RETURNING id,state")
  let checked ← expectOk "mixed assignment"
    ((WithContract.Nominal.checkStandalone .basicV37 reg mixed typedParams stmt 1024).mapError reprStr)
  SQLean.Tests.assert (checked.uses == [.numbered 1,.numbered 2] && checked.output.map (·.name) == ["id","state"])
    "registered-type write lost its parameter order or row shape"
  for sql in ["INSERT INTO job VALUES (1,'other')", "UPDATE job SET state='ready'::text",
      "UPDATE job SET state=CASE WHEN true THEN 'ready' ELSE 'busy' END",
      "UPDATE job SET state='ready' RETURNING count(*)",
      "DELETE FROM job WHERE id IN (SELECT state FROM job)"] do
    expectError sql (WithContract.Nominal.checkStandalone .basicV37 reg mixed [] (← expectOk sql (Advanced.parse sql)) 1024)
  return cases.length + 24

end SQLean.Tests
