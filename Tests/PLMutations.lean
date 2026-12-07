import SQLean.PLpgSQL.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced PLpgSQL

example : FallsThrough (.mutation cmd into .done) := .mutation .done

def plMutationTests : IO Unit := do
  let catalog : Catalog := [{name := "t", columns := [{name := "id", type := ⟨.int, []⟩, nullable := some false}]}]
  let run : String → IO (Except SelectContract.Failure Unit) := fun sql => do
    let block ← expectOk sql (parsePLBlock sql)
    let roundTrip ← expectOk sql (Advanced.parse (Advanced.renderPostgres (.doBlock block)))
    SQLean.Tests.assert (roundTrip == .doBlock block) sql
    return (PLpgSQL.check .basicV37 1024 block catalog).map (fun _ => ())
  for src in ["DECLARE id int := 8; BEGIN INSERT INTO t(id) VALUES(id); END",
      "DECLARE n int; BEGIN UPDATE t SET id=5 RETURNING id INTO STRICT n; END",
      "DECLARE r record; BEGIN DELETE FROM t RETURNING * INTO r; ASSERT r.id=8; END",
      "BEGIN DELETE FROM t; ASSERT FOUND; END"] do
    let _ ← expectOk src ((← run src).mapError reprStr)
  for (src, reason) in [
      ("DECLARE id int; BEGIN UPDATE t SET id=id; END", "postgresql.42702"),
      ("DECLARE id int; BEGIN DELETE FROM t WHERE id=2; END", "postgresql.42702"),
      ("BEGIN DELETE FROM t RETURNING id; END", "postgresql.42601"),
      ("DECLARE x int; BEGIN DELETE FROM t INTO x; END", "postgresql.42601"),
      ("BEGIN DELETE FROM t WHERE id=$2; END", "postgresql.42P02"),
      ("DECLARE x CONSTANT int := 2; BEGIN DELETE FROM t RETURNING id INTO x; END", "plpgsql_constant"),
      ("BEGIN INSERT INTO t SELECT 1; END", "plpgsql_query_expression")] do
    match ← run src with
    | .error (.invalid d) | .error (.unsupported d) => SQLean.Tests.assert (d.code == reason) (src ++ " " ++ d.code)
    | _ => throw (IO.userError src)

end SQLean.Tests
