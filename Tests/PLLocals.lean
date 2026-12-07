import SQLean.PLpgSQL.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced

private def goodBlocks := [
  "DECLARE x INT; BEGIN SELECT 1,2 INTO x; ASSERT x=1; END",
  "DECLARE x INT; y INT := 4; BEGIN SELECT 1 INTO x,y; ASSERT y IS NULL; END",
  "DECLARE x INT := 2; y INT := 3; BEGIN SELECT y,x INTO STRICT x,y; ASSERT found; END",
  "DECLARE x INT; BEGIN SELECT INTO x 3 WHERE false; ASSERT x IS NULL; END",
  "DECLARE i INT := 2; BEGIN <<r>> FOR i IN REVERSE i..1 BY 1 LOOP ASSERT r.i=i; END LOOP; ASSERT i=2; END",
  "BEGIN FOR i IN 1..2 LOOP RAISE NOTICE '%', CASE WHEN i IN (1,2) THEN i ELSE 0 END; END LOOP; END",
  "DECLARE x INT NOT NULL := 4; y CONSTANT BIGINT DEFAULT x + 1; BEGIN ASSERT y = 5; END",
  "DECLARE x INT := 2; BEGIN DECLARE x INT := x + 3; BEGIN ASSERT x = 5; END; ASSERT x = 2; END",
  "DECLARE found TEXT := 'local'; BEGIN PERFORM 2; ASSERT found = 'local'; END",
  "DECLARE perform INT; BEGIN perform = 3; ASSERT perform = 3; END",
  "DECLARE \"end\" INT; BEGIN \"end\" := 3; ASSERT \"end\" = 3; END",
  "DECLARE x CONSTANT BOOLEAN; BEGIN ASSERT x IS NULL; END",
  "BEGIN found := NULL; ASSERT found IS NULL; END",
  "DECLARE x INT; BEGIN x := 1; BEGIN x := x + 1; END; ASSERT x = 2; END",
  "DECLARE DECLARE x INT := 1; BEGIN DECLARE x BOOLEAN := TRUE; BEGIN ASSERT x; END; ASSERT x = 1; END"]

private def badBlocks := [
  "DECLARE x INT; BEGIN SELECT 1,unknown_col INTO x; END",
  "DECLARE x INT; y INT NOT NULL := 2; BEGIN SELECT 1 INTO x,y; END",
  "DECLARE x CONSTANT INT := 0; BEGIN SELECT 1 INTO x; END",
  "DECLARE x INT NOT NULL := 2; BEGIN SELECT 1 INTO x WHERE false; END",
  "BEGIN FOR i IN 1..2 LOOP NULL; END LOOP; ASSERT i=2; END",
  "BEGIN FOR i IN true..2 LOOP NULL; END LOOP; END",
  "DECLARE x INT; x BOOL; BEGIN NULL; END",
  "DECLARE x INT := x; BEGIN NULL; END",
  "DECLARE x INT := y; y INT := 2; BEGIN NULL; END",
  "DECLARE y INT NOT NULL; BEGIN NULL; END",
  "DECLARE y INT NOT NULL := NULL; BEGIN NULL; END",
  "DECLARE x INT NOT NULL := 1; BEGIN x := NULL; END",
  "DECLARE y CONSTANT INT := 1; BEGIN y := 2; END",
  "BEGIN arg := 2; END",
  "BEGIN DECLARE local INT; BEGIN local := 1; END; PERFORM local; END",
  "DECLARE x INT; BEGIN x := TRUE; END",
  "DECLARE x INT; y INT NOT NULL := x; BEGIN NULL; END"]

def plLocalTests : IO Nat := do
  for body in goodBlocks do
    let original ← expectOk body (parsePLBlock body)
    let sql := renderPostgres (.doBlock original)
    let roundTrip ← expectOk sql (Advanced.parse sql)
    SQLean.Tests.assert (roundTrip == .doBlock original) s!"changed PL body: {sql}"
    let result ← expectOk body ((PLpgSQL.check .basicV37 1024 original).mapError reprStr)
    have _ := result.down.valid
  for body in badBlocks do
    let ast ← expectOk body (parsePLBlock body)
    expectError body (PLpgSQL.check .basicV37 1024 ast)
  for body in ["DECLARE if INTEGER; BEGIN NULL; END", "DECLARE y INT DEFAULT := 3; BEGIN NULL; END",
      "BEGIN DECLARE x INT; BEGIN x := ; END; END",
      "DECLARE select INT; BEGIN select := 2; END",
      "DECLARE analyse INT; BEGIN PERFORM analyse; END"] do
    expectError body (parsePLBlock body)
  return goodBlocks.length + badBlocks.length + 5

end SQLean.Tests
