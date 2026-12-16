import SQLean.RoutineContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced PLpgSQL

example (q : Advanced.Query) :
    PLpgSQL.FallsThrough (.forQuery none ["x"] q (.returnValue .null .done) .done) :=
  .queryDone .done

example (q : Advanced.Query) : ¬ PLpgSQL.FallsThrough
    (.forQuery none ["x"] q (.returnValue .null .done) (.returnValue .null .done)) := by
  intro path
  have := path.noReturn
  contradiction

example {ctx locals cols targets} (h : ProjectedTargets ctx locals true cols targets)
    (enabled : ctx.strictMultiAssignment = true) : RowTargets locals true cols targets :=
  h.strict enabled

example : singletonMismatch (.selectInto [.literal (.int 1)] false ["x","y"] none .done) := by
  decide

example : ¬ singletonMismatch (.selectInto [.literal (.int 1)] false ["x","y"]
    (some (.literal (.bool false))) .done) := by decide

def plQueryTests : IO Unit := do
  let catalog : Catalog := [{name := "t", schema := some "public", columns := [
    {name := "id", type := ⟨.int, []⟩, nullable := some false},
    {name := "note", type := ⟨.text, []⟩, nullable := some true}]}]
  let run : String → String → IO (Except SelectContract.Failure Unit) := fun result body => do
    let sql := "CREATE FUNCTION f(id int) RETURNS " ++ result ++ " LANGUAGE plpgsql AS $$" ++ body ++ "$$"
    let stmt ← expectOk sql (Advanced.parse sql)
    SQLean.Tests.assert ((← expectOk sql (Advanced.parse (Advanced.renderPostgres stmt))) == stmt) sql
    let .routine r := stmt | throw (IO.userError sql)
    return (RoutineContract.check .basicV37 catalog r).map (fun _ => ())
  for (ty,body) in [
      ("SETOF int", "BEGIN RETURN QUERY SELECT g.i FROM generate_series(1,$1) WITH ORDINALITY AS g(i,n) ORDER BY n; END"),
      ("int", "DECLARE c CURSOR(lo int) FOR SELECT v FROM generate_series(c.lo,3) g(v); v int; BEGIN OPEN c(2); FETCH c INTO v; RETURN v; END"),
      ("SETOF int", "BEGIN RETURN QUERY SELECT x.id+$1 FROM public.t x WHERE x.id>=f.id ORDER BY x.id; END"),
      ("SETOF int", "BEGIN RETURN QUERY SELECT t.id AS id FROM t ORDER BY id; END"),
      ("text", "DECLARE n int; s text; BEGIN <<rows>> FOR n,s IN SELECT * FROM t LOOP EXIT rows; END LOOP rows; RETURN s; END"),
      ("text", "DECLARE note text; BEGIN SELECT t.note FROM t INTO STRICT note; RETURN note; END"),
      ("int", "DECLARE x int; BEGIN SELECT t.id,t.note INTO x FROM t; RETURN x; END"),
      ("text", "DECLARE x int; y text; BEGIN SELECT t.id INTO x,y FROM t; RETURN y; END"),
      ("int", "DECLARE x int; BEGIN FOR x IN SELECT t.id,t.note FROM t LOOP NULL; END LOOP; RETURN x; END"),
      ("text", "DECLARE x int; y text; BEGIN FOR x,y IN SELECT t.id FROM t LOOP NULL; END LOOP; RETURN y; END"),
      ("int", "DECLARE n int NOT NULL := 0; BEGIN SELECT INTO STRICT n t.id FROM t; RETURN n; END"),
      ("int", "BEGIN SELECT INTO $1 t.id FROM t ORDER BY t.id; RETURN f.id; END")] do
    let _ ← expectOk body ((← run ty body).mapError reprStr)
  for (ty,body,reason) in [
      ("SETOF int", "BEGIN RETURN QUERY SELECT id FROM generate_series(1,id) g(id); END", "postgresql.42702"),
      ("SETOF int", "BEGIN RETURN QUERY SELECT id FROM t; END", "postgresql.42702"),
      ("SETOF int", "BEGIN RETURN QUERY SELECT f.id FROM t f; END", "postgresql.42702"),
      ("SETOF int", "BEGIN RETURN QUERY SELECT * FROM t; END", "plpgsql_return_query_type"),
      ("int", "DECLARE x CONSTANT int := 1; BEGIN SELECT t.id INTO x FROM t; RETURN x; END", "plpgsql_constant"),
      ("int", "DECLARE x int NOT NULL := 1; BEGIN SELECT t.id INTO x FROM t; RETURN x; END", "plpgsql_query_null"),
      ("int", "DECLARE x int; BEGIN FOR x IN SELECT t.id FROM t LOOP RETURN x; END LOOP; END", "routine_plpgsql_fallthrough"),
      ("int", "BEGIN FOR missing IN SELECT t.id FROM t LOOP NULL; END LOOP; RETURN 1; END", "plpgsql_query_target")] do
    match ← run ty body with
    | .error (.invalid d) | .error (.unsupported d) => SQLean.Tests.assert (d.code == reason) s!"{body}: {d.code}"
    | _ => throw (IO.userError body)
  let .doBlock b ← expectOk "DO with table" (Advanced.parse "DO $$DECLARE x text; BEGIN SELECT t.note INTO x FROM t; END$$")
    | throw (IO.userError "expected DO")
  let _ ← expectOk "DO catalog" ((PLpgSQL.check .basicV37 1024 b catalog).mapError reprStr)
  expectError "empty DO catalog" (PLpgSQL.check .basicV37 1024 b)

end SQLean.Tests
