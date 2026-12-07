import SQLean.PLpgSQL.Portal
import SQLean.RoutineContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced PLpgSQL

example (previous : List PLLocalDecl) (body : PLProgram) : PLProgram := .declared previous body .done

private abbrev intValue : Advanced.Expr → Int := fun _ => 1

example : observeOpenFor .unassigned true = .sqlstate "22005" := rfl
example : observeOpenFor .closed true = .complete ⟨.live .before, none, .unchanged⟩ := rfl
example : observeOpenFor (.live .before) false = .sqlstate "42P03" := rfl
example : observeOpenFor .unassigned false = .complete ⟨.live .before, none, .unchanged⟩ := rfl
example : observePortal .unassigned (.fetch .next ["x"]) true intValue 0 = .sqlstate "22004" := rfl
example : observePortal (.live .before) .openCursor false intValue 0 = .sqlstate "42P03" := rfl
example : observePortal .closed .closeCursor true intValue 0 = .sqlstate "34000" := rfl
example : observePortal (.live .onRow) (.move .prior) false intValue 0 = .sqlstate "55000" := rfl
example : observePortal (.live .before) (.fetch .next ["x"]) true intValue 0 =
    .complete ⟨.live .unknown, some false, .nulls ["x"]⟩ := rfl
example : observePortal (.live .before) (.fetch .next ["x"]) true intValue 1 =
    .complete ⟨.live .unknown, some true, .row ["x"]⟩ := rfl
example : finishCursorLoop .unassigned false = .complete ⟨.unassigned,some false,.unchanged⟩ := rfl
example : finishCursorLoop .closed true = .complete ⟨.closed,some true,.unchanged⟩ := rfl
example : FallsThrough (.forCursor none "r" "c" (.returnValue .null .done) .done) := .cursorDone .done

example : observePositioned .unassigned true true = .sqlstate "42704" := rfl
example : observePositioned .closed true true = .sqlstate "34000" := rfl
example : observePositioned (.live .before) true true = .sqlstate "24000" := rfl
example : observePositioned (.live .after) true true = .sqlstate "24000" := rfl
example : observePositioned (.live .onRow) true false = .completed false := rfl

def plCursorTests : IO Unit := do
  let catalog : Catalog := [{name := "t", columns := [
    {name := "id", type := ⟨.int, []⟩, nullable := some false}]}]
  expectError "explicit cursor direction requires FROM or IN"
    (Advanced.parse "DO $$DECLARE c CURSOR FOR SELECT 1; x int; BEGIN FETCH NEXT c INTO x; END$$")
  for (body, accepted) in [
      ("DECLARE c CURSOR FOR SELECT * FROM t; BEGIN FOR rowvar IN c LOOP UPDATE t SET id=rowvar.id WHERE CURRENT OF c; END LOOP; RETURN 1; END", true),
      ("DECLARE c refcursor; v int; BEGIN OPEN c FOR SELECT * FROM t; FETCH c INTO v; DELETE FROM t WHERE CURRENT OF c; RETURN 1; END", true),
      ("DECLARE c refcursor; BEGIN DELETE FROM t WHERE CURRENT OF c; RETURN 1; END", false),
      ("DECLARE c refcursor; v int; BEGIN OPEN c SCROLL FOR SELECT id FROM t; FETCH LAST FROM c INTO v; CLOSE c; RETURN v; END", true),
      ("DECLARE c pg_catalog.refcursor; v int; BEGIN OPEN c FOR EXECUTE 'SELECT id FROM t WHERE id = $1' USING 4; FETCH c INTO v; RETURN v; END", true),
      ("DECLARE c CONSTANT refcursor; BEGIN OPEN c FOR SELECT 1; RETURN 1; END", false),
      ("DECLARE c refcursor; v int; BEGIN OPEN c FOR SELECT id FROM t; c := 'other'; FETCH c INTO v; RETURN v; END", false),
      ("DECLARE c CURSOR(x int,y int) FOR SELECT c.x+c.y; v int; BEGIN OPEN c(y:=4,x:=3); FETCH c INTO v; RETURN v; END", true),
      ("DECLARE c CURSOR(x int,y int) FOR SELECT x+y; v int; BEGIN OPEN c(y:=4,3); FETCH c INTO v; RETURN v; END", false),
      ("DECLARE c SCROLL CURSOR FOR SELECT id FROM t; v int; BEGIN OPEN c; FETCH LAST FROM c INTO v; MOVE BACKWARD ALL IN c; CLOSE c; RETURN v; END", true),
      ("DECLARE c CURSOR FOR SELECT id FROM t; BEGIN FOR r IN c LOOP RETURN r.id; END LOOP; RETURN 0; END", true),
      ("DECLARE c CURSOR FOR SELECT id FROM t; BEGIN FOR r IN c LOOP RETURN r.id; END LOOP; END", false),
      ("DECLARE c CURSOR FOR SELECT id FROM t; BEGIN OPEN c; OPEN c; RETURN 1; END", true),
      ("DECLARE c CURSOR FOR SELECT id FROM t; v int; BEGIN FETCH FORWARD 1 FROM c INTO v; RETURN v; END", false),
      ("DECLARE c CURSOR FOR SELECT id FROM t; v int NOT NULL := 0; BEGIN FETCH c INTO v; RETURN v; END", false)] do
    let sql := "CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS $$" ++ body ++ "$$"
    let ast ← expectOk body (Advanced.parse sql)
    let restored ← expectOk body (Advanced.parse (Advanced.renderPostgres ast))
    SQLean.Tests.assert (restored == ast) body
    let .routine r := ast | throw (IO.userError body)
    SQLean.Tests.assert ((RoutineContract.check .basicV37 catalog r).isOk == accepted) body

end SQLean.Tests
