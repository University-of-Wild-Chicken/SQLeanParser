import SQLean.RoutineContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced RoutineContract

example {r : Routine} {catalog} (void : r.result = .procedure) (noOutputs : outputArgs r = []) :
    BodyValid .basicV37 catalog r (.atomic [] none) :=
  .atomicQuery .nil (by simp [bodyOutputFits, noOutputs, queryResult, void])

example {r : Routine} {catalog q output uses} (valid : SelectContract.QueryValid .basicV37 catalog (parameters r) [] q output uses)
    (numbered : nativeUses uses) :
    QueriesValid .basicV37 catalog r [.query q] (some output) :=
  .cons (.query valid) numbered .nil

example : PLpgSQL.Reaches (.loopStmt (some "outer") none
    (.loopStmt none none (.transfer false (some "outer") none .done) (.returnVoid .done)) .done) .normal :=
  .leave (.leave .jump rfl (.abrupt (by decide))) rfl (.normal .done)

example : ¬ PLpgSQL.FallsThrough (.loopStmt none none (.returnValue .null .done) .done) := by
  intro path
  have impossible := path.noReturn
  contradiction

example (h : PLpgSQL.ValidProgram profile ctx loops locals (.routineComment comment next)) :
    Nonempty (CatalogObjectContract.Certificate ctx.catalogObjects comment.command) := by
  cases h with
  | routineComment operation _ => exact ⟨operation⟩

example (proof : PLpgSQL.ValidProgram p ctx loops locals (.forEach label first 0 (.parameter (.numbered 1)) body next (second :: rest))) :
    ∃ cols, ctx.arrayElement? locals = some cols ∧ PLpgSQL.RowTargets locals true cols (first :: second :: rest) := by
  cases proof with
  | forEachFields h targets _ _ => exact ⟨_,h,targets⟩

example (h : PLpgSQL.ValidProgram p ctx loops locals (.sqlStatement (.alterTable n changes) .done)) :
    Nonempty (DDLContract.Certificate p ctx.catalog [] (.alterTable n changes)) := by
  cases h with
  | alterTable _ operation => exact ⟨operation⟩

example (h : PLpgSQL.ValidProgram p ctx loops locals (.sqlStatement (.merge m) next)) :
    ∃ uses, MutationContract.BodyValidIn p ctx.catalog [] [] (.merge m) [] uses := by
  cases h with
  | merge _ analysis _ => exact ⟨_,analysis⟩

private def strictRoutine : Routine :=
  {name := "f", schema := none, arguments := [⟨some "x", ⟨.int, []⟩, .input⟩],
   result := .scalar ⟨.int,[]⟩, body := .directReturn (.parameter (.numbered 1)), properties := [.strict true]}

example : nullInputAction? strictRoutine [true] = some .returnNull := by decide
example : nullInputAction? strictRoutine [false] = some .enterBody := by decide
example : nullInputAction? strictRoutine [] = none := by decide
example : nullInputAction? {strictRoutine with result := .setOf ⟨.int,[]⟩} [true] = some .returnEmptySet := by decide
example : nullInputAction? {strictRoutine with properties := [.strict false]} [true] = some .enterBody := by decide

private def strictVariadic : Routine := {strictRoutine with arguments := [⟨none,⟨.array .int,[]⟩,.variadic⟩]}

example : variadicNullAction? strictVariadic [] (.expanded [true]) = some .enterBody := by decide
example : variadicNullAction? strictVariadic [] (.packed true) = some .returnNull := by decide
example : variadicNullAction? strictVariadic [] (.expanded []) = none := by decide

def routineContractTests : IO Nat := do
  SQLean.Tests.assert (SelectContract.tidLiteral "(4294967295, 65535)" &&
    !SelectContract.tidLiteral "(2 ,0)" && !SelectContract.tidLiteral "(2,65536)") "PostgreSQL tid input delimiters and bounds"
  let valid := [
    "CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS $$DECLARE x int; BEGIN WITH d(v) AS (VALUES(2)) SELECT v INTO x FROM d; RETURN x; END$$",
    "CREATE FUNCTION f(x int) RETURNS int LANGUAGE plpgsql AS $$DECLARE y f.x%TYPE := 3; BEGIN RETURN y; END$$",
    "CREATE FUNCTION f(x text) RETURNS text LANGUAGE plpgsql AS $$DECLARE y x%TYPE; BEGIN y:=TRIM(TRAILING FROM x); RETURN y; END$$",
    "CREATE FUNCTION f(n int) RETURNS int LANGUAGE plpgsql AS $$DECLARE y int; BEGIN y := n WHERE n>0; RETURN y; END$$",
    "CREATE FUNCTION f(n int) RETURNS int LANGUAGE plpgsql AS $$BEGIN IF n>3 WHERE n>1 THEN RETURN 2; ELSE RETURN 1; END IF; END$$",
    "CREATE FUNCTION f(a VARIADIC int[]) RETURNS int[] STRICT RETURN a",
    "CREATE FUNCTION f(VARIADIC int[], OUT n int) LANGUAGE plpgsql AS $$BEGIN n:=1; END$$",
    "CREATE FUNCTION f(n int) RETURNS boolean LANGUAGE plpgsql AS $$BEGIN PERFORM n WHERE n > 1; RETURN FOUND; END$$",
    "CREATE FUNCTION f(a int[]) RETURNS int[] LANGUAGE plpgsql AS $$BEGIN a[(SELECT 1)] := 8; RETURN a; END$$",
    "CREATE FUNCTION f() RETURNS int[] LANGUAGE plpgsql AS $$DECLARE a int[]; BEGIN a[1:2] := ARRAY[7,8]; RETURN a; END$$",
    "CREATE FUNCTION f(int) RETURNS int VOLATILE STRICT RETURN $1",
    "CREATE FUNCTION f(int) RETURNS int LANGUAGE 'sql' AS $$SELECT $1$$ IMMUTABLE RETURNS NULL ON NULL INPUT",
    "CREATE FUNCTION f(OUT x int) RETURNS NULL ON NULL INPUT STABLE LANGUAGE plpgsql AS $$BEGIN x:=1; END$$",
    "CREATE FUNCTION f(int) RETURNS int AS $$SELECT $1$$ CALLED ON NULL INPUT LANGUAGE sql",
    "CREATE FUNCTION f(x int) RETURNS bigint RETURN x + 1",
    "CREATE FUNCTION f(x int) RETURNS SETOF int LANGUAGE sql RETURN x",
    "CREATE FUNCTION f(int[]) RETURNS SETOF int LANGUAGE sql AS $$SELECT pg_catalog.unnest($1)$$",
    "CREATE FUNCTION f(x int) RETURNS SETOF bigint LANGUAGE plpgsql AS $$BEGIN RETURN NEXT x; RETURN QUERY SELECT x::bigint WHERE x>0; END$$",
    "CREATE FUNCTION f(int) RETURNS int AS $$SELECT $1 * 2$$ LANGUAGE sql",
    "CREATE OR REPLACE FUNCTION s.f(x int) RETURNS int LANGUAGE sql AS $body$SELECT f.x$body$",
    "CREATE FUNCTION f(x int) RETURNS int LANGUAGE sql BEGIN ATOMIC VALUES (0); RETURN x; END",
    "CREATE FUNCTION f() RETURNS text LANGUAGE sql RETURN NULL",
    "CREATE PROCEDURE p() LANGUAGE sql BEGIN ATOMIC END",
    "CREATE FUNCTION f() RETURNS void LANGUAGE plpgsql AS $$BEGIN RETURN; END$$",
    "CREATE FUNCTION f(x int) RETURNS int LANGUAGE plpgsql AS $$DECLARE x int := 3; BEGIN RETURN f.x + x; END$$",
    "CREATE FUNCTION f(x int) RETURNS int LANGUAGE plpgsql AS $$BEGIN x := 2; RETURN $1; END$$",
    "CREATE FUNCTION f(int) RETURNS int LANGUAGE plpgsql AS $$BEGIN IF $1 > 0 THEN RETURN NULL; ELSE RETURN $1; END IF; END$$",
    "CREATE FUNCTION f(int) RETURNS int LANGUAGE plpgsql AS $$BEGIN LOOP IF $1 = 0 THEN RETURN 3; ELSIF $1 > 0 THEN RETURN 4; ELSE RETURN 9; END IF; END LOOP; END$$",
    "CREATE FUNCTION f(x int) RETURNS int LANGUAGE plpgsql AS $$BEGIN <<run>> WHILE x < 4 LOOP x := x + 1; CONTINUE run WHEN x = 3; EXIT WHEN x = 4; END LOOP run; RETURN x; END$$"]
  for source in valid do
    let stmt ← expectOk "parse routine" ((Advanced.parse source).mapError toString)
    let rebuilt ← expectOk "canonical routine" ((Advanced.parse (Advanced.renderPostgres stmt)).mapError toString)
    SQLean.Tests.assert (stmt == rebuilt) "canonical routine changed the typed body or signature"
    let .routine r := stmt | throw (IO.userError "missing typed routine")
    let _ ← expectOk "routine derivation" ((RoutineContract.check .basicV37 [] r).mapError reprStr)
  for source in ["CREATE FUNCTION f() RETURNS SETOF int LANGUAGE plpgsql AS $$BEGIN RETURN QUERY SELECT 10 INTO made; END$$",
      "CREATE FUNCTION f() RETURNS int IMMUTABLE VOLATILE RETURN NULL",
      "CREATE FUNCTION f() RETURNS int STRICT STRICT RETURN 1",
      "CREATE PROCEDURE p() LANGUAGE sql STABLE BEGIN ATOMIC END",
      "CREATE FUNCTION f() RETURNS int RETURN NULL",
      "CREATE FUNCTION f() RETURNS int LANGUAGE sql AS $$SELECT true + 1; SELECT 1$$",
      "CREATE FUNCTION f() RETURNS int LANGUAGE sql BEGIN ATOMIC END",
      "CREATE FUNCTION f(x int) RETURNS int RETURN $2",
      "CREATE FUNCTION f(x int) RETURNS int LANGUAGE plpgsql AS $$BEGIN IF x > 0 THEN RETURN 1; END IF; END$$",
      "CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS $$BEGIN RETURN; END$$",
      "CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS $$BEGIN <<run>> LOOP LOOP EXIT run; END LOOP; RETURN 1; END LOOP; END$$",
      "CREATE FUNCTION f() RETURNS void LANGUAGE plpgsql AS $$BEGIN CONTINUE; END$$"] do
    let .routine r ← expectOk "parse invalid routine" ((Advanced.parse source).mapError toString)
      | throw (IO.userError "expected typed routine")
    SQLean.Tests.assert (RoutineContract.check .basicV37 [] r).isOk.not "invalid body obtained a certificate"
  let source := "CREATE FUNCTION f(x public.samples.s%TYPE) RETURNS public.samples.s%TYPE LANGUAGE sql RETURN x"
  let stmt ← expectOk "parse column-referenced function" ((Advanced.parse source).mapError toString)
  let restored ← expectOk "render column-referenced function" ((Advanced.parse (Advanced.renderPostgres stmt)).mapError toString)
  SQLean.Tests.assert (stmt == restored) "column reference changed in the canonical function"
  let .routine fn := stmt | throw (IO.userError "expected function")
  let cat : Catalog := [{name := "samples",schema := some "public",columns := [{name := "s", type := ⟨.varchar,[3]⟩}]}]
  let typed ← expectOk "resolve column-referenced signature" ((checkDeclared .basicV37 cat fn).mapError reprStr)
  SQLean.Tests.assert (typed.effective.arguments.map (·.type) == [⟨.varchar,[]⟩] && typed.effective.typeColumns.isEmpty)
    "routine signature retained the table typmod or column reference"
  pure (valid.length + 14)

end SQLean.Tests
