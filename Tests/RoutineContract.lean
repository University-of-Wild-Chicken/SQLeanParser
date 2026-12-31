import SQLean.RoutineContract.CompositeArguments
import SQLean.RoutineContract.SQLFilteredRows
import SQLean.RoutineContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced RoutineContract

example : fieldAssignment? .int64 .int32 = some true := by decide
example : fieldAssignment? .bool .int32 = some false := by decide
example : fieldAssignment? (.array .int32) (.array .text) = some true := by decide
example : fieldAssignment? .int32 (.array .text) = some false := by decide
example : fieldAssignment? (.catalogAtom .anonymousRecord) .int32 = none := by decide

example (c : CompositeArguments.Projection stock catalog routine) :
    SelectContract.ExprValidCore SelectContract.NoSubqueries [] []
      (CompositeArguments.fieldScope c.inputs) c.lowered c.type [] := c.typed

example (c : SQLFilteredRows.DirectProjection catalog routine) :
    bodyAccessSupported routine = true ∧
    CompositeArguments.projection? routine.body = some c.projected.original ∧
    SQLFilteredRows.directField c.projected.original = true :=
  ⟨c.access, c.projected.syntaxWitness, c.field⟩

example (c : SQLFilteredRows.DirectProjection catalog routine) :
    fieldAssignment? (SelectContract.projectedType c.projected.type).base c.projected.target =
      some c.projected.accepted := c.projected.coercion

example : SQLFilteredRows.directField (.column (some "t") "q2" none) = true := by decide
example : SQLFilteredRows.directField (.fieldSelect (.parameter (.numbered 1)) "q2") = true := by decide
example : SQLFilteredRows.directField (.column none "t" none) = false := by decide

example (h : OversizedApplication p catalog r) :
    ∃ name args, functionReturn? r.body = some ([name],args) ∧ args.length > 100 := by
  cases h with | call shape size _ _ _ => exact ⟨_,_,shape,size⟩

example (h : namedSqlRow? catalog caller r = some fields)
    (ordinary : anonymousSqlRecord r = false)
    (bad : rowAssignment? fields last = some false) :
    bodyOutputFitsAt catalog r caller last = false := namedRowMismatch h ordinary bad

example (c : CompositeArguments.Identity stock catalog routine) :
    c.selected.row = CompositeArguments.resultRow? stock catalog routine.result :=
  c.same.trans c.declared.symm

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
    ∃ params sql uses, PLpgSQL.MergeBinding p ctx locals m params sql ∧
      MutationContract.BodyValidIn p ctx.catalog params [] (.merge sql) [] uses := by
  cases h with
  | merge binding analysis _ => exact ⟨_,_,_,binding,analysis⟩

example (binding : PLpgSQL.MergeBinding p ctx locals m params sql) :
    (params = [] ∧ sql = m ∧ ∃ depth, PLpgSQL.closedMerge ctx locals depth m = true) ∨
    (params = PLpgSQL.queryParams ctx locals ∧ PLpgSQL.exactSlots ctx locals = true ∧
      ∃ inner innerUses src target source join,
        SelectContract.SourceValid p ctx.catalog params [] (PLpgSQL.mergeInnerSource m.source) inner innerUses ∧
        PLpgSQL.boundMergeSource ctx locals inner m.source = .ok src ∧
        PLpgSQL.boundMergeOn ctx locals target source m = .ok join ∧
        PLpgSQL.boundMerge ctx locals target source m src join = .ok sql) := by
  cases binding with
  | closed proof => exact .inl ⟨rfl,rfl,_,proof⟩
  | checked _ slots _ inner bound _ predicate matched =>
    exact .inr ⟨rfl,slots,_,_,_,_,_,_,inner,bound,predicate,matched⟩

example (h : PLpgSQL.ValidProgram p ctx loops locals (.procedureCall cmd next)) :
    ∃ reg inputs r, ctx.registry = some reg ∧ CallContract.Resolved reg cmd inputs r ∧
      PLpgSQL.procedureWriteFailure? locals r cmd = none ∧ PLpgSQL.procedureWrites locals r cmd = true := by
  cases h with
  | procedureCall env _ _ _ resolved _ target writes _ => exact ⟨_,_,_,env,resolved,target,writes⟩

example (ctx : PLpgSQL.Context) (n : Name) {pair : Name × Name}
    (live : pair ∈ (ctx.hideSpecial n).argumentAliases) :
    pair.1 ≠ n ∧ pair.2 ≠ n := by
  simpa using (List.mem_filter.mp live).2

example (proof : PLpgSQL.ScopedJoin profile ctx locals env (.join k l r cond0) sql scope) :
    ∃ l' r' ls rs raw uses, sql = .join k l' r' raw ∧
      PLpgSQL.ScopedJoin profile ctx locals env l l' ls ∧ PLpgSQL.ScopedJoin profile ctx locals env r r' rs ∧
      PLpgSQL.bindJoinCondition ctx locals (ls ++ rs) cond0 = .ok raw ∧
      SelectContract.SourceValid profile ctx.readCatalog (PLpgSQL.queryParams ctx locals) env (some sql) scope uses := by
  cases proof with
  | join left right binding source => exact ⟨_,_,_,_,_,_,rfl,left,right,binding,source⟩

example (proof : PLpgSQL.ScopedBindings profile ctx locals env (c :: cs) final) :
    ∃ cols, c.options.traversal = false ∧ PLpgSQL.ScopedBody profile ctx locals env c.query cols ∧
      SelectContract.ColumnAliasesValid c.columns cols ∧
      PLpgSQL.ScopedBindings profile ctx locals
        (⟨c.name,SelectContract.renameOutput c.columns cols,.ordinary⟩ :: env) cs final := by
  cases proof with
  | cons ordinary body labels tail => exact ⟨_,ordinary,body,labels,tail⟩

example (proof : PLpgSQL.BlockDeclarations p ctx locals seen
    (.typeRef n parts c nn init override :: ds) final remaining) :
    ∃ base inherited explicit,
      PLpgSQL.localTypeRef p ctx locals parts = .ok (base,inherited) ∧
      PLpgSQL.localCollation p (PLpgSQL.slotDataType base) override = .ok explicit := by
  cases proof with
  | typeRef binding resolution _ _ _ => exact ⟨_,_,_,binding,resolution⟩

example (body : PLProgram) :
    PLpgSQL.linearRecordFlow (.branch test body no next) = false := rfl

example (body : PLProgram) :
    PLpgSQL.linearRecordFlow (.loopStmt label test body next) = false := rfl

example (h : (PLpgSQL.initialFoundFallthrough cmd).isSome) :
    ¬ PLpgSQL.alwaysReturns cmd = true := by
  have path := (Option.get _ h).down
  simp [path.noReturn]

example (binding : PLpgSQL.RowAssignment ctx n cols next after)
    (extra : PLpgSQL.assignedRow? ctx n cols = none) :
    ∃ dest, ctx.rowResult = some (.named dest) ∧
      PLpgSQL.rowResultAccepts (.named dest) cols = true ∧
      PLpgSQL.positionalTail n ctx.rowSet next = true ∧
      after = ctx.withMutableRow n true cols := by
  cases binding with
  | ordinary bound => simp [extra] at bound
  | positional _ _ _ descriptor _ fits tail => exact ⟨_,descriptor,fits,tail,rfl⟩

example {ctx : PLpgSQL.Context} (dyn : ctx.mutableRows.lookup n = some true)
    (old : ctx.records.lookup n = some before) (known : before ≠ [])
    (change : (before == PLpgSQL.nullableFields cols) = false)
    (bound : PLpgSQL.assignedRow? ctx n cols = some after) : ctx.linearRecords = true := by
  cases flow : ctx.linearRecords with
  | true => rfl
  | false =>
    simp [PLpgSQL.assignedRow?, flow, dyn, old, known, change, Option.bind_eq_some_iff, guard] at bound

private def inheritedType : PLpgSQL.Context :=
  {catalog := [{
    name := "samples"
    schema := some "public"
    exposeUnqualified := true
    columns := [{name := "v", type := ⟨.text, []⟩, nullable := some false}]
    columnCollations := [("v",.c)]}]}

example : (match PLpgSQL.localTypeRef .basicV37 inheritedType [] ["samples","v"] with
    | .ok (.text,some entry) => entry.id == .c
    | _ => false) = true := by decide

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
