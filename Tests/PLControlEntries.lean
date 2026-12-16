import SQLean.AdvancedPretty
import SQLean.StatementContract
import Tests.Support

namespace SQLean.Tests
open Advanced PLpgSQL

example (ordinary : ∀ s, expr ≠ Advanced.Expr.literal (.text s)) :
    conditionFits false expr type = SelectContract.acceptsBase .bool type := by
  cases expr <;> simp [conditionFits]

example : conditionFits false (.literal (.text raw)) (some ⟨.text, false⟩) =
    SelectContract.LiteralInput.boolean raw := by
  change (false || false || SelectContract.LiteralInput.boolean raw) = _
  simp

example : conditionFits false (.cast (.literal (.text "t")) ⟨.text, []⟩)
    (some ⟨.text, false⟩) = false := by decide

example (assigned : valueAssignable expr type .bool = true) :
    conditionFits true expr type = true := by simp [conditionFits, assigned]

example : conditionFits true (.literal (.int 1)) (some ⟨.int32, false⟩) = true := by decide
example : conditionFits false (.literal (.int 1)) (some ⟨.int32, false⟩) = false := by decide

example : scalarBinding {} (.parameter (.numbered 1)) initialLocals = .error .missingParameter := by
  simp [scalarBinding, imageComparison, bindExpr, Context.special, initialLocals]
  <;> rfl

example : scalarSQL {} (.parameter (.numbered 1)) [⟨"$1", ⟨.int32, false⟩, false, none⟩] =
    some (.column none "$1") := by
  simp [scalarSQL, scalarBinding, imageComparison, bindExpr, Context.special]
  <;> rfl

example : Reaches (.caseStmt (some .null) (.whenArm [.null] (.returnVoid .done) .missing) .done) .raised :=
  .caseMiss rfl

example : ¬ FallsThrough (.caseStmt (some .null) (.whenArm [.null] (.returnVoid .done) .missing) .done) := by
  intro path
  have impossible := path.noReturn
  contradiction

example : FallsThrough (.anonymous (.returnVoid .done) .done) :=
  .anonymous .returnVoid (.normal .done)

example : FallsThrough (.namedBlock "b" [] (.transfer false (some "b") none .done) .done) :=
  .namedBlock .jump (.normal .done)

example : leaveBlock "b" (.jump true (some "b")) = .jump true (some "b") := rfl
example : leaveBlock "b" (.jump false none) = .jump false none := rfl

def plControlEntryTests : IO Unit := do
  let labeled := "DO $$<<b>> DECLARE x int:=1; y int:=b.x+2; BEGIN <<c>> DECLARE x int:=4; BEGIN b.x:=c.x+y; EXIT b; END c; END b;$$"
  let block ← expectOk labeled (Advanced.parse labeled)
  let restored ← expectOk labeled (Advanced.parse (Advanced.renderPostgres block))
  SQLean.Tests.assert (restored == block) "labeled block render and parse"
  let .doBlock tree := block | throw (IO.userError labeled)
  let _ ← expectOk labeled ((PLpgSQL.check .basicV37 1024 tree).mapError reprStr)
  let src := "CREATE PROCEDURE public.bump(INOUT x int) LANGUAGE plpgsql AS $$BEGIN x:=x+1; END$$"
  let .routine proc ← expectOk src (Advanced.parse src) | throw (IO.userError "expected procedure")
  let reg : CallContract.Registry := ⟨["public"],[proc],none⟩
  let body := "DO $$DECLARE n int:=1; BEGIN CASE n WHEN 1,2 THEN CALL bump(n); ELSE END CASE; " ++
    "DO 'BEGIN RETURN; END'; COMMIT AND CHAIN; ROLLBACK AND NO CHAIN; END$$"
  let stmt ← expectOk body (Advanced.parse body)
  let rebuilt ← expectOk "canonical procedural control" (Advanced.parse (Advanced.renderPostgres stmt))
  SQLean.Tests.assert (stmt == rebuilt) "procedural CASE, nested DO, CALL or transaction termination changed"
  let .doBlock block := stmt | throw (IO.userError "expected DO")
  let _ ← expectOk "non-atomic invocation" ((PLpgSQL.check .basicV37 1024 block [] {registry := some reg}).mapError reprStr)
  match PLpgSQL.check .basicV37 1024 block [] {registry := some reg,atomic := true} with
  | .error (.invalid d) => SQLean.Tests.assert (d.code == "postgresql.2D000") "atomic context diagnostic"
  | _ => throw (IO.userError "atomic COMMIT accepted")
  for s in ["DO $$BEGIN CALL bump(1); END$$","DO $$BEGIN CASE WHEN true,false THEN NULL; END CASE; END$$"] do
    let .doBlock b ← expectOk s (Advanced.parse s) | throw (IO.userError s)
    SQLean.Tests.assert (!(PLpgSQL.check .basicV37 1024 b [] {registry := some reg}).isOk) s

  let compiled := "DO $$#variable_conflict use_column " ++
    "#print_strict_params on DECLARE n int:=1; a ALIAS FOR n; BEGIN a:=4; END$$"
  let .doBlock configured ← expectOk compiled (Advanced.parse compiled) | throw (IO.userError compiled)
  SQLean.Tests.assert (configured.options == [.variableConflict .useColumn,.printStrictParams true]) "compiler options"
  let _ ← expectOk "configured aliases" ((PLpgSQL.check .basicV37 1024 configured).mapError reprStr)
  SQLean.Tests.assert (!(PLpgSQL.check .basicV37 1024 (.block configured .done)).isOk) "options inside a statement sequence"

end SQLean.Tests
