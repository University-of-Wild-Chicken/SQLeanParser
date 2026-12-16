import SQLean.PLpgSQL.DynamicObligation
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import SQLean.RoutineContract.Checker
import SQLean.PLpgSQL.Initial
import Tests.Support

namespace SQLean.Tests
open Advanced PLpgSQL

example (fuel : Nat) (s : Initial.Scope) :
    Initial.firstUse (fuel + 1) s (.handled ds body handlers next) = none := by
  simp [Initial.firstUse]

example (fuel : Nat) (s : Initial.Scope) :
    Initial.firstUse (fuel + 1) s (.branch condition yes no next) = none := by
  simp [Initial.firstUse]

example (fuel : Nat) (s : Initial.Scope) :
    Initial.firstUse (fuel + 1) s (.returnVoid next) = none := by
  simp [Initial.firstUse]

example : Initial.firstUse 3 {} (.perform (.call ["missing"] [.parameter (.numbered 1)]) .done)
    = none := by decide

example : Initial.firstUse 3 {self := some "recurse"}
    (.perform (.call ["recurse"] []) .done) = none := by decide

-- A sequence can only be certified for an EXECUTE site. A cursor
-- consumes a single plan, even when all children return the same type.
example (h : DynamicValid profile ctx locals (.batch first middle last) args rows cols) :
    False := by cases h

example (h : BatchPrefix profile ctx types .returnRows (cmd :: more)) :
    WithContract.readable cmd = true ∧ ∃ cols, ctx.acceptsDynamicSet cols = true ∧
      ∃ uses, WithContract.BodyValid profile ctx.catalog (usingParameters types) [] cmd cols uses := by
  cases h with
  | cons checked _ receiver _ => exact ⟨(receiver rfl).1, _, (receiver rfl).2, _, checked⟩

example (h : DynamicValid profile ctx locals (.runtime expr) args tuples cols) :
    ∃ sql, expr = .literal (.text sql) ∧ emptyDynamicText sql = true ∧ tuples = false ∧ cols = [] := by
  cases h with
  | empty blank _ => exact ⟨_, rfl, blank, rfl, rfl⟩

example (h : DynamicValid profile ctx locals (.runtime (.column qualifier name schema)) args tuples cols) :
    False := by cases h

example : emptyDynamicText "/* outer /* nested */ */ -- done" = true := by decide
example : emptyDynamicText "-- done\n SELECT 1" = false := by decide

example (h : (directFallthrough body).isSome) : alwaysReturns body = false :=
  FallsThrough.noReturn ((directFallthrough body).get h).down

example : (directFallthrough (.perform (.binary .add (.literal (.int 2147483647))
    (.literal (.int 1))) .done)).isSome = false := by decide

example : needsActiveError [] (.branch (.literal (.bool false)) (.rethrow .done) .done .done) =
    false := by decide

example : localBuiltin? ["array_position"] [.known ⟨.array .int32,true⟩,.known ⟨.int32,false⟩] =
    some ⟨.int32,true⟩ := by decide

example : localBuiltin? ["public","parse_ident"] [.unknown false] = none := by decide

open SelectContract in
example : concreteType (slotDataType (.char [])) = some (.char []) ∧
    concreteType (slotDataType (.bit [])) = some (.bit []) ∧
    concreteType (slotDataType (.array (.char []))) = some (.array (.char [])) ∧
    concreteType (slotDataType (.array (.bit []))) = some (.array (.bit [])) ∧
    concreteType (slotDataType (.array (.char [5]))) = some (.array (.char [5])) := by decide

example (h : DynamicDestination ctx locals (.into strict targets) false cols after) : False := by cases h

example : FallsThrough (.forExecute none ["x"] (.runtime e) [] (.returnValue .null .done) .done) := .execDone .done

namespace DynamicFrameTests
open DynamicObligation SelectContract

/-- Exercise the premise side of the substitution theorem. All five calls
use a real parsed invocation and a checked command or descriptor. -/
private def sample {r : Routine} (schema : String) (frame : Frame r) :
    Option (PLift (frame.Residual schema)) :=
  match frame with
  | .direct d => do
    match supplied : CommandBinding.decode schema with
    | some ⟨some text,true⟩ =>
      match parsed : CommandBinding.template text with
      | some (.template cmd) =>
        let q ← (WithContract.analyze 1024 .basicV37 (d.hole.inner d.context).catalog [] [] cmd).toOption
        if uses : q.uses = [] then
          have typed : DynamicValid .basicV37 (d.hole.inner d.context) d.context.entryLocals
              (.template cmd) [] (WithContract.readable cmd) q.output :=
            .template .nil q.valid (by simp [uses])
          return ⟨⟨text,true,_,_,_,supplied,parsed,typed⟩⟩
        none
      | _ => none
    | _ => none
  | .capture _ => do
    match supplied : CommandBinding.decode schema with
    | some ⟨some text,true⟩ =>
      match parsed : CommandBinding.template text with
      | some (.template (.query query)) =>
        let q ← (WithContract.analyze 1024 .basicV37 [] [] [] (.query query)).toOption
        if unused : q.uses = [] then
          if serial : CommandBinding.serializable q.output = true then
            return ⟨⟨text,true,query,q.output,supplied,parsed,unused ▸ q.valid,serial⟩⟩
        none
      | _ => none
    | _ => none
  | .stock .. => do
    match supplied : CommandBinding.decode schema with
    | some ⟨some text,true⟩ =>
      if safe : CommandBinding.stockInput text = some () then
        return ⟨⟨text,supplied,safe⟩⟩
      none
    | _ => none
  | .prepare plan _ => do
    match supplied : SessionCommand.inputs? schema with
    | some input =>
      match found : SessionCommand.extract r input with
      | some ⟨d,executes,explains⟩ =>
        match body : d.body with
        | .query q =>
          if h : d.name = plan.name ∧ executes = plan.executes ∧ explains = plan.explains ∧
              d.types = [] ∧ plan.explains = false then
            let definition ← (PreparedContract.checkDefinition .basicV37 [] d 1024).toOption
            return ⟨⟨⟨input,supplied,d,h.1,by rw [found,h.2.1,h.2.2.1],q,body,definition.val,
              definition.property,fun _ => h.2.2.2.1,by simp [h.2.2.2.2]⟩⟩⟩
          none
        | _ => none
      | _ => none
    | _ => none
  | .view ⟨name,aliases⟩ .typeName _ => do
    match resolved : SessionCommand.view? r schema with
    | some (v,.typeName) =>
      let created ← (ViewDefinitionContract.check .basicV37 []
        (ViewDefinitionContract.defaultNamespace [] [] "pg_temp") {} v 1024).toOption
      if h : name = v.name ∧ aliases = v.aliases ∧ created.id = ("pg_temp",v.name) ∧
          created.replaced = false ∧ SessionCommand.readable .typeName
          (ViewContract.viewColumns v.aliases created.output) = true then
        return ⟨⟨⟨v,.typeName,by rw [h.1,h.2.1],rfl,resolved,created,h.2.2.1,h.2.2.2.1,h.2.2.2.2,
          by intro _ e; cases e⟩⟩⟩
      none
    | _ => none
  | .view .. => none

private def bind? (source text : String) : Option Unit := do
  let stmt ← (Advanced.parse source).toOption
  let cert ← DynamicObligation.certify? source stmt
  let schema := (Lean.Json.mkObj [("tables",.arr #[]),("plpgsqlCommandText",.str text),
    ("plpgsqlInitialCatalog",.bool true)]).compress
  let ⟨ready⟩ ← sample schema cert.frame
  have _bound : Nonempty (cert.frame.Target schema) := cert.frame.instantiate ready
  return ()

def exercise : IO Unit := do
  let start := "CREATE FUNCTION pg_temp.dynamic_helper(q text) RETURNS "
  let protect := fun action => start ++ "text LANGUAGE plpgsql AS $$BEGIN " ++ action ++
    " RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END$$"
  for source in [
      protect "EXECUTE q;",
      protect "EXECUTE q; EXECUTE 'DROP EVENT TRIGGER probe';",
      protect "EXECUTE 'PREPARE probe AS ' || q; DEALLOCATE probe;",
      start ++ "jsonb LANGUAGE plpgsql AS $$ DECLARE item record; acc jsonb := '[]'; BEGIN " ++
        "FOR item IN EXECUTE q LOOP acc := acc || jsonb_build_array(to_jsonb(item)); END LOOP; " ++
        "RETURN jsonb_build_object('sqlstate','00000','rows',acc); EXCEPTION WHEN OTHERS THEN " ++
        "RETURN jsonb_build_object('sqlstate',SQLSTATE,'rows',NULL); END$$",
      start ++ "text LANGUAGE plpgsql AS $$ DECLARE t text; BEGIN EXECUTE 'CREATE TEMP VIEW probe(r) AS ' || q; " ++
        "SELECT atttypid::regtype::text INTO STRICT t FROM pg_attribute WHERE " ++
        "attrelid='pg_temp.probe'::regclass AND attnum=1; DROP VIEW probe; " ++
        "RETURN '00000|' || t; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END$$"] do
    SQLean.Tests.assert (bind? source "SELECT 3 AS a").isSome source
    SQLean.Tests.assert (bind? source "SELECT missing").isNone source

end DynamicFrameTests

def plDynamicTests : IO Unit := do
  DynamicFrameTests.exercise
  for (body, accepted) in [
      ("DECLARE v int; BEGIN EXECUTE 'SELECT $1 + 2' USING 3 INTO STRICT v; RETURN v; END", true),
      ("DECLARE v int; BEGIN EXECUTE 'SELECT v' INTO v; RETURN v; END", false),
      ("DECLARE v int; BEGIN EXECUTE 'SELECT $2' USING 1 INTO v; RETURN v; END", false),
      ("DECLARE v int; BEGIN FOR v IN EXECUTE 'SELECT 1' LOOP RETURN v; END LOOP; RETURN 0; END", true),
      ("DECLARE v int; BEGIN FOR v IN EXECUTE 'SELECT 1' LOOP RETURN v; END LOOP; END", false),
      ("BEGIN EXECUTE '/* nested /* comment */ */ ; -- done'; RETURN 0; END", true),
      ("BEGIN EXECUTE '/* never closed'; RETURN 0; END", false),
      ("BEGIN EXECUTE NULL; RETURN 0; END", false),
      ("DECLARE cmd text := 'SELECT 1'; BEGIN EXECUTE cmd; RETURN 0; END", false)] do
    let sql := "CREATE FUNCTION f() RETURNS integer LANGUAGE plpgsql AS $$" ++ body ++ "$$"
    let ast ← expectOk body (Advanced.parse sql)
    SQLean.Tests.assert ((← expectOk body (Advanced.parse (Advanced.renderPostgres ast))) == ast) body
    let .routine r := ast | throw (IO.userError body)
    SQLean.Tests.assert ((RoutineContract.check .basicV37 [] r).isOk == accepted) body

end SQLean.Tests
