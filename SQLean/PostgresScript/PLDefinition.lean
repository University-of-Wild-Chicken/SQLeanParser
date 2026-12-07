import SQLean.AdvancedParser
import SQLean.PostgresGrammar.ReductionErrors
import SQLean.LanguageRoutineContract.Checker

/-! The PL/pgSQL validator compiles a routine before its first invocation. In a
block of NULL, PERFORM and RETURN statements it checks SQL grammar, and checks
the return form against the function kind. SPI resolves relation names later.
The operands here come from the backend lexer spans in the stored AS string. -/
namespace SQLean.PostgresScript.PLDefinition
open Advanced PostgresGrammar

inductive Op where | skip | perform | returnValue | returnVoid | transaction
  deriving DecidableEq, BEq, Repr

private def literal : Advanced.Expr → Bool
  | .literal _ | .null => true
  | _ => false

private def literalFromTable (q : Advanced.Query) : Bool := Id.run do
  let .select s := q.body | return false
  let [.expression e none] := s.items | return false
  let some f@(.table ..) := s.source | return false
  return literal e && q == {body := .select {items := [.expression e],source := some f}}

def programForm : PLProgram → Option (List Op)
  | .done => some []
  | .transaction _ _ next => (programForm next).map (.transaction :: ·)
  | .skip next => (programForm next).map (.skip :: ·)
  | .perform e next => if literal e then (programForm next).map (.perform :: ·) else none
  | .performRows q next => if literalFromTable q then (programForm next).map (.perform :: ·) else none
  | .returnValue e next => if literal e then (programForm next).map (.returnValue :: ·) else none
  | .returnVoid next => (programForm next).map (.returnVoid :: ·)
  | _ => none

structure Step where
  op : Op
  sql : String

def steps? (stored : String) : Option (List Step) := do
  let scanned ← (PostgresGrammar.lex stored).toOption
  let isSemi (p : SourcePiece) := TypedTokens.kind p "';'"
  let pieces := if scanned.pieces.getLast?.any isSemi then scanned.pieces.dropLast else scanned.pieces
  let first :: rest := pieces | none
  guard (first.token.lexeme.toLower == "begin" && (← rest.getLast?).token.lexeme.toLower == "end")
  let cmds := rest.dropLast
  if cmds.isEmpty then return []
  guard (cmds.getLast?.any isSemi)
  (cmds.splitOnP isSemi).dropLast.mapM fun tokens => do
    let head :: args := tokens | none
    let word := head.token.lexeme.toLower
    if ["commit","rollback"].contains word &&
        [[],["and","chain"],["and","no","chain"]].contains (args.map (·.token.lexeme.toLower)) then return ⟨.transaction,""⟩
    if word == "null" && args.isEmpty then return ⟨.skip,""⟩
    if word == "return" && args.isEmpty then return ⟨.returnVoid,""⟩
    let last ← args.getLast?
    let sql ← String.fromUTF8? (stored.toUTF8.extract head.token.endOffset last.token.endOffset)
    if word == "perform" then return ⟨.perform,"SELECT" ++ sql⟩
    if word == "return" then return ⟨.returnValue,sql⟩
    none

/-- Each nonempty operand has the same raw entry point used by pl_gram.y's
stmt_perform and make_return_stmt actions. A relation catalog is unnecessary. -/
structure RawOperand (mode : RawParseMode) (sql : String) where
  grammar : ModeParsed mode sql
  actions : ReductionErrors.first grammar.lexical.pieces grammar.fragmentTree = none

inductive StepValid (result : RoutineResult) : Step → Prop where
  | transaction : StepValid result ⟨.transaction,""⟩
  | skip : StepValid result ⟨.skip,""⟩
  | perform (raw : RawOperand .default sql) : StepValid result ⟨.perform,sql⟩
  | returnValue (scalar : result = .scalar t) (raw : RawOperand .plpgsqlExpr sql) : StepValid result ⟨.returnValue,sql⟩
  | returnVoid (empty : result = .procedure ∨ result = .voidFunction ∨ ∃ t, result = .setOf t) :
      StepValid result ⟨.returnVoid,""⟩

inductive SequenceValid (result : RoutineResult) : List Step → Prop where
  | nil : SequenceValid result []
  | cons (head : StepValid result s) (tail : SequenceValid result rest) : SequenceValid result (s :: rest)

private def outside := SelectContract.unsupported "plpgsql.definition" "This body requires additional PL/pgSQL compilation rules"
private def invalid (code : String) := SelectContract.invalid ("postgresql." ++ code) "The PL/pgSQL validator rejects this RETURN form"

private def raw (mode : RawParseMode) (sql : String) : Except SelectContract.Failure (RawOperand mode sql) := do
  let parsed ← (parseMode mode sql).mapError (fun _ => outside)
  if h : ReductionErrors.first parsed.lexical.pieces parsed.fragmentTree = none then return ⟨parsed,h⟩
  throw outside

private def checkStep (r : RoutineResult) : (s : Step) → Except SelectContract.Failure (PLift (StepValid r s))
  | ⟨.transaction,text⟩ => if h : text = "" then .ok ⟨h ▸ .transaction⟩ else .error outside
  | ⟨.skip,text⟩ => if h : text = "" then .ok ⟨h ▸ .skip⟩ else .error outside
  | ⟨.perform,text⟩ => do return ⟨.perform (← raw .default text)⟩
  | ⟨.returnValue,text⟩ => do
    match h : r with
    | .scalar _ => return ⟨.returnValue h (← raw .plpgsqlExpr text)⟩
    | .procedure => throw (invalid "42601")
    | .voidFunction | .setOf _ => throw (invalid "42804")
    | _ => throw outside
  | ⟨.returnVoid,text⟩ => do
    if h : text = "" then
      match result : r with
      | .procedure => return ⟨h ▸ .returnVoid (.inl result)⟩
      | .voidFunction => return ⟨h ▸ .returnVoid (.inr (.inl result))⟩
      | .setOf t => return ⟨h ▸ .returnVoid (.inr (.inr ⟨t,result⟩))⟩
      | .scalar _ => throw (invalid "42601")
      | _ => throw outside
    throw outside

def checkSteps (r : RoutineResult) : (steps : List Step) → Except SelectContract.Failure (PLift (SequenceValid r steps))
  | [] => .ok ⟨.nil⟩
  | s :: rest => do return ⟨.cons (← checkStep r s).down (← checkSteps r rest).down⟩

/-- A PL CREATE witness binds both independent readings of the AS literal, the
original declaration and its typed block. Every embedded SQL operand is checked
at the raw entry point used by PostgreSQL's compiler. -/
structure StoredPLDefinition (source : String) (r : Advanced.Routine) (d : Advanced.RoutineDeclaration)
    (stored : String) where
  outer : Advanced.parse source = .ok (.routine r)
  header : Advanced.quotedRoutineHeader? source = some d
  language : d.languages = ["plpgsql"]
  extracted : PostgresGrammar.quotedRoutineLiteral? source = some stored
  block : Advanced.PLProgram
  shape : r.body = .plpgsql block
  parsedBlock : Advanced.PLProgram
  parsed : Advanced.parsePLBlock stored = .ok parsedBlock
  steps : List Step
  operands : steps? stored = some steps
  originalForm : programForm block = some (steps.map (·.op))
  storedForm : programForm parsedBlock = some (steps.map (·.op))
  compiled : SequenceValid d.result steps

private def checkStoredPL (source : String) (r : Advanced.Routine) (d : Advanced.RoutineDeclaration)
    (outer : Advanced.parse source = .ok (.routine r)) (header : Advanced.quotedRoutineHeader? source = some d)
    (stored : String) : Except SelectContract.Failure (Option (PLift (Nonempty (StoredPLDefinition source r d stored)))) := do
  if lang : d.languages = ["plpgsql"] then
    if extracted : PostgresGrammar.quotedRoutineLiteral? source = some stored then
      match shape : r.body, parsed : Advanced.parsePLBlock stored, parts : steps? stored with
      | .plpgsql block, .ok b, some steps =>
        if original : programForm block = some (steps.map (·.op)) then
          if same : programForm b = some (steps.map (·.op)) then
            return some ⟨⟨⟨outer,header,lang,extracted,block,shape,b,parsed,steps,parts,original,same,
                              (← checkSteps d.result steps).down⟩⟩⟩
      | _, _, _ => pure ()
  return none

/-- Only the stock PL validator arm of a registration can provide the body
certificate at creation time. -/
private theorem compiledBody {s : LanguageRoutineContract.State} {l : LanguageRoutineContract.Language}
    (observed : s.checkFunctionBodies = true ∧ l.name = "plpgsql" ∧ l.oid ≠ 12 ∧ l.oid ≠ 13)
    (bound : LanguageRoutineContract.BodyBound s l text file P) :
    s.plpgsqlValidator = some l.validator ∧ l.validator ≠ 0 ∧ P text := by
  obtain ⟨enabled,named,notInternal,notC⟩ := observed
  cases bound with
  | plCompiled _ _ builtin checked => exact ⟨builtin.2.2,builtin.2.1,checked⟩
  | sqlAnalyzed _ _ builtin _ => simp_all
  | deferred disabled _ _ => simp [enabled] at disabled
  | internal id _ _ _ => exact False.elim (notInternal id)
  | objectFile id _ _ _ _ => exact False.elim (notC id)
  | noValidator externalLang _ => exact False.elim (externalLang.2 named)

structure RegisteredPL (source : String) (r : Advanced.Routine) (state : Option LanguageRoutineContract.State) where
  definition : Advanced.RoutineDeclaration
  header : Advanced.quotedRoutineHeader? source = some definition
  registration : LanguageRoutineContract.Registered state definition
    (fun stored => Nonempty (StoredPLDefinition source r definition stored))
  enabled : registration.before.checkFunctionBodies = true
  validator : registration.before.plpgsqlValidator = some registration.certificate.lang.validator
  hasValidator : registration.certificate.lang.validator ≠ 0
  compiled : Nonempty (StoredPLDefinition source r definition registration.certificate.row.source)

def registerPL (source : String) (r : Advanced.Routine) (state : Option LanguageRoutineContract.State) (params : SelectContract.ParameterEnv) (fuel : Nat)
    (outer : Advanced.parse source = .ok (.routine r)) : Except SelectContract.Failure (RegisteredPL source r state) := do
  match header : Advanced.quotedRoutineHeader? source with
  | none => throw (SelectContract.unsupported "plpgsql.definition" "A quoted PL/pgSQL declaration is required")
  | some d =>
    let registered ← LanguageRoutineContract.checkWithValidator state d params fuel
      (fun text => Nonempty (StoredPLDefinition source r d text)) (checkStoredPL source r d outer header)
    let l := registered.certificate.lang
    if observed : registered.before.checkFunctionBodies = true ∧ l.name = "plpgsql" ∧ l.oid ≠ 12 ∧ l.oid ≠ 13 then
      let evidence := compiledBody observed registered.certificate.validated
      return ⟨d,header,registered,observed.1,evidence.1,evidence.2.1,evidence.2.2⟩
    throw outside

def plRegistrationApplies (state : Option LanguageRoutineContract.State) (r : Advanced.Routine) : Bool :=
  state.any (·.checkFunctionBodies) && (r.body matches .plpgsql _)

end SQLean.PostgresScript.PLDefinition
