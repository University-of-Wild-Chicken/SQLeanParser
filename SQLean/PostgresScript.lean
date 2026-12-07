import SQLean.StatementContract
import SQLean.PostgresGrammar.Report
import SQLean.PostgresGrammar.ReductionErrors
import SQLean.AdvancedPretty
import SQLean.PostgresScript.AstJson
import SQLean.PostgresScript.PLDefinition

/-! A PostgreSQL raw statement list owns its separators. Semicolons in strings,
nested comments and SQL-standard routine bodies remain inside their statements. -/
namespace SQLean.PostgresScript
open PostgresGrammar

structure Span where
  startByte : Nat
  endByte : Nat
  deriving Repr, BEq, DecidableEq

def Span.text? (span : Span) (source : String) : Option String := do
  guard (span.startByte < span.endByte && span.endByte ≤ source.utf8ByteSize)
  String.fromUTF8? (source.toUTF8.extract span.startByte span.endByte)

private def leaves : GrammarTree → List PostgresGrammar.Token
  | .terminal tok => [tok]
  | .rule _ children => children.flatMap leaves

private def span? (tree : GrammarTree) : Option Span := do
  let ts := leaves tree
  return ⟨(← ts.head?).startOffset,(← ts.getLast?).endOffset⟩

/-- Only descend through the outer stmtmulti. A toplevel_stmt with no terminals
is the pinned grammar's empty statement and contributes no AST. -/
private def outerStatements (grammar : Grammar) (multi top : Nat) : GrammarTree → List (Span × GrammarTree)
  | .terminal _ => []
  | .rule rule children =>
    match grammar.productions[rule]? with
    | none => []
    | some production =>
      if production.lhs == top then ((span? (.rule rule children)).map (fun span => (span,.rule rule children))).toList
      else if production.lhs == multi then children.flatMap (outerStatements grammar multi top)
      else []

private def statementTrees (tree : GrammarTree) : List (Span × GrammarTree) :=
  let symbol (name : String) := ((Generated.nonterminals.find? (·.1 == name)).map Prod.snd).getD 0
  outerStatements Generated.grammar (symbol "stmtmulti") (symbol "toplevel_stmt") tree

def statementSpans (tree : GrammarTree) : List Span := (statementTrees tree).map Prod.fst

structure Item (source : String) where
  span : Span
  text : String
  extracted : span.text? source = some text
  ast : Advanced.Statement
  parsed : Advanced.parse text = .ok ast

structure Parsed (source : String) where
  grammar : ModeParsed .default source
  statements : List (Item source)
  complete : statements.map Item.span = statementSpans grammar.fragmentTree

structure Rejection where
  span : Span
  sqlstate : String
  production : Option Nat
  message : String
  deriving Repr

inductive Error where
  | action (failure : Rejection)
  | grammar (error : ParseFailure)
  | span (location : Span)
  | typed (location : Span) (error : ParseError)
  deriving Repr

private def encodingAction? (pieces : List SourcePiece) (tree : GrammarTree) : Option ReductionErrors.Failure := do
  let ⟨failure,_⟩ ← ReductionErrors.certified pieces tree
  guard (failure.reason == .jsonEncoding)
  return failure

/-- SQL/JSON rejects unknown encodings during the raw grammar action, before any
column, relation, function or type lookup. The lexical keyword is required by
the 2285 reduction; the derivation distinguishes it from comments and literals. -/
def jsonEncodingRejection? (source : String) : Option ReductionErrors.Failure := do
  guard (source.toLower.contains "encoding")
  let parsed ← (PostgresGrammar.parse source).toOption
  encodingAction? parsed.lexical.pieces parsed.grammatical.tree

private def typedAction (stmt : Advanced.Statement) : Option String :=
  match stmt with
  | .createAssertion a => some (AssertionContract.action a).sqlstate
  | .guc c => GucContract.actionError c
  | s => StatementContract.rawDefinitionError s

private def items (source : String) (pieces : List SourcePiece) (earlier : Option Rejection) :
    (roots : List (Span × GrammarTree)) →
    Except Error {xs : List (Item source) // xs.map Item.span = roots.map Prod.fst}
  | [] => .ok ⟨[],rfl⟩
  | (span,tree) :: rest => do
    match extracted : span.text? source with
    | none => throw (.span span)
    | some text =>
      match parsed : Advanced.parse text with
      | .error e =>
        if let some reason := earlier then throw (.action reason)
        if let some ⟨failure,_⟩ := ReductionErrors.certified pieces tree then
          throw (.action ⟨span,failure.reason.sqlstate,some failure.production,failure.reason.description⟩)
        throw (.typed span e)
      | .ok ast =>
        -- Preserve the typed AST while a complete representation is available.
        -- If a later statement prevents that, PG reports the first raw error.
        let encoding := if text.toLower.contains "encoding" then encodingAction? pieces tree else none
        let prior := earlier <|> encoding.map (fun f => ⟨span,f.reason.sqlstate,some f.production,f.reason.description⟩) <|>
          (typedAction ast).map (fun code => ⟨span,code,none,"PostgreSQL rejects an earlier statement while reducing the grammar"⟩)
        let tail ← items source pieces prior rest
        return ⟨⟨span,text,extracted,ast,parsed⟩ :: tail.val,by simp [tail.property]⟩

def parse (source : String) (grammarFuel := 1000000) : Except Error (Parsed source) := do
  let grammar ← (parseMode .default source grammarFuel).mapError Error.grammar
  let statements ← items source grammar.lexical.pieces none (statementTrees grammar.fragmentTree)
  return ⟨grammar,statements.val,statements.property⟩

/-- Raw action errors precede statement analysis, including when a typed AST
exists for the rejected form. The source and AST both come from this item. -/
def Item.rawCheck {source : String} (item : Item source) : Except ParseFailure (Option String) := do
  let parsed ← PostgresGrammar.parse item.text
  let reduction := (ReductionErrors.first parsed.lexical.pieces parsed.grammatical.tree).map (·.reason.sqlstate)
  return reduction <|> typedAction item.ast

abbrev quotedBody? := PostgresGrammar.quotedRoutineLiteral?

def rawPolymorphicBody (r : Advanced.Routine) : Bool :=
  (r.body matches .quoted _ | .quotedCommands _) &&
  (RoutineContract.inputArgs r).any fun a => (RoutineContract.polyType? a.type).isSome

/-- PostgreSQL fmgr_sql_validator parses a quoted body with polymorphic inputs
before concrete parameter OIDs are known. These witnesses address the body of
an already-resolved signature under enabled check_function_bodies. -/
structure DeferredBody (declaration : String) (r : Advanced.Routine) where
  outer : Advanced.parse declaration = .ok (.routine r)
  polymorphic : rawPolymorphicBody r = true
  text : String
  extracted : quotedBody? declaration = some text
  body : Parsed text
  actions : body.statements.all (fun i => (typedAction i.ast).isNone) = true
  reductions : ReductionErrors.first body.grammar.lexical.pieces body.grammar.fragmentTree = none

def checkDeferredBody (declaration : String) (r : Advanced.Routine)
    (outer : Advanced.parse declaration = .ok (.routine r)) : Option (DeferredBody declaration r) := do
  if poly : rawPolymorphicBody r = true then
    match h : quotedBody? declaration with
    | none => none
    | some text =>
      let parsed ← (parse text).toOption
      if acts : parsed.statements.all (fun i => (typedAction i.ast).isNone) = true then
        if reductions : ReductionErrors.first parsed.grammar.lexical.pieces parsed.grammar.fragmentTree = none then
          return ⟨outer,poly,text,h,parsed,acts,reductions⟩
        else none
      else none
  else none

/-- transformStmt wraps these raw utility nodes without analyzing their
operands during SQL function creation. Their execution needs a later catalog. -/
def definitionCommand : Advanced.Statement → Option (Option Advanced.WithBody)
  | .query q => some (some (.query q))
  | .insert c => some (some (.insert c))
  | .update c => some (some (.update c))
  | .delete c => some (some (.delete c))
  | .view _ | .catalogObject _ | .commentOn _ | .objectPrivileges _ | .extendedPrivileges _
  | .createSchema _ | .schemaElements .. | .createTable _ | .alterTable .. | .dropTable ..
  | .createIndex _ | .indexDefinition _ | .objectRemoval _ | .routineRemoval _
  | .routine _ | .quotedRoutine .. | .routineDeclaration _ | .doBlock _ | .doOptions _
  | .enumDDL _ | .typeDefinition _ | .sequenceDDL _ | .guc _ | .utility _ => some none
  | _ => none

def definitionProjection (r : Advanced.RoutineDeclaration) (commands : List Advanced.Statement) :
    Option Advanced.Routine := do
  guard (!r.isWindow && r.clauses.all (fun | .transforms _ => false | _ => true))
  let analyzed ← commands.mapM definitionCommand
  let lastReturnsRows := analyzed.getLast?.join.isSome
  guard (lastReturnsRows || ((r.result == .voidFunction || r.result == .procedure) &&
    r.arguments.all (fun a => a.mode == .input)))
  return {
    name := r.name, schema := r.schema, arguments := r.arguments, result := r.result,
    body := .quoted (analyzed.filterMap id), replace := r.replace, properties := r.properties,
    typeColumns := r.typeColumns, writtenTypes := r.writtenTypes, defaults := r.defaults}

/-- Definition-time analysis is indexed by the actual parsed routine, its
decoded stored text and its creation-time catalog. Utility effects are deferred. -/
structure QuotedDefinition (declaration : String) (d : Advanced.RoutineDeclaration)
    (commands : List Advanced.Statement) (ctx : StatementContract.Context) where
  parsed : Advanced.parse declaration = .ok (.quotedRoutine d commands)
  text : String
  extracted : quotedBody? declaration = some text
  body : Parsed text
  actions : body.statements.all (fun i => (typedAction i.ast).isNone) = true
  reductions : ReductionErrors.first body.grammar.lexical.pieces body.grammar.fragmentTree = none
  analyzed : Advanced.Routine
  projection : definitionProjection d commands = some analyzed
  concrete : (RoutineContract.inputArgs analyzed).all (fun a => (RoutineContract.polyType? a.type).isNone) = true
  checked : RoutineContract.DeclaredCertificate ctx.profile ctx.catalog analyzed ctx.plCaller

def checkQuotedDefinition (declaration : String) (d : Advanced.RoutineDeclaration)
    (commands : List Advanced.Statement) (ctx : StatementContract.Context) (fuel : Nat)
    (outer : Advanced.parse declaration = .ok (.quotedRoutine d commands)) :
    Option (QuotedDefinition declaration d commands ctx) := do
  match extracted : quotedBody? declaration, projection : definitionProjection d commands with
  | some source, some analyzed =>
    let body ← (parse source).toOption
    if actions : body.statements.all (fun i => (typedAction i.ast).isNone) = true then
      if reductions : ReductionErrors.first body.grammar.lexical.pieces body.grammar.fragmentTree = none then
        if concrete : (RoutineContract.inputArgs analyzed).all (fun a => (RoutineContract.polyType? a.type).isNone) = true then
          let check ← (RoutineContract.checkDeclared ctx.profile ctx.catalog analyzed fuel ctx.plCaller).toOption
          return ⟨outer,source,extracted,body,actions,reductions,analyzed,projection,concrete,check⟩
    none
  | _, _ => none

abbrev ValidStoredBody (declaration : String) (d : Advanced.RoutineDeclaration) (commands : List Advanced.Statement)
    (ctx : StatementContract.Context) (stored : String) : Prop :=
  ∃ witness : QuotedDefinition declaration d commands ctx, witness.text = stored

def registerQuoted (declaration : String) (d : Advanced.RoutineDeclaration) (commands : List Advanced.Statement)
    (ctx : StatementContract.Context) (fuel : Nat) (outer : Advanced.parse declaration = .ok (.quotedRoutine d commands)) :
    Except SelectContract.Failure (LanguageRoutineContract.Registered ctx.languageRoutines d
      (ValidStoredBody declaration d commands ctx)) :=
  LanguageRoutineContract.checkWithBody ctx.languageRoutines d ctx.parameters fuel
    (ValidStoredBody declaration d commands ctx) fun stored => do
      let checked ← checkQuotedDefinition declaration d commands ctx fuel outer
      if same : checked.text = stored then return ⟨⟨checked,same⟩⟩
      none

def registeredRow? (declaration : String) (ctx : StatementContract.Context) (fuel : Nat) :
    Option (Except SelectContract.Failure LanguageRoutineContract.ProcRow) :=
  match parsed : Advanced.parse declaration with
  | .ok (.quotedRoutine d cs) => some ((registerQuoted declaration d cs ctx fuel parsed).map (·.certificate.row))
  | .ok (.routine r) => if PLDefinition.plRegistrationApplies ctx.languageRoutines r then
      some ((PLDefinition.registerPL declaration r ctx.languageRoutines ctx.parameters fuel parsed).map (·.registration.certificate.row)) else none
  | _ => none

inductive ItemEvidence {source : String} (ctx : StatementContract.Context) (item : Item source) where
  | statement (witness : StatementContract.Evidence ctx item.ast)
  | plDefinition (shape : item.ast = .routine r) (witness : PLDefinition.RegisteredPL item.text r ctx.languageRoutines)
  | registered (shape : item.ast = .quotedRoutine d cs)
      (witness : LanguageRoutineContract.Registered ctx.languageRoutines d (ValidStoredBody item.text d cs ctx))

private def checkItem {source : String} (ctx : StatementContract.Context) (item : Item source) (fuel : Nat) :
    Except SelectContract.Failure (ItemEvidence ctx item) := do
  match shape : item.ast with
  | .quotedRoutine d cs =>
    return .registered shape (← registerQuoted item.text d cs ctx fuel (item.parsed.trans (congrArg Except.ok shape)))
  | .routine r =>
    if PLDefinition.plRegistrationApplies ctx.languageRoutines r then
      return .plDefinition shape (← PLDefinition.registerPL item.text r ctx.languageRoutines ctx.parameters fuel (item.parsed.trans (congrArg Except.ok shape)))
    return .statement (← StatementContract.check ctx item.ast fuel)
  | _ => return .statement (← StatementContract.check ctx item.ast fuel)

/-- Each context describes what is visible before its corresponding statement.
Statement evidence includes the successor state where its contract defines one.
This judgment does not infer intervening catalog, privilege or session changes. -/
inductive Checked {source : String} : List (Item source) → List StatementContract.Context → Type where
  | nil : Checked [] []
  | cons (raw : Item.rawCheck item = .ok none) (head : ItemEvidence ctx item) (tail : Checked rest contexts) :
      Checked (item :: rest) (ctx :: contexts)

inductive CheckError where
  | contextCount
  | statement (span : Span) (diagnostic : SelectContract.Failure)
  deriving Repr

def certify {source : String} (fuel : Nat) : (xs : List (Item source)) → (contexts : List StatementContract.Context) →
    Except CheckError (Checked xs contexts)
  | [], [] => .ok .nil
  | item :: rest, ctx :: contexts => do
    match action : item.rawCheck with
    | .error _ => throw (.statement item.span (.inconclusive ⟨"grammar.statement",
        "The independent raw check could not establish a statement derivation"⟩))
    | .ok (some state) => throw (.statement item.span (SelectContract.invalid ("postgresql." ++ state)
        "PostgreSQL rejects this statement during raw parsing"))
    | .ok none =>
      let head ← (checkItem ctx item fuel).mapError (.statement item.span)
      return .cons action head (← certify fuel rest contexts)
  | _, _ => .error .contextCount

def Parsed.check {source : String} (p : Parsed source) (contexts : List StatementContract.Context) (fuel := 1024) :=
  certify fuel p.statements contexts

def Item.definitionAt? {source : String} (item : Item source) (ctx : StatementContract.Context) (fuel : Nat) :
    Option Lean.Json := do
  match shape : item.ast with
  | .quotedRoutine r cmds =>
    let e ← checkQuotedDefinition item.text r cmds ctx fuel (item.parsed.trans (congrArg Except.ok shape))
    return Lean.Json.mkObj [("language","sql"),("stage","definition-analysis"),
      ("requiresCheckFunctionBodies",true),("statementCount",Lean.toJson e.body.statements.length),
      ("deferredUtilityCount",Lean.toJson (cmds.countP (fun c => (definitionCommand c).any Option.isNone))),
      ("evidence","raw-actions-and-analyzed-routine-result"),("utilityEffects","at-invocation")]
  | _ => none

private def validatorFields {source : String} (item : Item source) : List (String × Lean.Json) := Id.run do
  match shape : item.ast with
  | .routine r =>
    let some evidence := checkDeferredBody item.text r (item.parsed.trans (congrArg Except.ok shape)) | return []
    return [("definitionBody",Lean.Json.mkObj [
    ("language","sql"),("stage","polymorphic-raw-body"),("requiresCheckFunctionBodies",true),
    ("statementCount",Lean.toJson evidence.body.statements.length),
    ("evidence","typed-grammar-and-reduction-checks"),("typeAnalysis","at-invocation")])]
  | _ => return []

def Item.toJson {source : String} (item : Item source) (validatorsEnabled := true) : Lean.Json :=
  Lean.Json.mkObj ([("startByte",Lean.toJson item.span.startByte),("endByte",Lean.toJson item.span.endByte),
    ("source",Lean.toJson item.text),("canonical",Lean.toJson (Advanced.renderPostgres item.ast)),
    ("ast",Lean.toJson item.ast)] ++ (if validatorsEnabled then validatorFields item else []))

private def envelope (fields : List (String × Lean.Json)) :=
  Lean.Json.mkObj ([("parseMode",Lean.toJson "default"),("profile",Lean.toJson "postgresql-16.15-typed-script")] ++ fields)

def errorReport : Error → Lean.Json × UInt32
  | .action rejected =>
    (envelope [("status","grammar-rejected"),("evidence","postgresql-raw-action"),
      ("diagnostic",Lean.Json.mkObj [("code",Lean.toJson ("postgresql." ++ rejected.sqlstate)),
        ("message",Lean.toJson rejected.message),("productionId",Lean.toJson rejected.production),
        ("startByte",Lean.toJson rejected.span.startByte),("endByte",Lean.toJson rejected.span.endByte)])],1)
  | .grammar (.lexical e) => (envelope [("status","grammar-rejected"),("failureStage","lexer"),
      ("diagnostic",Lean.toJson (reprStr e))],1)
  | .grammar (.grammatical (.syntax state tok)) => (envelope [("status","grammar-rejected"),
      ("failureStage","context-free"),("diagnostic",Lean.toJson (reprStr (Failure.syntax state tok)))],1)
  | .grammar reason => (envelope [("status","inconclusive"),("diagnostic",Lean.toJson (reprStr reason))],4)
  | e => (envelope [("status","typed-unavailable"),("diagnostic",Lean.toJson (reprStr e))],3)

def report (source : String) (grammarFuel := 1000000) : Lean.Json × UInt32 :=
  match parse source grammarFuel with
  | .ok p => (envelope [("status","typed"),("staticValidity","not-checked"),
      ("statements",Lean.toJson (p.statements.map (fun item => item.toJson)))],0)
  | .error e => errorReport e

/-- Report each check against its supplied statement-entry snapshot. A caller may
supply the same snapshot for independent observations. No catalog transition is
assumed between those observations. -/
def Parsed.reportWith {m : Type → Type} [Monad m] {source : String} (p : Parsed source)
    (perStatement : Bool) (checkItem : Nat → Item source → m Lean.Json)
    (definitionAt : Nat → Item source → m (Option Lean.Json) := fun _ _ => pure none)
    (validatorsEnabled : Nat → Bool := fun _ => true) : m Lean.Json := do
  let statements ← p.statements.zipIdx.mapM fun (item,i) => do
    let entry := (item.toJson (validatorsEnabled i)).setObjVal! "static" (← checkItem i item)
    return (← definitionAt i item).map (entry.setObjVal! "definitionBody") |>.getD entry
  return envelope [("status","typed"),("staticValidity","per-statement"),
    ("contextMode",Lean.toJson (if perStatement then "per-statement" else "shared-snapshot")),
    ("statements",Lean.toJson statements)]

end SQLean.PostgresScript
