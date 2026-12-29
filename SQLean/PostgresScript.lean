import SQLean.StatementContract
import SQLean.RoutineContract.SQLDefinition
import SQLean.PostgresGrammar.Report
import SQLean.PostgresGrammar.ReductionErrors
import SQLean.AdvancedPretty
import SQLean.PostgresScript.AstJson
import SQLean.PostgresScript.PLDefinition

/-! A PostgreSQL raw statement list owns its separators. Semicolons in strings,
nested comments and SQL-standard routine bodies remain inside their statements. -/
namespace SQLean.PostgresScript
open PostgresGrammar
open RoutineContract.SQLDefinition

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
  /-- Report the action at this statement's subtree in the script derivation.
  Item.rawCheck independently checks the source in a certificate. -/
  reduction : Option ReductionErrors.Failure

structure Parsed (source : String) where
  grammar : ModeParsed .default source
  statements : List (Item source)
  complete : statements.map Item.span = statementSpans grammar.fragmentTree

/-- The inline handler compiles a parameterless void block, including when
check_function_bodies is off. The evidence refers to the scanner value of
this statement's DO option and to its exact typed program. It makes no
assertion about the success of running that program. -/
structure InlineCompilation {source : String} (item : Item source)
    (state : Option LanguageRoutineContract.State) (stored : String) where
  access : LanguageRoutineContract.InlineAccess state
  block : Advanced.PLProgram
  shape : item.ast = .doBlock block
  extracted : Advanced.inlinePLSource? item.text = some stored
  compiled : PLDefinition.CompiledBlock stored block (PLDefinition.inlineContext state)

def Item.compileInline {source : String} (item : Item source)
    (state : Option LanguageRoutineContract.State) (stored : String) :
    Except SelectContract.Failure (InlineCompilation item state stored) := do
  if extracted : Advanced.inlinePLSource? item.text = some stored then
    match shape : item.ast with
    | .doBlock block =>
      let access ← LanguageRoutineContract.checkPLAccess state
      return ⟨access.down,block,shape,extracted,← PLDefinition.checkBlock stored block
        (PLDefinition.inlineContext state)⟩
    | _ => pure ()
  throw (SelectContract.unsupported "plpgsql.inline_source" "Expected a single PL/pgSQL DO body")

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

/-- All registered raw grammar actions precede catalog and body lookup.
Single-statement callers parse here. Scripts use their existing derivation. -/
def reductionError? (source : String) : Option ReductionErrors.Failure := do
  let parsed ← (PostgresGrammar.parse source).toOption
  ReductionErrors.first parsed.lexical.pieces parsed.grammatical.tree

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
        let reduction := ReductionErrors.first pieces tree
        let prior := earlier <|> reduction.map (fun f => ⟨span,f.reason.sqlstate,some f.production,f.reason.description⟩) <|>
          (typedAction ast).map (fun code => ⟨span,code,none,"PostgreSQL rejects an earlier statement while reducing the grammar"⟩)
        let tail ← items source pieces prior rest
        return ⟨⟨span,text,extracted,ast,parsed,reduction⟩ :: tail.val,by simp [tail.property]⟩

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
  | .mutationTree t => do
    -- The SQL function validator checks ordinary assignments at definition.
    -- A CURRENT OF reference needs a separate cursor environment.
    match t with
    | .update _ _ _ (some (.currentOf _)) _ | .delete _ _ (some (.currentOf _)) _ => none
    | .update .. | .delete .. => return some (← MutationTreeContract.bindingBody t)
    | _ => none
  | .view _ | .catalogObject _ | .commentOn _ | .objectPrivileges _ | .extendedPrivileges _
  | .createSchema _ | .schemaElements .. | .createTable _ | .alterTable .. | .dropTable ..
  | .createIndex _ | .indexDefinition _ | .objectRemoval _ | .routineRemoval _
  | .routine _ | .quotedRoutine .. | .routineDeclaration _ | .doBlock _ | .doOptions _
  | .enumDDL _ | .typeDefinition _ | .sequenceDDL _ | .guc _ | .utility _ => some none
  | _ => none

def definitionProjection (r : Advanced.RoutineDeclaration) (commands : List Advanced.Statement) :
    Option Advanced.Routine := do
  guard (!r.isWindow && r.clauses.all (fun | .transforms _ | .writtenTransforms _ => false | _ => true))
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

/-- Only a quoted SQL body can defer type checking until invocation. Ordinary
signatures must pass statement analysis as well as the grammar/action checks.
The declaration checker has already authorized the attributes, so the body
judgment can omit the LEAKPROOF privilege check. Utilities with no operands
analyzed by transformStmt are kept in the stored program but have no effects
on the result of the declaration-time relational analysis. -/
def sqlAnalysisRoutine (r : Advanced.Routine) : Option Advanced.Routine := do
  guard (safeSettings r)
  if let some row := recordProjection r then return row
  if let some w := arrayWindowProjection r then return w
  let attributes := analysisProperties r
  match r.body with
  | .quoted _ => return {r with properties := attributes}
  | .quotedCommands cmds =>
    let retained := cmds.filter fun
      | .guc _ | .role _ | .privileges _ | .replication _ | .maintenance _
      | .transaction _ | .transactionControl _
      | .createTable _ | .alterTable .. | .dropTable .. | .truncate _ => false
      | _ => true
    if cmds.getLast? != retained.getLast? then
      guard ((r.result == .voidFunction || r.result == .procedure) && (RoutineContract.outputArgs r).isEmpty)
    return {r with properties := attributes, body := .quotedCommands retained}
  | _ => none

inductive SQLValidation (ctx : StatementContract.Context) (r : Advanced.Routine) : Prop where
  | polymorphic (deferred : rawPolymorphicBody r = true) (defaults : polyDefaults r = true) (safe : safeSettings r = true)
      (deducible : RoutineContract.polyResultDeducible r = true) : SQLValidation ctx r
  | concrete (concrete : RoutineContract.hasPolySignature r = false)
      (projection : sqlAnalysisRoutine r = some analyzed)
      (typed : RoutineContract.DeclaredCertificate ctx.profile ctx.catalog analyzed ctx.plCaller) :
      SQLValidation ctx r

structure StoredSQLDefinition (source : String) (r : Advanced.Routine) (ctx : StatementContract.Context)
    (stored : String) where
  outer : Advanced.parse source = .ok (.routine r)
  extracted : quotedBody? source = some stored
  parsed : Parsed stored
  actions : parsed.statements.all (fun i => (typedAction i.ast).isNone) = true
  reductions : ReductionErrors.first parsed.grammar.lexical.pieces parsed.grammar.fragmentTree = none
  checked : SQLValidation ctx r

private def sqlDefinitionGap := SelectContract.unsupported "sql.definition"
  "This declaration needs additional PostgreSQL SQL validator or catalog rules"

/-- Inspect just the first binding PostgreSQL must resolve. A CTE may shadow
a relation, and later statements cannot determine the first error. -/
private def firstRange (q : Advanced.Query) : Option (Option Name × Name) := do
  guard q.ctes.isEmpty
  let .select sel := q.body | none
  let some (.table table _ _ schema) := sel.source | none
  return (schema,table)

private def commandTarget : Advanced.WithBody → Option (Option Name × Name)
  | .query q => firstRange q
  | .insert i => some (i.schema,i.table)
  | .update u => some (u.schema,u.table)
  | .delete d => some (d.schema,d.table)

private def absentFirstRange (s : LanguageRoutineContract.State) (r : Advanced.Routine) : Bool := Id.run do
  let some names := s.visibleRelations | return false
  let some (ns,rel) := (match r.body with
    | .quoted (c :: _) | .atomic (c :: _) _ => commandTarget c
    | .directReturn (.scalarQuery q) => firstRange q
    | .quotedCommands (c :: _) | .atomicCommands (c :: _) _ =>
        match c with
        | .ordinary cmd => commandTarget cmd
        | .cursor (.declare cmd) => firstRange cmd.query
        | .queryInto cmd => firstRange cmd.query
        | .materialization (.create _ _ _ _ _ q _) => firstRange q
        | .merge cmd => some (cmd.schema,cmd.table)
        | _ => none
    | _ => none) | return false
  unless ns.all s.searchPath.contains && ConversionContract.nameOk rel do return false
  return !names.any (fun n => ns.all (· == n.1) && rel == n.2)

private def absentFirstCall (s : LanguageRoutineContract.State) (r : Advanced.Routine) : Bool :=
  s.closedTypes && absentFirstCallWith (fun n =>
    s.closedRoutines.contains n && !s.existing.any (·.name == n) && !s.types.any (·.name == n)) r

private def sqlAnalysisFailure (s : LanguageRoutineContract.State) (r : Advanced.Routine) :
    SelectContract.Failure → SelectContract.Failure
  | .invalid d =>
    let code := match d.code with
      | "operator_signature" => if dateIntComparison r then some "42883" else none
      | "relation_binding" => if absentFirstRange s r then some "42P01" else none
      | "postgresql.42P13" | "routine_result_arity" => some "42P13"
      | "postgresql.0A000" => some "0A000"
      | "postgresql.22P02" => some "22P02"
      | "postgresql.22007" => some "22007"
      | "postgresql.22008" => some "22008"
      | "postgresql.22000" => some "22000"
      | "postgresql.42725" => some "42725"
      | "postgresql.22015" => some "22015"
      | "postgresql.22003" => some "22003"
      | "postgresql.42804" => if !r.defaults.isEmpty then some "42804" else none
      | "postgresql.42703" => if !r.defaults.isEmpty then some "42703" else none
      | "postgresql.42P02" => some "42P02"
      | "parameter_binding" => if r.defaults.isEmpty then some "42P02" else none
      | _ => none
    match code with
    | some c => SelectContract.invalid ("postgresql." ++ c) d.message
    | none => sqlDefinitionGap
  | .unsupported d =>
    if ["function_signature","call_environment","table_function_descriptor"].contains d.code && absentFirstCall s r then
      SelectContract.invalid "postgresql.42883" "No visible routine or type matches the first call"
    else if d.code == "function_signature" && missingSequence s r then
      SelectContract.invalid "postgresql.42P01" "Unresolved relation name in a regclass input"
    else if d.code == "routine.default_operand" && missingCastType s r then
      SelectContract.invalid "postgresql.42704" "Unknown cast target in the first default"
    else if d.code == "routine_return" && incompatibleResult r then
      SelectContract.invalid "postgresql.42P13" "The final expression cannot supply the declared result"
    else if d.code == "routine_signature" && r.defaults.isEmpty && absentFirstRange s r then
      SelectContract.invalid "postgresql.42P01" "The first relation is absent from the declared search path"
    else .unsupported d
  | other => other

private def checkStoredSQL (source : String) (r : Advanced.Routine) (ctx : StatementContract.Context)
    (fuel : Nat) (outer : Advanced.parse source = .ok (.routine r)) (stored : String) :
    Except SelectContract.Failure (Option (PLift (Nonempty (StoredSQLDefinition source r ctx stored)))) := do
  if extracted : quotedBody? source = some stored then
    let .ok parsed := parse stored | throw sqlDefinitionGap
    if actions : parsed.statements.all (fun i => (typedAction i.ast).isNone) = true then
      if reductions : ReductionErrors.first parsed.grammar.lexical.pieces parsed.grammar.fragmentTree = none then
        if poly : rawPolymorphicBody r = true then
          if defaults : polyDefaults r = true ∧ safeSettings r = true then
            if deduced : RoutineContract.polyResultDeducible r = true then
              return some ⟨⟨⟨outer,extracted,parsed,actions,reductions,.polymorphic poly defaults.1 defaults.2 deduced⟩⟩⟩
          else throw sqlDefinitionGap
          throw (SelectContract.invalid "postgresql.42P13" "Polymorphic result needs a determining input")
        if concrete : RoutineContract.hasPolySignature r = false then
          match proj : sqlAnalysisRoutine r with
          | some analyzed =>
            match RoutineContract.checkDeclared ctx.profile ctx.catalog analyzed fuel ctx.plCaller with
            | .ok checked => return some ⟨⟨⟨outer,extracted,parsed,actions,reductions,.concrete concrete proj checked⟩⟩⟩
            | .error problem =>
              let some s := ctx.languageRoutines | throw sqlDefinitionGap
              throw (sqlAnalysisFailure s r problem)
          | none => throw sqlDefinitionGap
        else throw (SelectContract.invalid "postgresql.42P13" "Polymorphic result has no polymorphic input")
  throw sqlDefinitionGap

/-- The SQL expression judgment uses stock scalar identities. A domain or
other type shadowing an unqualified name needs its own coercion evidence. -/
private def stockSignature (state : LanguageRoutineContract.State) (header : Advanced.RoutineDeclaration) : Bool :=
  match LanguageRoutineContract.signature state header, LanguageRoutineContract.parameters state header with
  | .ok (inputs,result,_), .ok params =>
    let allTypes := params.layout.map (·.allTypes) |>.getD inputs
    (result :: allTypes).all fun oid => state.types.any (fun t => t.oid == oid && t.schema == "pg_catalog")
  | _,_ => false

/-- The ROWS restriction on a scalar function is diagnosed only after its
default expressions. Preserve earlier failures for a single positive ROWS
clause, and defer if another attribute could account for the error. -/
private def defaultsBeforeRows (ctx : StatementContract.Context) (r : Advanced.Routine)
    (d : Advanced.RoutineDeclaration) (fuel : Nat) (failure : SelectContract.Failure) :
    SelectContract.Failure := Id.run do
  let .invalid diag := failure | return failure
  unless diag.code == "postgresql.22023" && !r.defaults.isEmpty &&
      r.properties.any (fun p => p matches .rows _) do return failure
  let [.rows amount] := r.properties | return sqlDefinitionGap
  let .ok _ := LanguageRoutineContract.estimate amount | return failure
  let some s := ctx.languageRoutines | return sqlDefinitionGap
  unless stockSignature s d && RoutineContract.defaultOrder r do return sqlDefinitionGap
  match RoutineContract.checkDefaults fuel ctx.profile ctx.catalog r r.defaults with
  | .ok _ => return failure
  | .error earlier => return sqlAnalysisFailure s r earlier

/-- Registration uses the original AS string and current pg_proc snapshot.
A successful declaration never asserts that a later call will type-check. -/
structure RegisteredSQL (source : String) (r : Advanced.Routine) (ctx : StatementContract.Context) where
  definition : Advanced.RoutineDeclaration
  outer : Advanced.parse source = .ok (.routine r)
  header : Advanced.quotedRoutineHeader? source = some definition
  language : definition.languages = ["sql"]
  /-- Identity uses OIDs only. Concrete body analysis checks the defaults on r. -/
  registration : LanguageRoutineContract.Registered ctx.languageRoutines {definition with defaults := []}
    (fun text => Nonempty (StoredSQLDefinition source r ctx text))
  extracted : quotedBody? source = some registration.certificate.row.source
  stock : stockSignature registration.before {definition with defaults := []} = true
  enabled : registration.before.checkFunctionBodies = true
  validator : registration.certificate.lang.oid = 14 ∧ registration.certificate.lang.validator = 2248
  checked : Nonempty (StoredSQLDefinition source r ctx registration.certificate.row.source)

def registerSQL (source : String) (r : Advanced.Routine) (ctx : StatementContract.Context) (fuel : Nat)
    (outer : Advanced.parse source = .ok (.routine r)) : Except SelectContract.Failure (RegisteredSQL source r ctx) := do
  match header : Advanced.quotedRoutineHeader? source with
  | some d =>
    if lang : d.languages = ["sql"] then
      let registration ← (LanguageRoutineContract.checkWithValidator ctx.languageRoutines {d with defaults := []} ctx.parameters fuel
        (fun text => Nonempty (StoredSQLDefinition source r ctx text)) (checkStoredSQL source r ctx fuel outer)).mapError
          (defaultsBeforeRows ctx r {d with defaults := []} fuel)
      let cert := registration.certificate
      if stock : stockSignature registration.before {d with defaults := []} = true then
        if builtin : cert.lang.oid = 14 ∧ cert.lang.validator = 2248 ∧ cert.lang.name = "sql" then
          if enabled : registration.before.checkFunctionBodies = true then
            if extracted : quotedBody? source = some cert.row.source then
              have checked : Nonempty (StoredSQLDefinition source r ctx cert.row.source) := by
                have bound := cert.validated
                obtain ⟨oid,_,name⟩ := builtin
                cases bound <;> simp_all
              return ⟨d,outer,header,lang,registration,extracted,stock,enabled,⟨builtin.1,builtin.2.1⟩,checked⟩
    throw sqlDefinitionGap
  | none => throw sqlDefinitionGap

def sqlRegistrationApplies (state : Option LanguageRoutineContract.State) (r : Advanced.Routine) : Bool :=
  state.any (fun s => s.registerSql && s.checkFunctionBodies) && (r.body matches .quoted _ | .quotedCommands _)

/-- SQL-standard bodies have no stored AS literal. The routine parser has
already rejected multiple languages, AS clauses, WINDOW and TRANSFORM here.
Only the signature and options participate in the pg_proc identity. -/
def inlineHeader (r : Advanced.Routine) : Advanced.RoutineDeclaration := {
  schema := r.schema, name := r.name, arguments := r.arguments, result := r.result,
  replace := r.replace, clauses := .language "sql" :: r.properties.map .property,
  typeColumns := r.typeColumns, writtenTypes := r.writtenTypes, parsedBody := some r.body }

def sqlInlineApplies (state : Option LanguageRoutineContract.State) (r : Advanced.Routine) : Bool :=
  state.any (·.registerSql) && (inlineHeader r).hasInlineBody

private def inlineObserve {α : Type} (v : Except LanguageRoutineContract.Error α) :
    Except SelectContract.Failure {x // v = .ok x} :=
  match v with
  | .error (.sql code) => .error (SelectContract.invalid ("postgresql." ++ code) "Invalid SQL routine declaration")
  | .error (.outside _) => .error sqlDefinitionGap
  | .ok x => .ok ⟨x,rfl⟩

/-- Inline bodies are analyzed even with check_function_bodies disabled.
The pg_proc witness covers the public identity and attribute fields. The
typed body supplies separate evidence for the SQL-standard definition. -/
structure InlineSQL (source : String) (r : Advanced.Routine) (ctx : StatementContract.Context) where
  outer : Advanced.parse source = .ok (.routine r)
  inlineBody : (inlineHeader r).hasInlineBody = true
  state : LanguageRoutineContract.State
  supplied : ctx.languageRoutines = some state
  wf : LanguageRoutineContract.legal state = true
  lang : LanguageRoutineContract.Language
  lookup : LanguageRoutineContract.findLanguage state "sql" = .ok lang
  builtin : lang.oid = 14 ∧ lang.validator = 2248
  row : LanguageRoutineContract.ProcRow
  namespaceLookup : LanguageRoutineContract.creationNamespace state r.schema = .ok row.schema
  allowed : row.schema ∈ state.createSchemas
  options : LanguageRoutineContract.declarationOptions (inlineHeader r) = .ok ()
  attributes : LanguageRoutineContract.attributes state (inlineHeader r) lang = .ok row.toAttributes
  types : LanguageRoutineContract.signature state (inlineHeader r) = .ok (row.args,row.result,row.setResult)
  layout : (LanguageRoutineContract.parameters state (inlineHeader r)).map (·.layout) = .ok row.parameterLayout
  fields : row.name = r.name ∧ row.owner = state.actor ∧ row.language = lang.oid ∧
           row.kind = LanguageRoutineContract.routineKind (inlineHeader r) ∧ row.source = "" ∧
           row.binary = none ∧ row.argumentNames = LanguageRoutineContract.storedArgumentNames (inlineHeader r)
  closed : r.name ∈ state.closedRoutines
  fresh : state.existing.contains row.toIdentity = false
  stock : stockSignature state (inlineHeader r) = true
  concrete : RoutineContract.hasPolySignature r = false
  settings : safeSettings r = true
  typed : RoutineContract.DeclaredCertificate ctx.profile ctx.catalog (bodyForAnalysis r) ctx.plCaller

open LanguageRoutineContract in
def registerInlineSQL (source : String) (r : Advanced.Routine) (ctx : StatementContract.Context) (fuel : Nat)
    (outer : Advanced.parse source = .ok (.routine r)) : Except SelectContract.Failure (InlineSQL source r ctx) := do
  let d := inlineHeader r
  unless ctx.parameters.isEmpty && d.typeColumns.isEmpty do throw sqlDefinitionGap
  let some s := ctx.languageRoutines | throw sqlDefinitionGap
  if inlineBody : d.hasInlineBody = true then
    if supplied : ctx.languageRoutines = some s then
      if wf : legal s = true then
        let ⟨ns,target⟩ ← inlineObserve (creationNamespace s r.schema)
        unless s.schemas.contains ns do throw (SelectContract.invalid "postgresql.3F000" "Unknown destination schema")
        if allowed : ns ∈ s.createSchemas then
          let ⟨_,options⟩ ← inlineObserve (declarationOptions d)
          let ⟨lang,lookup⟩ ← inlineObserve (findLanguage s "sql")
          if builtin : lang.oid = 14 ∧ lang.validator = 2248 then
            let ⟨a,attrs⟩ ← (inlineObserve (attributes s d lang)).mapError (defaultsBeforeRows ctx r d fuel)
            let ⟨(args,result,set),sig⟩ ← inlineObserve (signature s d)
            let ⟨layout,params⟩ ← inlineObserve ((parameters s d).map (·.layout))
            let row : ProcRow := {
              toIdentity := ⟨ns,r.name,args⟩, toAttributes := a,
              parameterLayout := layout, argumentNames := storedArgumentNames d,
              owner := s.actor, kind := routineKind d, language := lang.oid, result, setResult := set,
              source := "", binary := none }
            if closed : r.name ∈ s.closedRoutines then
              if fresh : s.existing.contains row.toIdentity = false then
                if concrete : RoutineContract.hasPolySignature r = false then
                  if stock : stockSignature s d = true ∧ safeSettings r = true then
                    let typed ← (RoutineContract.checkDeclared ctx.profile ctx.catalog (bodyForAnalysis r) fuel ctx.plCaller).mapError
                      (sqlAnalysisFailure s r)
                    return ⟨outer,inlineBody,s,supplied,wf,lang,lookup,builtin,row,target,allowed,
                      by simpa using options,attrs,sig,params,by simp [row,d],closed,fresh,stock.1,concrete,stock.2,typed⟩
                  throw sqlDefinitionGap
                throw (SelectContract.invalid "postgresql.42P13" "Unquoted SQL bodies cannot have polymorphic parameters")
          throw sqlDefinitionGap
        throw (SelectContract.invalid "postgresql.42501" "Missing schema CREATE privilege")
  throw sqlDefinitionGap

/-- A user-defined WINDOW function still undergoes ordinary SQL definition
analysis. Its window status is stored in prokind. It cannot return a set. -/
def windowDeclaration (d : Advanced.RoutineDeclaration) : Option Advanced.Routine := do
  guard (d.isWindow && d.languages == ["sql"] && !d.hasInlineBody)
  guard (d.result matches .scalar _)
  let some (.quoted commands) := d.parsedBody | none
  guard (d.clauses.all (fun | .language _ | .window | .source _ | .property _ => true | _ => false))
  return {schema := d.schema, name := d.name, arguments := d.arguments, result := d.result, replace := d.replace,
          body := .quoted commands, defaults := d.defaults, typeColumns := d.typeColumns,
          writtenTypes := d.writtenTypes, properties := d.properties}

structure WindowDefinition (source : String) (d : Advanced.RoutineDeclaration)
    (ctx : StatementContract.Context) (stored : String) where
  outer : Advanced.parse source = .ok (.routineDeclaration d)
  extracted : quotedBody? source = some stored
  parsed : Parsed stored
  actions : parsed.statements.all (fun i => (typedAction i.ast).isNone) = true
  reductions : ReductionErrors.first parsed.grammar.lexical.pieces parsed.grammar.fragmentTree = none
  routine : Advanced.Routine
  projection : windowDeclaration d = some routine
  before : LanguageRoutineContract.State
  state : ctx.languageRoutines = some before
  stock : stockSignature before d = true
  safe : safeSettings routine = true
  concrete : RoutineContract.hasPolySignature routine = false
  typed : RoutineContract.DeclaredCertificate ctx.profile ctx.catalog (bodyForAnalysis routine) ctx.plCaller

def windowRegistrationApplies (state : Option LanguageRoutineContract.State) (d : Advanced.RoutineDeclaration) : Bool :=
  state.any (fun s => s.registerSql && s.checkFunctionBodies) && (windowDeclaration d).isSome

def registerWindow (source : String) (d : Advanced.RoutineDeclaration) (ctx : StatementContract.Context)
    (fuel : Nat) (outer : Advanced.parse source = .ok (.routineDeclaration d)) :
    Except SelectContract.Failure (LanguageRoutineContract.Registered ctx.languageRoutines d
      (fun stored => Nonempty (WindowDefinition source d ctx stored))) :=
  LanguageRoutineContract.checkWithBody ctx.languageRoutines d ctx.parameters fuel
    (fun stored => Nonempty (WindowDefinition source d ctx stored)) fun stored => do
    match projection : windowDeclaration d, state : ctx.languageRoutines with
    | some r, some s =>
      if extracted : quotedBody? source = some stored then
        let parsed ← (parse stored).toOption
        if actions : parsed.statements.all (fun i => (typedAction i.ast).isNone) = true then
          if reductions : ReductionErrors.first parsed.grammar.lexical.pieces parsed.grammar.fragmentTree = none then
            if ok : stockSignature s d = true ∧ safeSettings r = true ∧ RoutineContract.hasPolySignature r = false then
              let checked ← (RoutineContract.checkDeclared ctx.profile ctx.catalog (bodyForAnalysis r) fuel ctx.plCaller).toOption
              return ⟨⟨⟨outer,extracted,parsed,actions,reductions,r,projection,s,state,ok.1,ok.2.1,ok.2.2,checked⟩⟩⟩
      none
    | _,_ => none

def registeredRow? (declaration : String) (ctx : StatementContract.Context) (fuel : Nat) :
    Option (Except SelectContract.Failure LanguageRoutineContract.ProcRow) :=
  match parsed : Advanced.parse declaration with
  | .ok (.routineDeclaration d) =>
    if windowRegistrationApplies ctx.languageRoutines d then
      some ((registerWindow declaration d ctx fuel parsed).map (·.certificate.row))
    else none
  | .ok (.quotedRoutine d cs) => some ((registerQuoted declaration d cs ctx fuel parsed).map (·.certificate.row))
  | .ok (.routine r) =>
    if sqlInlineApplies ctx.languageRoutines r then
      some ((registerInlineSQL declaration r ctx fuel parsed).map (·.row))
    else if sqlRegistrationApplies ctx.languageRoutines r then
      some ((registerSQL declaration r ctx fuel parsed).map (·.registration.certificate.row))
    else if PLDefinition.plRegistrationApplies ctx.languageRoutines r then
      some ((PLDefinition.registerPL declaration r ctx.languageRoutines ctx.parameters fuel parsed).map (·.registration.certificate.row))
    else none
  | _ => none

inductive ItemEvidence {source : String} (ctx : StatementContract.Context) (item : Item source) where
  /-- The AST-only branch cannot carry a PL registration. Its index is none. -/
  | statement (witness : StatementContract.Evidence ctx item.ast none)
  | windowDefinition (shape : item.ast = .routineDeclaration d)
      (witness : LanguageRoutineContract.Registered ctx.languageRoutines d
        (fun stored => Nonempty (WindowDefinition item.text d ctx stored)))
  | inlineDefinition (shape : item.ast = .routine r) (witness : InlineSQL item.text r ctx)
  | sqlDefinition (shape : item.ast = .routine r) (witness : RegisteredSQL item.text r ctx)
  | plDefinition (shape : item.ast = .routine r) (witness : PLDefinition.RegisteredPL item.text r ctx.languageRoutines)
  | registered (shape : item.ast = .quotedRoutine d cs)
      (witness : LanguageRoutineContract.Registered ctx.languageRoutines d (ValidStoredBody item.text d cs ctx))

private def checkItem {source : String} (ctx : StatementContract.Context) (item : Item source) (fuel : Nat) :
    Except SelectContract.Failure (ItemEvidence ctx item) := do
  if UtilityAccess.denied ctx.sessionSettings item.ast &&
      (StatementContract.rawDefinitionError item.ast).isNone then
    throw UtilityAccess.failure
  match shape : item.ast with
  | .routineDeclaration d =>
    if windowRegistrationApplies ctx.languageRoutines d then
      return .windowDefinition shape (← registerWindow item.text d ctx fuel (item.parsed.trans (congrArg Except.ok shape)))
    return .statement (← StatementContract.check ctx item.ast fuel)
  | .quotedRoutine d cs =>
    return .registered shape (← registerQuoted item.text d cs ctx fuel (item.parsed.trans (congrArg Except.ok shape)))
  | .routine r =>
    if sqlInlineApplies ctx.languageRoutines r then
      return .inlineDefinition shape (← registerInlineSQL item.text r ctx fuel (item.parsed.trans (congrArg Except.ok shape)))
    if sqlRegistrationApplies ctx.languageRoutines r then
      return .sqlDefinition shape (← registerSQL item.text r ctx fuel (item.parsed.trans (congrArg Except.ok shape)))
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
