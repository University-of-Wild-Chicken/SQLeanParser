import SQLean.AdvancedParser
import SQLean.PostgresGrammar.ReductionErrors
import SQLean.LanguageRoutineContract.Checker

/-! The PL/pgSQL validator compiles a routine before its first invocation.
Each supported statement consumes its original operand in the parser mode
selected by pl_gram.y. SPI resolves names and SQL types later. -/
namespace SQLean.PostgresScript.PLDefinition
open Advanced PostgresGrammar

/-- A block name is part of a PL/pgSQL cursor reference, independent of
the SQL namespace used inside the cursor query. -/
structure CursorRef where
  label : Option Name
  name : Name
  deriving DecidableEq, BEq, Repr

inductive Op where
  | skip | perform | call | execute | returnValue | returnVoid | returnNext | returnQuery | returnExecute | transaction
  | assertion (args : Nat)
  | raiseMessage (message : String) (args : Nat)
  | rethrow | badState | unknownCondition
  | branch | elsif | otherwise | endBranch | mutation | utility
  | queryInto (targets : List Name)
  | executeInto (targets : List Name)
  | forRows (targets : List Name)
  | forExecute (targets : List Name)
  | whileCondition | rangeBound | loopEnd | transfer | transferWhen
  | loopStart (created : Option (Name × Bool))
  | initializer
  | returnNextOutputs
  | beginBlock | endBlock | handler
  | fieldInto (targets : List (Name × Option Name))
  | shadow (n : Name) (record init : Bool)
  | localCursor (n : Name)
  | caseValue | caseArm | endCase
  | diagnostic (names : List Name) (area : Bool)
  | richRaise (arguments : Nat)
  | boundCursor (cursor : CursorRef) (looping : Bool) (arguments : List (Option Name))
  | openQuery (name : Name)
  | openDynamic (name : Name)
  | moveCursor (cursor : CursorRef)
  | fetchCursor (cursor : CursorRef) (targets : List Name) (multiple : Bool)
  | forEach (ns : List Name)
  | assignment (target : Name) (field : Bool)
  deriving DecidableEq, BEq, Repr

private def slots? (args : List CallArgument) : Option (List (Option Name)) :=
  args.mapM fun
    | .positional _ => some none
    | .named n _ .assignment => some (some n)
    | _ => none

private def handlerOp (conditions : List PLCondition) : Op :=
  match conditions.find? (fun c => !PLpgSQL.conditionKnown c) with
  | some (.sqlstate _) => .badState
  | some _ => .unknownCondition
  | none => .handler

private def shadowForm : PLDeclaration → Option Op
  | .recordVar n => some (.shadow n true false)
  | .cursor name _ _ [] | .cursorStatement name _ (.mutationRows _) [] => some (.localCursor name)
  | .scalar d => do
    guard (d.type == ⟨.int, []⟩ && !d.constant && !d.notNull)
    return .shadow d.name false d.initializer.isSome
  | _ => none

private def writeOp : Option (Bool × List (Name × Option Name)) → Op
  | none => .mutation
  | some (_,targets) => if targets.any (·.2.isSome) then .fieldInto targets else .queryInto (targets.map Prod.fst)

private def cursorAction? (ref : CursorRef) : PLCursorAction → Option Op
  | .openCursor => some (.boundCursor ref false [])
  | .openWith args => Op.boundCursor ref false <$> slots? args
  | .closeCursor | .move _ => some (.moveCursor ref)
  | .fetch motion targets => some (.fetchCursor ref targets (motion matches .many ..))
  | _ => none

private def Op.cursor? : Op → Option CursorRef
  | .boundCursor ref .. | .moveCursor ref | .fetchCursor ref .. => some ref
  | _ => none

mutual
/-- During compilation, SQL names and types in these operands remain
unresolved. Their original text is checked below using the raw grammar. -/
def programForm : PLProgram → Option (List Op)
  | .done => some []
  | .declared ds body next | .namedBlock _ ds body next => do
    return (← ds.mapM shadowForm) ++ [.beginBlock] ++ (← programForm body) ++ [.endBlock] ++ (← programForm next)
  | .fieldInto _ _ ns next => (programForm next).map (.fieldInto ns :: ·)
  | .caseStmt (some _) arms next => do
    return .caseValue :: ((← caseForm arms) ++ (.endCase :: (← programForm next)))
  | .block body next => do
    return [.beginBlock] ++ (← programForm body) ++ [.endBlock] ++ (← programForm next)
  | .handled [] body handlers next => do
    return [.beginBlock] ++ (← programForm body) ++ (← handlerForm handlers) ++ [.endBlock] ++ (← programForm next)
  | .diagnostics stacked entries next => do
    let area := entries.all (fun e => PLpgSQL.diagnosticArea stacked e.2)
    return .diagnostic (entries.map Prod.fst) area :: (← programForm next)
  | .raiseStructured _ form options next => do
    if let .sqlstate code := form then
      unless PLpgSQL.validState code do return .badState :: (← programForm next)
    if let .named n := form then
      unless PLpgSQL.conditionKnown (.named n) do return .unknownCondition :: (← programForm next)
    let count ← match form with
      | .format message exprs => do
        guard (PLpgSQL.formatSlots message.toList == exprs.length)
        pure exprs.length
      | .sqlstate _ | .named _ => pure 0
      | .optionsOnly => do guard (!options.isEmpty); pure 0
    return .richRaise (count + options.length) :: (← programForm next)
  | .branch _ yes no next | .branchQuery _ yes no next => do
    let left ← programForm yes
    let right ← programForm no
    let tail ← programForm next
    return .branch :: (left ++ (if right.isEmpty then [] else .otherwise :: right) ++ (.endBranch :: tail))
  | .loopStmt none test body next => do
    return (if test.isSome then [.whileCondition] else []) ++
      (.loopStart none :: (← programForm body)) ++ (.loopEnd :: (← programForm next))
  | .forRange none index _ _ _ step body next => do
    return List.replicate (if step.isSome then 3 else 2) .rangeBound ++
      (.loopStart (some (index,false)) :: (← programForm body)) ++ (.loopEnd :: (← programForm next))
  | .forQuery none targets _ body next | .forExplain none targets _ _ body next => do
    return [.forRows targets,.loopStart none] ++ (← programForm body) ++ (.loopEnd :: (← programForm next))
  | .forRows none targets (.mutationRows _) body next => do
    guard (targets.all (·.2.isNone))
    return [.forRows (targets.map Prod.fst),.loopStart none] ++ (← programForm body) ++ (.loopEnd :: (← programForm next))
  | .openQuery n _ _ next | .openRows n _ (.mutationRows _) next => (programForm next).map (.openQuery n :: ·)
  | .openExecute n _ _ _ next => (programForm next).map (.openDynamic n :: ·)
  | .cursorAction n action next => do
    return (← cursorAction? ⟨none,n⟩ action) :: (← programForm next)
  | .qualifiedCursor l n (.action action) next => do
    return (← cursorAction? ⟨some l,n⟩ action) :: (← programForm next)
  | .forCursor none variableName n body next args => do
    return [.boundCursor ⟨none,n⟩ true (← slots? args),.loopStart (some (variableName,true))] ++ (← programForm body) ++ (.loopEnd :: (← programForm next))
  | .forQualifiedCursor none variableName l n body next args => do
    return [.boundCursor ⟨some l,n⟩ true (← slots? args),.loopStart (some (variableName,true))] ++ (← programForm body) ++ (.loopEnd :: (← programForm next))
  | .positioned write _ next => (programForm next).map (writeOp write.clauses.into :: ·)
  | .writeTree _ into next => (programForm next).map (writeOp into :: ·)
  | .mutationRows _ dest next => do
    let op : Op ← match dest with
      | .qualifiedInto .. => none
      | .returnRows => some .returnQuery
      | .into _ names => some (.queryInto names)
      | .intoFields _ targets => some (.fieldInto targets)
      | .discard => some .mutation
    (programForm next).map (op :: ·)
  | .forEach none target _ _ body next rest => do
    return [.forEach (target :: rest),.loopStart none] ++ (← programForm body) ++ (.loopEnd :: (← programForm next))
  | .forExecute none targets _ _ body next => do
    return [.forExecute targets,.loopStart none] ++ (← programForm body) ++ (.loopEnd :: (← programForm next))
  | .transfer _ none test next => (programForm next).map ((if test.isSome then .transferWhen else .transfer) :: ·)
  | .assignPath t _ next =>
    (programForm next).map (.assignment t.name (t.steps.head?.any (· matches .field _)) :: ·)
  | .assignSubscript n field _ _ next => (programForm next).map (.assignment n field.isSome :: ·)
  -- CREATE FUNCTION inside PL is raw SQL at compilation. The inner body is
  -- validated only if SPI later executes this utility statement.
  | .installRoutine _ _ next | .sqlStatement _ next | .routineComment _ next =>
    (programForm next).map (.utility :: ·)
  | .intoRows _ _ ns next | .selectInto _ _ ns _ next | .mutation _ (some (_,ns)) next =>
    (programForm next).map (.queryInto ns :: ·)
  | .executeSQL _ _ (.into _ ns) next => (programForm next).map (.executeInto ns :: ·)
  | .assign n _ next | .assignQuery n none _ next => (programForm next).map (.assignment n false :: ·)
  | .assignField n _ _ next | .assignQuery n (some _) _ next => (programForm next).map (.assignment n true :: ·)
  | .mutation _ none next => (programForm next).map (.mutation :: ·)
  | .transaction _ _ next => (programForm next).map (.transaction :: ·)
  | .skip next => (programForm next).map (.skip :: ·)
  | .perform _ next | .performRows _ next => (programForm next).map (.perform :: ·)
  | .assertion _ message next => (programForm next).map (.assertion (1 + message.toList.length) :: ·)
  | .raiseMessage _ msg args next => (programForm next).map (.raiseMessage msg args.length :: ·)
  | .rethrow next => (programForm next).map (.rethrow :: ·)
  | .procedureCall _ next => (programForm next).map (.call :: ·)
  | .executeSQL _ _ .discard next => (programForm next).map (.execute :: ·)
  | .executeSQL _ _ .returnRows next => (programForm next).map (.returnExecute :: ·)
  | .returnValue _ next | .returnSource _ next => (programForm next).map (.returnValue :: ·)
  | .returnVoid next => (programForm next).map (.returnVoid :: ·)
  | .returnNext _ next => (programForm next).map (.returnNext :: ·)
  | .returnNextOutputs next => (programForm next).map (.returnNextOutputs :: ·)
  | .returnIntoRelation _ _ next | .returnQuery _ _ next | .returnRows _ next => (programForm next).map (.returnQuery :: ·)
  | _ => none

def caseForm : PLCaseArms → Option (List Op)
  | .missing => some []
  | .elseArm body => do return .otherwise :: (← programForm body)
  | .whenArm [_] body rest => do
    return .caseArm :: ((← programForm body) ++ (← caseForm rest))
  | _ => none

def handlerForm : PLHandlers → Option (List Op)
  | .last conditions body => do
    return handlerOp conditions :: (← programForm body)
  | .more conditions body rest => do
    return handlerOp conditions :: ((← programForm body) ++ (← handlerForm rest))
end

structure Step where
  op : Op
  sql : String

/-- pl_gram.y reads each RAISE or ASSERT argument separately. A comma
inside parentheses or subscripts belongs to the SQL expression. -/
def expressions? (text : String) : Option (List String) := do
  let scanned ← (PostgresGrammar.lex text).toOption
  if scanned.pieces.isEmpty then return []
  let mut depth := 0
  let mut start := 0
  let mut args := #[]
  for piece in scanned.pieces do
    match piece.token.lexeme with
    | "(" | "[" => depth := depth + 1
    | ")" | "]" => guard (depth > 0); depth := depth - 1
    | "," =>
      if depth == 0 then
        args := args.push (← String.fromUTF8? (text.toUTF8.extract start piece.token.startOffset))
        start := piece.token.endOffset
    | _ => pure ()
  guard (depth == 0)
  return (args.push (← String.fromUTF8? (text.toUTF8.extract start text.utf8ByteSize))).toList

/-- A RAISE USING option contains an SQL expression after the option's
assignment token. Keep the exact source of every expression. -/
private def raiseStep? (stored : String) (args : List SourcePiece) : Option Step := do
  if args.isEmpty then return ⟨.rethrow,""⟩
  let level := (← args.head?).token.lexeme.toLower
  let tokens := if ["exception","warning","notice","info","log","debug"].contains level then args.drop 1 else args
  let left := tokens.takeWhile (·.token.lexeme.toLower != "using")
  let right := tokens.drop left.length
  let mut exprs := []
  if left.head?.any (fun p => TypedTokens.kind p "SCONST") then
    let literal ← (← left.head?).value?
    if !left.tail.isEmpty then
      let comma :: rest := left.tail | none
      guard (TypedTokens.kind comma "','")
      let sql ← String.fromUTF8? (stored.toUTF8.extract comma.token.endOffset (← rest.getLast?).token.endOffset)
      exprs ← expressions? sql
    if right.isEmpty then return ⟨.raiseMessage literal exprs.length,String.intercalate "," exprs⟩
    guard (PLpgSQL.formatSlots literal.toList == exprs.length)
  else if left.isEmpty then guard (!right.isEmpty)
  else if let [kind,code] := left then
    guard (kind.token.lexeme.toLower == "sqlstate")
    unless PLpgSQL.validState (← code.value?) do return ⟨.badState,""⟩
  else
    let [name] := left | none
    unless PLpgSQL.conditionKnown (.named (← (TypedTokens.colId name).toOption)) do
      return ⟨.unknownCondition,""⟩
  if let marker :: opts := right then
    let text ← String.fromUTF8? (stored.toUTF8.extract marker.token.endOffset (← opts.getLast?).token.endOffset)
    for entry in ← expressions? text do
      let scanned ← (PostgresGrammar.lex entry).toOption
      let key :: eq :: _ := scanned.pieces | none
      guard (PLRaiseOption.all.any (fun o => o.keyword.toLower == key.token.lexeme.toLower))
      guard (["=",":="].contains eq.token.lexeme)
      exprs := exprs ++ [← String.fromUTF8? (entry.toUTF8.extract eq.token.endOffset entry.utf8ByteSize)]
  return ⟨.richRaise exprs.length,String.intercalate "," exprs⟩

/-- pl_gram.y: for_variable admits a T_DATUM or a T_WORD. Before a loop
creates its own binding, a word from pl_unreserved_kwlist.h needs to be
quoted or already bound, otherwise the scanner returns a keyword token. -/
private def loopKeyword (written : String) : Bool :=
  ["absolute", "alias", "and", "array", "assert", "backward", "call",
    "chain", "close", "collate", "column", "column_name", "commit", "constant",
    "constraint", "constraint_name", "continue", "current", "cursor", "datatype", "debug",
    "default", "detail", "diagnostics", "do", "dump", "elseif", "elsif",
    "errcode", "error", "exception", "exit", "fetch", "first", "forward",
    "get", "hint", "import", "info", "insert", "is", "last",
    "log", "merge", "message", "message_text", "move", "next", "no",
    "notice", "open", "option", "perform", "pg_context", "pg_datatype_name", "pg_exception_context",
    "pg_exception_detail", "pg_exception_hint", "pg_routine_oid", "print_strict_params", "prior", "query", "raise",
    "relative", "return", "returned_sqlstate", "reverse", "rollback", "row_count", "rowtype",
    "schema", "schema_name", "scroll", "slice", "sqlstate", "stacked", "table",
    "table_name", "type", "use_column", "use_variable", "variable_conflict", "warning"].contains written.toLower

private def variable? (token : SourcePiece) : Option Name :=
  if TypedTokens.kind token "PARAM" then some token.token.lexeme
  else if loopKeyword token.token.lexeme then some token.token.lexeme.toLower
  else (TypedTokens.colId token).toOption

/-- The independent PL parse enforces the PL reserved-word list. SQL
tokenization may report other valid cursor names as SQL keywords. -/
private def cursorName? (token : SourcePiece) : Option Name := do
  if let some n := variable? token then return n
  let keyword ← Generated.keyword token.token.lexeme.toLower
  guard (keyword.symbol == token.token.kind)
  return keyword.spelling

private def names? (pieces : List SourcePiece) : Option (List Name) :=
  (pieces.splitOnP (·.token.lexeme == ",")).mapM fun
  | [token] => variable? token
  | _ => none

/-- A WITH operand may include several nested INSERT INTO commands.
Only a top-level INTO outside the INSERT or MERGE introducer can bind
procedural variables. Preserve the original token offsets for redaction. -/
private def withDestination : List SourcePiece → Nat → String → List SourcePiece
  | [],_,_ => []
  | t :: ts,depth,prev =>
    let word := t.token.lexeme.toLower
    if depth == 0 && word == "into" && !["insert","merge"].contains prev then t :: ts else
    let depth := if ["(","["].contains word then depth + 1
      else if [")","]"].contains word then depth - 1 else depth
    withDestination ts depth word

/-- Redact only PL/pgSQL's INTO destination before checking the SQL statement.
INSERT INTO's relation remains part of its statement. -/
private def intoStep? (stored : String) (head : SourcePiece) (args : List SourcePiece)
    (dynamic : Bool) : Option Step := do
  let word := head.token.lexeme.toLower
  let search := if word == "with" then withDestination args 0 word
    else if ["insert","update","delete"].contains word then
      args.dropWhile (·.token.lexeme.toLower != "returning") else args
  let into :: tail := search.dropWhile (·.token.lexeme.toLower != "into") | none
  let dest := if tail.head?.any (·.token.lexeme.toLower == "strict") then tail.drop 1 else tail
  let mut ns : Array (Name × Option Name) := #[]
  let mut remaining := dest
  let mut stop := into.token.endOffset
  for _ in [:dest.length] do
    let target :: rest := remaining | none
    let field := rest.head?.any (·.token.lexeme == ".")
    let endToken ← if field then rest[1]? else some target
    let fieldName ← if field then (variable? endToken).map some else some none
    ns := ns.push (← variable? target,fieldName)
    stop := endToken.token.endOffset
    let rest := if field then rest.drop 2 else rest
    -- The compact operation does not encode a block-qualified record field.
    -- Never splice its final component back into the SQL operand.
    guard (!rest.head?.any (·.token.lexeme == "."))
    unless rest.head?.any (·.token.lexeme == ",") do break
    remaining := rest.drop 1
  guard (!ns.isEmpty)
  let start := if dynamic then head.token.endOffset else head.token.startOffset
  let before ← String.fromUTF8? (stored.toUTF8.extract start into.token.startOffset)
  let after ← String.fromUTF8? (stored.toUTF8.extract stop (← args.getLast?).token.endOffset)
  let names := ns.toList.map Prod.fst
  if ns.any (·.2.isSome) then
    guard (!dynamic)
    return ⟨.fieldInto ns.toList,before ++ " " ++ after⟩
  return ⟨if dynamic then .executeInto names else .queryInto names,before ++ " " ++ after⟩

private def cursorStep? (stored : String) (name : SourcePiece) (args : List SourcePiece)
    (looping : Bool) : Option Step := do
  let (ref,args) ← if args.head?.any (·.token.lexeme == ".") then do
      let field ← args[1]?
      pure (CursorRef.mk (some (← cursorName? name)) (← cursorName? field),args.drop 2)
    else pure (CursorRef.mk none (← cursorName? name),args)
  if args.isEmpty then return ⟨.boundCursor ref looping [],""⟩
  let first :: rest := args | none
  if first.token.lexeme == "(" then
    let last ← rest.getLast?
    guard (last.token.lexeme == ")")
    let sql ← String.fromUTF8? (stored.toUTF8.extract first.token.endOffset last.token.startOffset)
    let mut names := #[]
    let mut values := #[]
    for arg in ← expressions? sql do
      let scanned ← (PostgresGrammar.lex arg).toOption
      if scanned.pieces[1]?.any (·.token.lexeme == ":=") then
        names := names.push (some (← variable? (← scanned.pieces.head?)))
        let eq ← scanned.pieces[1]?
        values := values.push (← String.fromUTF8? (arg.toUTF8.extract eq.token.endOffset arg.utf8ByteSize))
      else
        names := names.push none
        values := values.push arg
    return ⟨.boundCursor ref looping names.toList,String.intercalate "," values.toList⟩
  guard (!looping && ref.label.isNone)
  let pivot :: body := args.dropWhile (·.token.lexeme.toLower != "for") | none
  let dynamic := body.head?.any (·.token.lexeme.toLower == "execute")
  let start ← if dynamic then body.head? else some pivot
  let sql ← String.fromUTF8? (stored.toUTF8.extract start.token.endOffset (← body.getLast?).token.endOffset)
  return ⟨if dynamic then .openDynamic ref.name else .openQuery ref.name,sql⟩

private def loopHeader? (stored : String) (head : SourcePiece) (pre : List SourcePiece)
    (pivot : SourcePiece) : Option (List Step) := do
  let between (a b : SourcePiece) := String.fromUTF8? (stored.toUTF8.extract a.token.endOffset b.token.startOffset)
  if head.token.lexeme.toLower == "while" then return [⟨.whileCondition,← between head pivot⟩]
  let targets := pre.takeWhile (·.token.lexeme.toLower != "in")
  let foreach := head.token.lexeme.toLower == "foreach"
  let ns ← names? (if foreach then targets.takeWhile (·.token.lexeme.toLower != "slice") else targets)
  let kw :: body := pre.drop targets.length | none
  if head.token.lexeme.toLower == "foreach" then
    let array ← body.head?
    guard (array.token.lexeme.toLower == "array")
    return [⟨.forEach ns,← between array pivot⟩]
  let first ← body.head?
  if first.token.lexeme.toLower == "execute" then return [⟨.forExecute ns,← between first pivot⟩]
  if let some dots := body.find? (·.token.lexeme == "..") then
    let start := if first.token.lexeme.toLower == "reverse" then first else kw
    let low ← between start dots
    if let some byTok := body.find? (fun p => p.token.startOffset > dots.token.endOffset && p.token.lexeme.toLower == "by") then
      return [⟨.rangeBound,low⟩,⟨.rangeBound,← between dots byTok⟩,⟨.rangeBound,← between byTok pivot⟩]
    return [⟨.rangeBound,low⟩,⟨.rangeBound,← between dots pivot⟩]
  if body[1]?.any (·.token.lexeme == ".") ||
      (body.tail.isEmpty || body[1]?.any (·.token.lexeme == "(")) &&
      !["select","with","values","explain","table"].contains first.token.lexeme.toLower then
    return [← cursorStep? stored first body.tail true]
  return [⟨.forRows ns,← between kw pivot⟩]

/-- The last datum precedes FETCH's INTO or the command terminator.
Only the cursor slot in the SQL utility grammar needs translation.
Keep all count expression bytes and the original qualifier separately. -/
private def cursorTail? (stored : String) (head : SourcePiece) (args : List SourcePiece) :
    Option (CursorRef × List SourcePiece × String) := do
  let last :: rest := args.reverse | none
  let n ← cursorName? last
  let (label,start,rev) ← if rest.head?.any (·.token.lexeme == ".") then do
      let blockName ← rest[1]?
      pure (some (← cursorName? blockName),blockName,rest.drop 2)
    else pure (none,last,rest)
  let text ← String.fromUTF8? (stored.toUTF8.extract head.token.startOffset start.token.startOffset)
  let spelling := if label.isSome || (TypedTokens.colId last).toOption.isNone then
      "\"" ++ n.replace "\"" "\"\"" ++ "\""
    else last.token.lexeme
  return (⟨label,n⟩,rev.reverse,text ++ spelling)

private def command? (stored : String) (head : SourcePiece) (args : List SourcePiece) : Option Step := do
  let word := head.token.lexeme.toLower
  if args.head?.any (fun p => [":=","="].contains p.token.lexeme) then
    let command ← String.fromUTF8? (stored.toUTF8.extract head.token.startOffset (← args.getLast?).token.endOffset)
    return ⟨.assignment (← variable? head) false,command⟩
  if ["commit","rollback"].contains word &&
      [[],["and","chain"],["and","no","chain"]].contains (args.map (·.token.lexeme.toLower)) then return ⟨.transaction,""⟩
  if word == "get" then
    let _ :: entries := args.dropWhile (·.token.lexeme.toLower != "diagnostics") | none
    let items := entries.splitOnP (·.token.lexeme == ",")
    let ns ← items.mapM (fun item => do variable? (← item.head?))
    let stacked := args.head?.any (·.token.lexeme.toLower == "stacked")
    let area := items.all fun item => item.getLast?.any fun p =>
      PLDiagnostic.all.any fun k => k.keyword == p.token.lexeme.toLower && PLpgSQL.diagnosticArea stacked k
    return ⟨.diagnostic ns area,""⟩
  if word == "raise" then return ← raiseStep? stored args
  if word == "null" && args.isEmpty then return ⟨.skip,""⟩
  if word == "return" && args.isEmpty then return ⟨.returnVoid,""⟩
  let last ← args.getLast?
  let sql ← String.fromUTF8? (stored.toUTF8.extract head.token.endOffset last.token.endOffset)
  if word == "perform" then return ⟨.perform,"SELECT" ++ sql⟩
  if word == "assert" then return ⟨.assertion (← expressions? sql).length,sql⟩
  if word == "execute" then
    if args.any (fun p => p.token.lexeme.toLower == "into") then return ← intoStep? stored head args true
    return ⟨.execute,sql⟩
  if word == "call" then return ⟨.call,"CALL" ++ sql⟩
  if word == "return" then
    let first ← args.head?
    let keyword := first.token.lexeme.toLower
    if keyword == "next" && args.length == 1 then return ⟨.returnNextOutputs,""⟩
    if ["next","query"].contains keyword then
      if keyword == "query" && args[1]?.any (·.token.lexeme.toLower == "execute") then
        let cmd ← args[1]?
        return ⟨.returnExecute,← String.fromUTF8? (stored.toUTF8.extract cmd.token.endOffset last.token.endOffset)⟩
      let operand ← String.fromUTF8? (stored.toUTF8.extract first.token.endOffset last.token.endOffset)
      return ⟨if keyword == "next" then .returnNext else .returnQuery,operand⟩
    return ⟨.returnValue,sql⟩
  let command ← String.fromUTF8? (stored.toUTF8.extract head.token.startOffset last.token.endOffset)
  if word == "open" then return ← cursorStep? stored (← args.head?) args.tail false
  if ["move","close"].contains word then
    let (ref,_,text) ← cursorTail? stored head args
    return ⟨.moveCursor ref,text⟩
  if word == "fetch" then
    let pre := args.takeWhile (·.token.lexeme.toLower != "into")
    let (ref,direction,fetch) ← cursorTail? stored head pre
    let ns ← names? (args.drop (pre.length + 1))
    let multiple := match direction.map (·.token.lexeme.toLower) with
      | [] => false
      | dir :: rest =>
        if ["forward","backward"].contains dir then !rest.head?.any (["from","in"].contains ·)
        else !["next","prior","first","last","absolute","relative","from","in"].contains dir
    return ⟨.fetchCursor ref ns multiple,fetch⟩
  if word == "with" && (withDestination args 0 word).isEmpty then return ⟨.mutation,command⟩
  if ["select","with"].contains word then return ← intoStep? stored head args false
  if ["insert","update","delete"].contains word then
    if args.dropWhile (·.token.lexeme.toLower != "returning") |>.any (·.token.lexeme.toLower == "into") then
      return ← intoStep? stored head args false
    return ⟨.mutation,command⟩
  if ["create","alter","drop","grant","revoke","deallocate","truncate","set","reset","analyze","merge","lock","comment","refresh"].contains word then
    return ⟨.utility,command⟩
  let target ← variable? head
  let field := args.head?.any (·.token.lexeme == ".")
  guard (args[if field then 2 else 0]?.any fun p => [":=","=","["].contains p.token.lexeme)
  return ⟨.assignment target field,command⟩

private def nestedDecl? (stored : String) (tokens : List SourcePiece) : Option Step := do
  let name :: ty :: rest := tokens | none
  if ty.token.lexeme.toLower == "cursor" then
    let n ← cursorName? name
    let pivot ← rest.find? (fun p => ["for","is"].contains p.token.lexeme.toLower)
    let query ← String.fromUTF8? (stored.toUTF8.extract pivot.token.endOffset (← rest.getLast?).token.endOffset)
    return ⟨.localCursor n,query⟩
  let n ← variable? name
  let record := ty.token.lexeme.toLower == "record"
  guard (record || ["int","integer"].contains ty.token.lexeme.toLower)
  if rest.isEmpty then return ⟨.shadow n record false,""⟩
  let eq ← rest.head?
  guard (!record && ["default","=",":="].contains eq.token.lexeme.toLower)
  let sql ← String.fromUTF8? (stored.toUTF8.extract eq.token.endOffset (← rest.getLast?).token.endOffset)
  return ⟨.shadow n false true,sql⟩

private def handlerStep? (text : String) : Option Step := do
  let pieces := (← (PostgresGrammar.lex text).toOption).pieces
  let conditions ← (pieces.splitOnP (·.token.lexeme.toLower == "or")).mapM fun
    | [p] => do
      let n ← variable? p
      return if n == "others" then PLCondition.others else .named n
    | [kind,code] => do
      guard (kind.token.lexeme.toLower == "sqlstate")
      return .sqlstate (← code.value?)
    | _ => none
  return ⟨handlerOp conditions,""⟩

/-- A semicolon ends the innermost command, so nested IF and ELSE
prefixes can occur before it. The separate programForm equation requires
the same branch boundaries in both typed readings of the body. -/
private def chunk? (stored : String) : Nat → List SourcePiece → Option (List Step)
  | 0, _ => none
  | _+1, [] => some []
  | fuel + 1, head :: args => do
    match head.token.lexeme.toLower with
    | "<<" =>
      guard (args[1]?.any (·.token.lexeme == ">>"))
      return ← chunk? stored fuel (args.drop 2)
    | "declare" => return [← nestedDecl? stored args]
    | "case" =>
      let pivot :: rest := args.dropWhile (·.token.lexeme.toLower != "when") | none
      let sql ← String.fromUTF8? (stored.toUTF8.extract head.token.endOffset pivot.token.startOffset)
      return ⟨.caseValue,sql⟩ :: (← chunk? stored fuel (pivot :: rest))
    | "if" | "elsif" | "elseif" =>
      let pivot :: rest := args.dropWhile (·.token.lexeme.toLower != "then") | none
      let sql ← String.fromUTF8? (stored.toUTF8.extract head.token.endOffset pivot.token.startOffset)
      return ⟨if head.token.lexeme.toLower == "if" then .branch else .elsif,sql⟩ :: (← chunk? stored fuel rest)
    | "else" => return ⟨.otherwise,""⟩ :: (← chunk? stored fuel args)
    | "begin" => return ⟨.beginBlock,""⟩ :: (← chunk? stored fuel args)
    | "exception" | "when" =>
      let pivot :: rest := args.dropWhile (·.token.lexeme.toLower != "then") | none
      let first := head.token.lexeme.toLower == "exception"
      let marker ← if first then args.head? else some head
      guard (marker.token.lexeme.toLower == "when")
      let sql ← String.fromUTF8? (stored.toUTF8.extract marker.token.endOffset pivot.token.startOffset)
      let step ← if first then handlerStep? sql else some ⟨.caseArm,sql⟩
      return step :: (← chunk? stored fuel rest)
    | "loop" => return ⟨.loopStart none,""⟩ :: (← chunk? stored fuel args)
    | "while" | "for" | "foreach" =>
      let pre := args.takeWhile (·.token.lexeme.toLower != "loop")
      let pivot :: rest := args.drop pre.length | none
      let checks ← loopHeader? stored head pre pivot
      let created ← match checks.head? with
        | some ⟨.rangeBound,_⟩ => do pure (some (← variable? (← pre.head?),false))
        | some ⟨.boundCursor _ true _,_⟩ => do pure (some (← variable? (← pre.head?),true))
        | _ => pure none
      let written := if created.isSome then pre.head?.map (·.token.lexeme) |>.getD "" else ""
      return checks ++ [⟨.loopStart created,written⟩] ++ (← chunk? stored fuel rest)
    | "continue" | "exit" =>
      if args.isEmpty then return [⟨.transfer,""⟩]
      let test ← args.head?
      guard (test.token.lexeme.toLower == "when")
      let sql ← String.fromUTF8? (stored.toUTF8.extract test.token.endOffset (← args.getLast?).token.endOffset)
      return [⟨.transferWhen,sql⟩]
    | "end" =>
      if args.isEmpty then return [⟨.endBlock,""⟩]
      if args.map (·.token.lexeme.toLower) == ["loop"] then return [⟨.loopEnd,""⟩]
      if args.map (·.token.lexeme.toLower) == ["case"] then return [⟨.endCase,""⟩]
      if args.length == 1 && (← args.head?).token.lexeme.toLower != "if" then return [⟨.endBlock,""⟩]
      guard (args.map (·.token.lexeme.toLower) == ["if"])
      return [⟨.endBranch,""⟩]
    | _ => return [← command? stored head args]

/-- The typed parser lowers each ELSIF into a nested ELSE IF. Track
the number of lowered branches closed by each written END IF. -/
private def branches? (steps : List Step) : Option (List Step) := do
  let mut close : List Nat := []
  let mut output := #[]
  let mut cases : List Bool := []
  for step in steps do
    match step.op with
    | .beginBlock => cases := false :: cases; output := output.push step
    | .caseValue => cases := true :: cases; output := output.push step
    | .endCase | .endBlock => cases := cases.tail; output := output.push step
    | .caseArm =>
      -- WHEN introduces either a CASE operand or a further exception arm.
      let next ← if cases.headD false then some step else handlerStep? step.sql
      output := output.push next
    | .branch =>
      close := 1 :: close
      output := output.push step
    | .elsif =>
      let count :: outer := close | none
      close := (count + 1) :: outer
      output := (output.push ⟨.otherwise,""⟩).push ⟨.branch,step.sql⟩
    | .endBranch =>
      let count :: outer := close | none
      close := outer
      output := output ++ Array.replicate count step
    | _ => output := output.push step
  guard close.isEmpty
  return output.toList

/-- Each nonempty operand has the same raw entry point used by pl_gram.y's
PL/pgSQL statement actions. A relation catalog is unnecessary. -/
structure RawOperand (mode : RawParseMode) (sql : String) where
  grammar : ModeParsed mode sql
  actions : ReductionErrors.first grammar.lexical.pieces grammar.fragmentTree = none

structure RawArguments (text : String) (count : Nat) where
  args : List String
  split : expressions? text = some args
  arity : args.length = count
  checked : ∀ arg ∈ args, Nonempty (RawOperand .plpgsqlExpr arg)

/-- EXECUTE compiles the query expression and every USING expression, but
leaves the resulting command text for runtime. -/
def dynamicArgs? (text : String) : Option (List String) := do
  let scanned ← (PostgresGrammar.lex text).toOption
  if let some pivot := scanned.pieces.find? (·.token.lexeme.toLower == "using") then
    let query ← String.fromUTF8? (text.toUTF8.extract 0 pivot.token.startOffset)
    let tail ← String.fromUTF8? (text.toUTF8.extract pivot.token.endOffset text.utf8ByteSize)
    return query :: (← expressions? tail)
  return [text]

structure RawDynamic (text : String) where
  args : List String
  split : dynamicArgs? text = some args
  checked : ∀ arg ∈ args, Nonempty (RawOperand .plpgsqlExpr arg)

/-- FETCH offsets and MOVE counts use the PL expression entry point.
In this projection the last token names the cursor, so the preceding
FROM or IN delimits the count even when a nested expression contains
one of those keywords. A bare direction or ALL stays a utility command. -/
def cursorOperand? (text : String) : Option (RawParseMode × String) := do
  let scanned ← (PostgresGrammar.lex text).toOption
  let head :: args := scanned.pieces | none
  if ["move","fetch"].contains head.token.lexeme.toLower then
    if let _ :: pivot :: rev := args.reverse then
      if ["in","from"].contains pivot.token.lexeme.toLower then
        let dir :: rest := rev.reverse | return (.default,text)
        let word := dir.token.lexeme.toLower
        if ["next","prior","first","last","all"].contains word then return (.default,text)
        let directed := ["forward","backward"].contains word
        if directed && (rest.isEmpty || rest.head?.any (·.token.lexeme.toLower == "all")) then
          return (.default,text)
        let offset := directed || ["absolute","relative"].contains word
        let start := if offset then dir.token.endOffset else head.token.endOffset
        let sql ← String.fromUTF8? (text.toUTF8.extract start pivot.token.startOffset)
        return (.plpgsqlExpr,sql)
  return (.default,text)

structure RawCursor (text : String) where
  mode : RawParseMode
  sql : String
  split : cursorOperand? text = some (mode,sql)
  checked : RawOperand mode sql

inductive StepValid (result : RoutineResult) : Step → Prop where
  | boundCursor (raw : RawArguments sql args.length) : StepValid result ⟨.boundCursor n looping args,sql⟩
  | openQuery (raw : RawOperand .default sql) : StepValid result ⟨.openQuery n,sql⟩
  | openDynamic (raw : RawDynamic sql) : StepValid result ⟨.openDynamic n,sql⟩
  | moveCursor (raw : RawCursor sql) : StepValid result ⟨.moveCursor n,sql⟩
  | fetchCursor (raw : RawCursor sql) : StepValid result ⟨.fetchCursor n ns false,sql⟩
  | forEach (raw : RawOperand .plpgsqlExpr sql) : StepValid result ⟨.forEach ns,sql⟩
  | fieldInto (raw : RawOperand .default sql) : StepValid result ⟨.fieldInto ns,sql⟩
  | localCursor (raw : RawOperand .default sql) : StepValid result ⟨.localCursor n,sql⟩
  | shadow : StepValid result ⟨.shadow n r false,""⟩
  | shadowDefault (raw : RawOperand .plpgsqlExpr sql) : StepValid result ⟨.shadow n false true,sql⟩
  | caseValue (raw : RawOperand .plpgsqlExpr sql) : StepValid result ⟨.caseValue,sql⟩
  | caseArm (raw : RawOperand .plpgsqlExpr sql) : StepValid result ⟨.caseArm,sql⟩
  | endCase : StepValid result ⟨.endCase,""⟩
  | beginBlock : StepValid result ⟨.beginBlock,""⟩
  | endBlock : StepValid result ⟨.endBlock,""⟩
  | handler : StepValid result ⟨.handler,""⟩
  | diagnostic : StepValid result ⟨.diagnostic ns true,""⟩
  | richRaise (raw : RawArguments sql count) : StepValid result ⟨.richRaise count,sql⟩
  | transaction : StepValid result ⟨.transaction,""⟩
  | branch (raw : RawOperand .plpgsqlExpr sql) : StepValid result ⟨.branch,sql⟩
  | otherwise : StepValid result ⟨.otherwise,""⟩
  | endBranch : StepValid result ⟨.endBranch,""⟩
  | utility (raw : RawOperand .default sql) : StepValid result ⟨.utility,sql⟩
  | queryInto (raw : RawOperand .default sql) : StepValid result ⟨.queryInto ns,sql⟩
  | forRows (raw : RawOperand .default sql) : StepValid result ⟨.forRows ns,sql⟩
  | executeInto (raw : RawDynamic sql) : StepValid result ⟨.executeInto ns,sql⟩
  | forExecute (raw : RawDynamic sql) : StepValid result ⟨.forExecute ns,sql⟩
  | whileCondition (raw : RawOperand .plpgsqlExpr sql) : StepValid result ⟨.whileCondition,sql⟩
  | rangeBound (raw : RawOperand .plpgsqlExpr sql) : StepValid result ⟨.rangeBound,sql⟩
  | initializer (raw : RawOperand .plpgsqlExpr sql) : StepValid result ⟨.initializer,sql⟩
  | loopStart : StepValid result ⟨.loopStart binding,written⟩
  | loopEnd : StepValid result ⟨.loopEnd,""⟩
  | transfer : StepValid result ⟨.transfer,""⟩
  | transferWhen (raw : RawOperand .plpgsqlExpr sql) : StepValid result ⟨.transferWhen,sql⟩
  | returnOutputs (output : result = .inferredOutput ∨ ∃ fields, result = .table fields) :
      StepValid result ⟨.returnVoid,""⟩
  | returnNextOutputs (output : result = .table fields) : StepValid result ⟨.returnNextOutputs,""⟩
  | tableQuery (output : result = .table fields) (raw : RawOperand .default sql) :
      StepValid result ⟨.returnQuery,sql⟩
  | tableExecute (output : result = .table fields) (raw : RawDynamic sql) :
      StepValid result ⟨.returnExecute,sql⟩
  | mutation (raw : RawOperand .default sql) : StepValid result ⟨.mutation,sql⟩
  | assignment (raw : RawOperand (if field then .plpgsqlAssign2 else .plpgsqlAssign1) sql) :
      StepValid result ⟨.assignment target field,sql⟩
  | skip : StepValid result ⟨.skip,""⟩
  | perform (raw : RawOperand .default sql) : StepValid result ⟨.perform,sql⟩
  | assertion (raw : RawArguments sql count) (arity : count = 1 ∨ count = 2) :
      StepValid result ⟨.assertion count,sql⟩
  | raiseMessage (raw : RawArguments sql count) (arity : PLpgSQL.formatSlots msg.toList = count) :
      StepValid result ⟨.raiseMessage msg count,sql⟩
  | rethrow : StepValid result ⟨.rethrow,""⟩
  | execute (raw : RawDynamic sql) : StepValid result ⟨.execute,sql⟩
  | returnExecute (set : result = .setOf t) (raw : RawDynamic sql) :
      StepValid result ⟨.returnExecute,sql⟩
  | call (raw : RawOperand .default sql) : StepValid result ⟨.call,sql⟩
  | returnNext (set : result = .setOf t) (raw : RawOperand .plpgsqlExpr sql) : StepValid result ⟨.returnNext,sql⟩
  | returnQuery (set : result = .setOf t) (raw : RawOperand .default sql) : StepValid result ⟨.returnQuery,sql⟩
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

private def checkArgs : (args : List String) → Except SelectContract.Failure
    (PLift (∀ arg ∈ args, Nonempty (RawOperand .plpgsqlExpr arg)))
  | [] => pure ⟨by simp⟩
  | arg :: rest => do
    let head ← raw .plpgsqlExpr arg
    let ⟨tail⟩ ← checkArgs rest
    return ⟨by
      intro text occurs
      rcases List.mem_cons.mp occurs with rfl | member
      · exact ⟨head⟩
      · exact tail _ member⟩

private def rawArgs (sql : String) (count : Nat) : Except SelectContract.Failure (RawArguments sql count) := do
  match split : expressions? sql with
  | some args =>
    if arity : args.length = count then return ⟨args,split,arity,(← checkArgs args).down⟩
    throw outside
  | none => throw outside

private def rawDynamic (text : String) : Except SelectContract.Failure (RawDynamic text) := do
  match split : dynamicArgs? text with
  | some args => return ⟨args,split,(← checkArgs args).down⟩
  | none => throw outside

private def rawCursor (text : String) : Except SelectContract.Failure (RawCursor text) := do
  match split : cursorOperand? text with
  | some (mode,sql) => return ⟨mode,sql,split,← raw mode sql⟩
  | none => throw outside

private def checkStep (r : RoutineResult) : (s : Step) → Except SelectContract.Failure (PLift (StepValid r s))
  | ⟨.boundCursor _ _ args,text⟩ => do return ⟨.boundCursor (← rawArgs text args.length)⟩
  | ⟨.openQuery _,text⟩ => do return ⟨.openQuery (← raw .default text)⟩
  | ⟨.openDynamic _,text⟩ => do return ⟨.openDynamic (← rawDynamic text)⟩
  | ⟨.moveCursor _,text⟩ => do return ⟨.moveCursor (← rawCursor text)⟩
  | ⟨.fetchCursor _ _ true,_⟩ => throw (SelectContract.invalid "postgresql.0A000" "FETCH cannot return multiple rows")
  | ⟨.fetchCursor _ _ false,text⟩ => do return ⟨.fetchCursor (← rawCursor text)⟩
  | ⟨.forEach _,text⟩ => do return ⟨.forEach (← raw .plpgsqlExpr text)⟩
  | ⟨.fieldInto _,text⟩ => do return ⟨.fieldInto (← raw .default text)⟩
  | ⟨.localCursor _,text⟩ => do return ⟨.localCursor (← raw .default text)⟩
  | ⟨.shadow _ _ false,text⟩ => if h : text = "" then .ok ⟨h ▸ .shadow⟩ else .error outside
  | ⟨.shadow _ false true,text⟩ => do return ⟨.shadowDefault (← raw .plpgsqlExpr text)⟩
  | ⟨.shadow _ true true,_⟩ => throw outside
  | ⟨.caseValue,text⟩ => do return ⟨.caseValue (← raw .plpgsqlExpr text)⟩
  | ⟨.caseArm,text⟩ => do return ⟨.caseArm (← raw .plpgsqlExpr text)⟩
  | ⟨.endCase,text⟩ => if h : text = "" then .ok ⟨h ▸ .endCase⟩ else .error outside
  | ⟨.beginBlock,text⟩ => if h : text = "" then .ok ⟨h ▸ .beginBlock⟩ else .error outside
  | ⟨.endBlock,text⟩ => if h : text = "" then .ok ⟨h ▸ .endBlock⟩ else .error outside
  | ⟨.handler,text⟩ => if h : text = "" then .ok ⟨h ▸ .handler⟩ else .error outside
  | ⟨.diagnostic _ false,_⟩ => throw (SelectContract.invalid "postgresql.42601" "Item not allowed in this diagnostics area")
  | ⟨.diagnostic _ true,text⟩ => if h : text = "" then .ok ⟨h ▸ .diagnostic⟩ else .error outside
  | ⟨.richRaise n,text⟩ => do return ⟨.richRaise (← rawArgs text n)⟩
  | ⟨.transaction,text⟩ => if h : text = "" then .ok ⟨h ▸ .transaction⟩ else .error outside
  | ⟨.elsif,_⟩ => .error outside
  | ⟨.branch,text⟩ => do return ⟨.branch (← raw .plpgsqlExpr text)⟩
  | ⟨.otherwise,text⟩ => if h : text = "" then .ok ⟨h ▸ .otherwise⟩ else .error outside
  | ⟨.endBranch,text⟩ => if h : text = "" then .ok ⟨h ▸ .endBranch⟩ else .error outside
  | ⟨.utility,text⟩ => do return ⟨.utility (← raw .default text)⟩
  | ⟨.queryInto _,text⟩ => do return ⟨.queryInto (← raw .default text)⟩
  | ⟨.forRows _,text⟩ => do return ⟨.forRows (← raw .default text)⟩
  | ⟨.executeInto _,text⟩ => do return ⟨.executeInto (← rawDynamic text)⟩
  | ⟨.forExecute _,text⟩ => do return ⟨.forExecute (← rawDynamic text)⟩
  | ⟨.whileCondition,text⟩ => do return ⟨.whileCondition (← raw .plpgsqlExpr text)⟩
  | ⟨.rangeBound,text⟩ => do return ⟨.rangeBound (← raw .plpgsqlExpr text)⟩
  | ⟨.initializer,text⟩ => do return ⟨.initializer (← raw .plpgsqlExpr text)⟩
  | ⟨.loopStart _,_⟩ => .ok ⟨.loopStart⟩
  | ⟨.loopEnd,text⟩ => if h : text = "" then .ok ⟨h ▸ .loopEnd⟩ else .error outside
  | ⟨.transfer,text⟩ => if h : text = "" then .ok ⟨h ▸ .transfer⟩ else .error outside
  | ⟨.transferWhen,text⟩ => do return ⟨.transferWhen (← raw .plpgsqlExpr text)⟩
  | ⟨.returnNextOutputs,text⟩ => do
    if h : text = "" then
      match hr : r with
      | .table _ => return ⟨h ▸ .returnNextOutputs hr⟩
      | .setOf _ => throw (invalid "42601")
      | _ => throw (invalid "42804")
    throw outside
  | ⟨.mutation,text⟩ => do return ⟨.mutation (← raw .default text)⟩
  | ⟨.assignment _ field,text⟩ => do
    return ⟨.assignment (← raw (if field then .plpgsqlAssign2 else .plpgsqlAssign1) text)⟩
  | ⟨.skip,text⟩ => if h : text = "" then .ok ⟨h ▸ .skip⟩ else .error outside
  | ⟨.perform,text⟩ => do return ⟨.perform (← raw .default text)⟩
  | ⟨.assertion count,text⟩ => do
    if arity : count = 1 ∨ count = 2 then return ⟨.assertion (← rawArgs text count) arity⟩
    throw outside
  | ⟨.raiseMessage msg count,text⟩ => do
    let args ← rawArgs text count
    if arity : PLpgSQL.formatSlots msg.toList = count then return ⟨.raiseMessage args arity⟩
    throw (SelectContract.invalid "postgresql.42601" "RAISE argument count differs from its format string")
  | ⟨.badState,_⟩ => throw (SelectContract.invalid "postgresql.42601" "Invalid PL/pgSQL SQLSTATE")
  | ⟨.unknownCondition,_⟩ => throw (SelectContract.invalid "postgresql.42704" "Unrecognized exception condition")
  | ⟨.rethrow,text⟩ => if h : text = "" then .ok ⟨h ▸ .rethrow⟩ else .error outside
  | ⟨.execute,text⟩ => do return ⟨.execute (← rawDynamic text)⟩
  | ⟨.returnExecute,text⟩ => do
    match h : r with
    | .table _ => return ⟨.tableExecute h (← rawDynamic text)⟩
    | .setOf _ => return ⟨.returnExecute h (← rawDynamic text)⟩
    | _ => throw (invalid "42804")
  | ⟨.call,text⟩ => do return ⟨.call (← raw .default text)⟩
  | ⟨.returnNext,text⟩ => do
    match h : r with
    | .setOf _ => return ⟨.returnNext h (← raw .plpgsqlExpr text)⟩
    | _ => throw (invalid "42804")
  | ⟨.returnQuery,text⟩ => do
    match h : r with
    | .table _ => return ⟨.tableQuery h (← raw .default text)⟩
    | .setOf _ => return ⟨.returnQuery h (← raw .default text)⟩
    | _ => throw (invalid "42804")
  | ⟨.returnValue,text⟩ => do
    match h : r with
    | .scalar _ => return ⟨.returnValue h (← raw .plpgsqlExpr text)⟩
    | .procedure => throw (invalid "42601")
    | .voidFunction | .setOf _ | .inferredOutput | .table _ => throw (invalid "42804")
  | ⟨.returnVoid,text⟩ => do
    if h : text = "" then
      match result : r with
      | .procedure => return ⟨h ▸ .returnVoid (.inl result)⟩
      | .voidFunction => return ⟨h ▸ .returnVoid (.inr (.inl result))⟩
      | .setOf t => return ⟨h ▸ .returnVoid (.inr (.inr ⟨t,result⟩))⟩
      | .scalar _ => throw (invalid "42601")
      | .inferredOutput => return ⟨h ▸ .returnOutputs (.inl result)⟩
      | .table fields => return ⟨h ▸ .returnOutputs (.inr ⟨fields,result⟩)⟩
    throw outside

def checkSteps (r : RoutineResult) : (steps : List Step) → Except SelectContract.Failure (PLift (SequenceValid r steps))
  | [] => .ok ⟨.nil⟩
  | s :: rest => do return ⟨.cons (← checkStep r s).down (← checkSteps r rest).down⟩

/-- The server creates one positional alias for every parameter, including
OUT parameters and the implicit table columns, then adds their given names. -/
def tableColumns (d : RoutineDeclaration) : List (Name × DataType) :=
  match d.result with | .table columns => columns | _ => []

def argumentAliases (d : RoutineDeclaration) : List Name :=
  (List.range (d.arguments.length + (tableColumns d).length)).map (fun i => "$" ++ toString (i + 1)) ++
    d.arguments.filterMap (·.name) ++ (tableColumns d).map Prod.fst

structure CompileContext where
  result : RoutineResult
  variables : List Name
  records : List Name
  state : Option LanguageRoutineContract.State := none
  constants : List Name := []
  unbound : List Name := []
  cursors : List (Name × List Name) := []
  /-- A two-part name skips scalar variables during namespace lookup.
  Retain outer record bindings even when a scalar hides their bare names. -/
  fields : List (Name × Bool) := []
  routineName : Option Name := none

def inlineContext (state : Option LanguageRoutineContract.State := none) : CompileContext :=
  {result := .voidFunction, variables := ["found"], records := [], state}

/-- Composite variables can receive a whole row, but not an element of
a multi-target list or a GET DIAGNOSTICS value. Older catalog snapshots
without type categories only identify stock scalars and arrays. -/
private def recordOid? (s : LanguageRoutineContract.State) (oid : Nat) : Option Bool := do
  if oid == 2249 then return true
  if [16,17,18,19,20,21,23,25,26,700,701,1042,1043,1082,1083,1114,1184,1186,
      1700,1790,2950,3802].contains oid || s.types.any (·.arrayOid == some oid) then return false
  (← s.types.find? (·.oid == oid)).composite

/-- The compiler installs NEW and OLD only for a DML trigger. OUT parameters
select the bare RETURN rules, even with an explicit scalar result type. -/
def compileContext (state : Option LanguageRoutineContract.State) (d : RoutineDeclaration) : Option CompileContext := do
  let s ← state
  let (_,result,returnsSet) ← (LanguageRoutineContract.signature s d).toOption
  let hasOut := d.arguments.any (fun arg => [.inout,.output].contains arg.mode) || !(tableColumns d).isEmpty
  let mode := if result == 3838 then .voidFunction
    else if hasOut && returnsSet then .table (tableColumns d)
    else if hasOut && d.result != .procedure then .inferredOutput
    -- A visible domain named void is an ordinary scalar result. The
    -- grammar's bare VOID spelling does not fix its type identity.
    else if d.result == .voidFunction && result != 2278 then .scalar ⟨.named none "void",[]⟩
    else d.result
  let ps ← (LanguageRoutineContract.parameters s d).toOption
  let types := ps.layout.elim ps.inputs (·.allTypes)
  guard (types.all fun oid => (recordOid? s oid).isSome)
  let names := d.arguments.map (·.name) ++ (tableColumns d).map (some ·.1)
  let aliases (p : Nat → Bool) := types.zipIdx.flatMap fun (oid,i) =>
    if p oid then ("$" ++ toString (i+1)) :: names[i]?.join.toList else []
  let allRecords := (if result == 2279 then ["new","old"] else []) ++
    aliases (fun oid => recordOid? s oid == some true)
  let records := allRecords.filter (· != "found")
  let specials := if result == 2279 then ["tg_name","tg_when","tg_level","tg_op","tg_relid",
      "tg_relname","tg_table_name","tg_table_schema","tg_nargs","tg_argv"] else
    if result == 3838 then ["tg_event","tg_tag"] else []
  let variables := "found" :: specials ++ (argumentAliases d).filter (fun n => !records.contains n)
  return {result := mode, unbound := (aliases (· == 1790)).filter (· != "found"), variables, state, records,
          fields := allRecords.map (·,false), routineName := some d.name}

def CompileContext.target (c : CompileContext) (n : Name) (field : Bool := false) : Bool :=
  if field then c.fields.lookup n == some false
  else !c.constants.contains n && (c.records.contains n || c.variables.contains n)

def CompileContext.destinations (c : CompileContext) (ns : List Name) : Bool :=
  !ns.isEmpty && ns.length ≤ 1024 && ns.all (fun n => c.target n) &&
    (ns.length == 1 || !ns.any c.records.contains)

/-- A positional argument fills its source position, even after a named
argument. A later write to that slot is an error in pl_gram.y. -/
def cursorSlots (formals : List Name) (args : List (Option Name)) : Bool := Id.run do
  if args.length != formals.length then return false
  let ordered := List.zipWith (fun n slot => n.getD slot) args formals
  return ordered.all formals.contains && ordered.length == ordered.eraseDups.length

def CompileContext.writable (c : CompileContext) (step : Step) : Bool :=
  match step.op with
  | .assignment target field => c.target target field
  | .fieldInto ns => ns.length ≤ 1024 && ns.all (fun (n,f) => c.target n f.isSome && (f.isSome || !c.records.contains n))
  | .shadow .. | .localCursor _ => false
  | .diagnostic ns _ => ns.all (fun n => c.target n && !c.records.contains n)
  | .queryInto ns | .executeInto ns | .forRows ns | .forExecute ns | .forEach ns => c.destinations ns
  | .boundCursor ref _ args => (c.cursors.lookup ref.name).any (fun fs => cursorSlots fs args)
  | .openQuery name | .openDynamic name => c.unbound.contains name
  | .moveCursor ref => c.unbound.contains ref.name || (c.cursors.lookup ref.name).isSome
  | .fetchCursor ref ns _ => (c.unbound.contains ref.name || (c.cursors.lookup ref.name).isSome) && c.destinations ns
  | _ => true

private def CompileContext.hide (ctx : CompileContext) (name : Name) (record cursor : Bool) : CompileContext :=
  {ctx with
    fields := if record then (name,false) :: ctx.fields else ctx.fields
    variables := (if record then [] else [name]) ++ ctx.variables.filter (· != name)
    records := (if record then [name] else []) ++ ctx.records.filter (· != name)
    constants := ctx.constants.filter (· != name)
    unbound := ctx.unbound.filter (· != name)
    cursors := (if cursor then [(name,[])] else []) ++ ctx.cursors.filter (·.1 != name)}

private def CompileContext.targetError (ctx : CompileContext) (stored : String) (n : Name)
    (field scalar : Bool) : String := Id.run do
  if field then
    if stored.contains "<<" || ctx.routineName == some n then return ""
    match ctx.fields.lookup n with
    | some true => return "22005"
    | some false => return ""
    | none => return "42601"
  if ctx.constants.contains n then return "22005"
  if scalar && ctx.records.contains n then return "42601"
  if !ctx.variables.contains n && !ctx.records.contains n then return "42601"
  return ""

private def CompileContext.destinationError (ctx : CompileContext) (stored : String)
    (targets : List (Name × Option Name)) (diagnostic := false) : String := Id.run do
  let scalar := diagnostic || targets.length > 1
  for (n,field) in targets do
    if diagnostic && ctx.records.contains n then return "42601"
    let error := ctx.targetError stored n field.isSome scalar
    if !error.isEmpty || !ctx.target n field.isSome then return error
  return ""

private def CompileContext.cursorError (ctx : CompileContext) (n : Name) : String :=
  if (ctx.cursors.lookup n).isSome || ctx.unbound.contains n then ""
  else if ctx.variables.contains n || ctx.records.contains n then "42804" else "42601"

/-- The PL scanner resolves a visible datum before an unreserved
keyword inside GET. Look at the first command, since the program tree
erases the difference between GET and GET CURRENT. Comments or quoted
identifiers cannot introduce a keyword here. -/
def diagnosticKeywordsVisible (stored : String) (name : Name) : Bool := Id.run do
  if name == "diagnostics" then return false
  if name != "current" then return true
  let .ok raw := PostgresGrammar.lex stored | return false
  let _ :: command :: area :: _ := raw.pieces.dropWhile (·.token.lexeme.toLower != "begin")
    | return true
  return !(command.token.lexeme.toLower == "get" && area.token.lexeme.toLower == "current")

/-- A nested declaration hides the previous writable binding until END.
Bound cursor arguments and record-field visibility are also scope-local. -/
def scopeError? (stored : String) (initial : CompileContext) (steps : List Step) : Option (Nat × String) := Id.run do
  let mut ctx := initial
  let mut frames := []
  let mut pending := []
  let mut loops := 0
  for (step,i) in steps.zipIdx do
    -- Only the outer declaration frame is available to this projection.
    -- A record with the label's name would also change dotted lookup.
    if let some l := step.op.cursor?.bind (·.label) then
      if !frames.isEmpty || (ctx.fields.lookup l).isSome then return some (i,"")
    match step.op with
    | .shadow name .. | .localCursor name =>
      if pending.contains name then return some (i,"42601")
      if pending.isEmpty then frames := ctx :: frames
      pending := name :: pending
      let record := step.op matches .shadow _ true _
      if record && ctx.state.any (fun s => (LanguageRoutineContract.typeOid s ⟨.named none "record",[]⟩ [2249]).toOption != some 2249)
        then return some (i,"")
      let cursor := step.op matches .localCursor _
      ctx := ctx.hide name record cursor
    | .transfer | .transferWhen =>
      if loops == 0 then return some (i,"42601")
    | .loopStart binding =>
      loops := loops + 1
      if !pending.isEmpty then return some (i,"")
      frames := ctx :: frames
      -- Integer and bound-cursor FOR loops create implicit local bindings.
      -- Query and FOREACH loops assign to the already visible target.
      if let some (name,record) := binding then
        if loopKeyword step.sql && !ctx.variables.contains name && !ctx.records.contains name then
          return some (i,"42601")
        ctx := ctx.hide name record false
    | .handler =>
      -- The two implicit exception variables shadow any outer declarations.
      ctx := (ctx.hide "sqlstate" false false).hide "sqlerrm" false false
      ctx := {ctx with constants := "sqlstate" :: "sqlerrm" :: ctx.constants}
    | .beginBlock =>
      if pending.isEmpty then frames := ctx :: frames
      pending := []
    | .endBlock | .loopEnd =>
      if step.op == .loopEnd then
        if loops == 0 then return some (i,"")
        loops := loops - 1
      let saved :: rest := frames | return some (i,"")
      ctx := saved
      frames := rest
    | _ =>
      if !pending.isEmpty then return some (i,"")
      if let .diagnostic [name] true := step.op then
        if i == 0 && (ctx.variables.contains name || ctx.records.contains name) &&
            !diagnosticKeywordsVisible stored name then return some (i,"42601")
      if !ctx.writable step then
        let code := match step.op with
          | .assignment n field => ctx.targetError stored n field false
          | .diagnostic ns _ => ctx.destinationError stored (ns.map (·,none)) true
          | .fieldInto ns => ctx.destinationError stored ns
          | .queryInto ns | .executeInto ns | .forRows ns | .forExecute ns | .forEach ns =>
            ctx.destinationError stored (ns.map (·,none))
          | .boundCursor ref looping _ =>
            if looping || (ctx.cursorError ref.name).isEmpty then "42601" else ctx.cursorError ref.name
          | .openQuery n | .openDynamic n =>
            if (ctx.cursors.lookup n).isSome then "42601" else ctx.cursorError n
          | .moveCursor ref => ctx.cursorError ref.name
          | .fetchCursor ref targets _ =>
            let error := ctx.cursorError ref.name
            if error.isEmpty then ctx.destinationError stored (targets.map (·,none)) else error
          | _ => ""
        return some (i,code)
  if loops == 0 && frames.isEmpty && pending.isEmpty then return none
  return some (steps.length,"")

/-- Separate DECLARE and executable chunks using grammar tokens. The outer
body and each declaration still come from the original decoded AS string. -/
structure SourceBlock where
  declarations : List (List SourcePiece)
  steps : List Step

def sourceBlock? (stored : String) : Option SourceBlock := do
  let scanned ← (PostgresGrammar.lex stored).toOption
  let semi (p : SourcePiece) := TypedTokens.kind p "';'"
  let pieces := if scanned.pieces.getLast?.any semi then scanned.pieces.dropLast else scanned.pieces
  let pieces := if pieces.head?.any (·.token.lexeme == "#") then
      pieces.dropWhile (fun p => !["begin","declare"].contains p.token.lexeme.toLower) else pieces
  -- Canonical routine SQL encloses DECLARE in one extra BEGIN/END block.
  let pieces := if pieces.head?.any (·.token.lexeme.toLower == "begin") &&
      pieces[1]?.any (fun p => ["declare","<<"].contains p.token.lexeme.toLower) &&
      pieces.reverse[1]?.any semi then pieces.tail.dropLast.dropLast else pieces
  let pieces := if pieces.head?.any (·.token.lexeme == "<<") then
      let body := pieces.drop 3
      if body.getLast?.any (·.token.lexeme.toLower == "end") then body else body.dropLast
    else pieces
  let first :: rest := pieces | none
  let decl := first.token.lexeme.toLower == "declare"
  let (declarations,commands) ← if decl then do
    let chunks := rest.splitOnP semi
    let before := chunks.takeWhile fun chunk => !chunk.head?.any (·.token.lexeme.toLower == "begin")
    let body ← (chunks.drop before.length).head?
    let head ← body.head?
    pure (before,pieces.dropWhile (·.token.startOffset < head.token.startOffset))
    else pure ([],pieces)
  let head :: body := commands | none
  guard (head.token.lexeme.toLower == "begin" && (← body.getLast?).token.lexeme.toLower == "end")
  let cmds := body.dropLast
  if cmds.isEmpty then return ⟨declarations,[]⟩
  let groups := cmds.splitOnP semi
  let groups := if cmds.getLast?.any semi then groups.dropLast else groups
  let mut declaring := false
  let mut chunks := #[]
  for tokens in groups do
    if declaring && !tokens.head?.any (·.token.lexeme.toLower == "begin") then
      chunks := chunks.push (← nestedDecl? stored tokens)
    else
      let steps ← chunk? stored tokens.length tokens
      declaring := steps.getLast?.any (fun t => t.op matches .shadow .. | .localCursor _)
      chunks := chunks ++ steps.toArray
  return ⟨declarations, ← branches? chunks.toList⟩

def peel (block : PLProgram) : List PLDeclaration × PLProgram :=
  match block.core with
  | .declared ds body .done | .namedBlock _ ds body .done => (ds,body)
  | .handled ds body hs .done => (ds,.handled [] body hs .done)
  | _ => ([],block)

/-- A local type is resolved during compilation. With no catalog, the stock
profile only recognizes the concrete scalar input types. -/
def localRecord? (c : CompileContext) (ty : DataType) : Option Bool := do
  if let some s := c.state then
    let oid ← (LanguageRoutineContract.typeOid s ty [2249]).toOption
    return ← recordOid? s oid
  guard (SelectContract.DataTypeWellFormed ty)
  if ty.name == .named none "record" then return true
  guard (SelectContract.concreteType ty).isSome
  return false

structure LocalBinding where
  name : Name
  record : Bool
  constant : Bool
  initializer : Option Step
  cursor : Option (List Name) := none
  unbound : Bool := false

/-- Resolve the first pg_class name before reading any row descriptor.
A partial projection of visible relations cannot skip a shadowing table. -/
private def declarationTable? (c : CompileContext) (ns : Option Name) (table : Name) :
    Option LanguageRoutineContract.DeclarationRelation := do
  let s ← c.state
  let names ← s.visibleRelations
  let schema ← s.searchPath.find? fun path =>
    ns.all (· == path) && names.contains (path,table)
  s.declarationRelations.find? (fun r => r.schema == schema && r.name == table)

private def binding? (stored : String) (c : CompileContext) (decl : PLDeclaration)
    (tokens : List SourcePiece) : Option LocalBinding := do
  let first :: rest := tokens | none
  let cursorForm := match decl with
    | .cursor name _ _ formals | .cursorStatement name _ (.mutationRows _) formals => some (name,formals)
    | _ => none
  if let some (name,formals) := cursorForm then
    let names := formals.map Prod.fst
    guard (cursorName? first == some name && names.eraseDups.length == names.length)
    guard (formals.all (fun f => (localRecord? c f.2).isSome))
    let pivot ← rest.find? (fun p => ["for","is"].contains p.token.lexeme.toLower)
    let query ← String.fromUTF8? (stored.toUTF8.extract pivot.token.endOffset (← rest.getLast?).token.endOffset)
    return {name,record := false, constant := false, initializer := some ⟨.utility,query⟩,cursor := some names}
  let (name,record,constant,initialized) ← match decl with
    | .recordVar name => do
      guard (← localRecord? c ⟨.named none "record",[]⟩)
      pure (name,true,false,false)
    | .scalar d => do
      guard (!d.notNull || d.initializer.isSome)
      pure (d.name, ← localRecord? c d.type, d.constant, d.initializer.isSome)
    | .typeRef name [target] constant notNull init none => do
      guard ((!notNull || init.isSome) && c.variables.contains target)
      pure (name,false,constant,init.isSome)
    | .rowSpecified name ns table none constant required init => do
      guard (!required || init.isSome)
      let _ ← declarationTable? c ns table
      pure (name,true,constant,init.isSome)
    | .rowType name ns table => do
      let _ ← declarationTable? c ns table
      pure (name,true,false,false)
    | .typeRef name [table,col] constant notNull init none => do
      -- A label-qualified local can precede pg_class in %TYPE resolution.
      guard (c.routineName != some table && !c.records.contains table &&
        !c.variables.contains table && (!notNull || init.isSome))
      let r ← declarationTable? c none table
      let oid ← r.columns.lookup col
      guard (oid != 1790)
      pure (name, ← recordOid? (← c.state) oid,constant,init.isSome)
    | .specified name ty coll constant notNull init => do
      if coll.isSome then
        guard (coll == some ["POSIX"] && ty.base.name == .text &&
          c.state.any (fun s => (LanguageRoutineContract.typeOid s ty.base).toOption == some 25))
      guard (!notNull || init.isSome)
      pure (name, ← localRecord? c ty.lookupType, constant, init.isSome)
    | .aliasVar name [target] => do
      guard (c.variables.contains target || c.records.contains target)
      pure (name,c.records.contains target,c.constants.contains target,false)
    | _ => none
  guard (variable? first == some name)
  let assignment := rest.find? (fun p => ["default",":=","="].contains p.token.lexeme.toLower)
  guard (assignment.isSome == initialized)
  let initializer ← assignment.mapM fun p => do
    let last ← rest.getLast?
    String.fromUTF8? (stored.toUTF8.extract p.token.endOffset last.token.endOffset)
  let unbound := match decl with
    | .scalar d => c.state.any fun s => (LanguageRoutineContract.typeOid s d.type).toOption == some 1790
    | .specified _ t .. => c.state.any fun s => (LanguageRoutineContract.typeOid s t.lookupType).toOption == some 1790
    | .typeRef _ [target] .. => c.unbound.contains target || (c.cursors.lookup target).isSome
    | .aliasVar _ [target] => c.unbound.contains target
    | _ => false
  let cursor := match decl with
    | .aliasVar _ [target] => c.cursors.lookup target
    | _ => none
  return {name,record,constant,unbound,cursor,initializer := initializer.map fun text => ⟨.initializer,text⟩}

def bindLocals? (stored : String) (start : CompileContext) (ds : List PLDeclaration)
    (chunks : List (List SourcePiece)) : Option (CompileContext × List Step) := do
  guard (ds.length == chunks.length)
  let mut c := start
  let mut names := []
  let mut defaults := #[]
  for d in ds, chunk in chunks do
    let b ← binding? stored c d chunk
    guard (!names.contains b.name)
    names := b.name :: names
    if let some text := b.initializer then defaults := defaults.push text
    c := {c with
      fields := if b.record then (b.name,b.constant) :: c.fields else c.fields
      cursors := (b.cursor.map (fun fs => (b.name,fs))).toList ++ c.cursors.filter (·.1 != b.name)
      unbound := if b.unbound then b.name :: c.unbound else c.unbound.erase b.name
      variables := if b.record then c.variables.erase b.name else b.name :: c.variables
      records := if b.record then b.name :: c.records else c.records.erase b.name
      constants := if b.constant then b.name :: c.constants else c.constants.erase b.name}
  return (c,defaults.toList)

/-- Check the qualifier in both typed readings before using the simple
name in the outer compiler frame. A parameter or an unrelated outer
cursor with the same name cannot supply this binding. -/
def cursorBindings (block : PLProgram) (ops : List Op) : Bool :=
  ops.all fun op => match op.cursor? with
  | some ⟨some l,n⟩ => match block.core with
    | .namedBlock label ds _ .done =>
      label == l && ds.any fun
        | .cursor name .. | .cursorStatement name .. => n == name
        | _ => false
    | _ => false
  | _ => true

/-- The parser omits a plain top-level block marker but retains a block
with exception handlers. In canonical SQL that handled block is a child
of a new outer BEGIN. The inner markers must match in either spelling. -/
def corresponds (block : PLProgram) (ops : List Op) : Prop :=
  cursorBindings block ops = true ∧
    (programForm (peel block).2 = some ops ∨
      programForm (peel block).2 = some (.beginBlock :: (ops ++ [.endBlock])))

instance (block : PLProgram) (ops : List Op) : Decidable (corresponds block ops) := by
  unfold corresponds
  infer_instance

/-- The same compiler relation covers a decoded DO block and a routine body.
Defaults use RAW_PARSE_PLPGSQL_EXPR, with SQL name resolution deferred to SPI. -/
structure CompiledBlock (stored : String) (block : PLProgram) (context : CompileContext) where
  parsedBlock : PLProgram
  parsed : Advanced.parsePLBlock stored = .ok parsedBlock
  parts : SourceBlock
  operands : sourceBlock? stored = some parts
  originalForm : corresponds block (parts.steps.map (·.op))
  storedForm : corresponds parsedBlock (parts.steps.map (·.op))
  declarations : ((peel block).1 == (peel parsedBlock).1) = true
  locals : CompileContext
  defaults : List Step
  scope : bindLocals? stored context (peel parsedBlock).1 parts.declarations = some (locals,defaults)
  initialized : SequenceValid context.result defaults
  assignments : scopeError? stored locals parts.steps = none
  compiled : SequenceValid context.result parts.steps

private def absentRelation (s : LanguageRoutineContract.State) (schema : Option Name) (n : Name) : Bool :=
  schema.all s.searchPath.contains && s.visibleRelations.any
    (fun names => !names.any (fun t => schema.all (· == t.1) && n == t.2))

/-- Only a closed namespace can justify a missing declaration type.
A default expression is parsed before examining the next declaration. -/
private def declarationError? (s : LanguageRoutineContract.State) (context : CompileContext)
    (stored : String) (ds : List PLDeclaration) : Option String := do
  let mut names := []
  let mut records := context.records
  for (d,i) in ds.zipIdx do
    match d with
    | .scalar localDecl =>
      if names.contains localDecl.name then return "42601"
      names := localDecl.name :: names
      match LanguageRoutineContract.typeOid s localDecl.type [2249,2278,2287] with
      | .error (.sql code) =>
        guard (["42704","22023","42601"].contains code)
        return code
      | .error _ => none
      | .ok oid =>
        if [2278,2287].contains oid then return "0A000"
        if localDecl.notNull && localDecl.initializer.isNone then return "22004"
        records := records.erase localDecl.name
        if ← recordOid? s oid then records := localDecl.name :: records
        if localDecl.initializer.isSome then
          let tokens ← (← sourceBlock? stored).declarations[i]?
          let expr ← (← binding? stored context d tokens).initializer
          let _ ← (checkStep context.result expr).toOption
    | .recordVar n =>
      if names.contains n then return "42601"
      names := n :: names
      records := n :: records
      guard ((LanguageRoutineContract.typeOid s ⟨.named none "record",[]⟩ [2249]).toOption == some 2249)
    | .rowType name ns n | .rowSpecified name ns n .. =>
      if names.contains name then return "42601"
      guard (absentRelation s ns n)
      return "42P01"
    | .aliasVar n [target] =>
      if names.contains n then return "42601"
      guard (!names.contains target && !context.variables.contains target && !records.contains target)
      return "42704"
    | .typeRef n [target] _ notNull init none =>
      if names.contains n || records.contains target then return "42601"
      guard (notNull && init.isNone && (names.contains target || context.variables.contains target))
      return "22004"
    | .typeRef _ [table,_] _ _ _ _ =>
      -- An unresolved %TYPE falls back to the ordinary type-name parser.
      guard (absentRelation s none table)
      return "42601"
    | _ => none
  none

private def missingRowType (s : LanguageRoutineContract.State) : PLProgram → Bool
  | .declared (.rowType _ ns n :: _) _ _
  | .declared (.rowSpecified _ ns n .. :: _) _ _ => absentRelation s ns n
  | .branch _ yes no rest | .branchQuery _ yes no rest =>
    missingRowType s yes || missingRowType s no || missingRowType s rest
  | .intoRows _ _ _ next | .assign _ _ next => missingRowType s next
  | _ => false

private def rejectedSQL : PLProgram → Bool
  | .sqlStatement (.rejectedSQL text) _ | .rejectedForQuery _ _ text _ _ =>
    (PostgresGrammar.exclude? .default text).isSome
  | .assign _ _ next => rejectedSQL next
  | _ => false

def checkBlock (stored : String) (block : PLProgram) (context : CompileContext) :
    Except SelectContract.Failure (CompiledBlock stored block context) := do
  -- A separately typed invalid operand can reject the declaration even
  -- when the successful-compilation projection is unavailable.
  match parsed : Advanced.parsePLBlock stored with
  | .error _ => throw outside
  | .ok rawBlock =>
    if rawBlock == block then
      let (declarations,body) := peel rawBlock
      if let some state := context.state then
        if let some code := declarationError? state context stored declarations then
          throw (SelectContract.invalid ("postgresql." ++ code) "The PL/pgSQL declaration violates a compiler rule")
        if missingRowType state body then
          throw (SelectContract.invalid "postgresql.42P01" "PL/pgSQL %ROWTYPE relation does not exist")
      if rejectedSQL body then
        throw (SelectContract.invalid "postgresql.42601" "Embedded SQL has no PostgreSQL grammar derivation")
    let b := rawBlock
    match operands : sourceBlock? stored with
    | none => throw outside
    | some parts =>
      if original : corresponds block (parts.steps.map (·.op)) then
        if same : corresponds b (parts.steps.map (·.op)) then
          if declarations : ((peel block).1 == (peel b).1) = true then
            match scope : bindLocals? stored context (peel b).1 parts.declarations with
            | some (locals,defaults) =>
              if targets : scopeError? stored locals parts.steps = none then
                return ⟨b,parsed,parts,operands,original,same,declarations,locals,defaults,scope,
                       (← checkSteps context.result defaults).down,targets,(← checkSteps context.result parts.steps).down⟩
              let _ ← checkSteps context.result defaults
              if let some (i,code) := scopeError? stored locals parts.steps then
                if !code.isEmpty then
                  -- Report a destination error only after earlier operands compile.
                  let _ ← checkSteps context.result (parts.steps.take i)
                  throw (SelectContract.invalid ("postgresql." ++ code) "Invalid PL/pgSQL destination or cursor")
            | none => throw outside
  throw outside

structure StoredPLDefinition (source : String) (r : Advanced.Routine) (d : Advanced.RoutineDeclaration)
    (state : Option LanguageRoutineContract.State) (stored : String) where
  outer : Advanced.parse source = .ok (.routine r)
  header : Advanced.quotedRoutineHeader? source = some d
  language : d.languages = ["plpgsql"]
  extracted : PostgresGrammar.quotedRoutineLiteral? source = some stored
  block : Advanced.PLProgram
  shape : r.body = .plpgsql block
  distinct : (argumentAliases d).Nodup
  context : CompileContext
  bound : compileContext state d = some context
  compiled : CompiledBlock stored block context

private def checkStoredPL (source : String) (r : Advanced.Routine) (d : Advanced.RoutineDeclaration)
    (outer : Advanced.parse source = .ok (.routine r)) (header : Advanced.quotedRoutineHeader? source = some d)
    (state : Option LanguageRoutineContract.State) (stored : String) : Except SelectContract.Failure (Option (PLift (Nonempty (StoredPLDefinition source r d state stored)))) := do
  if lang : d.languages = ["plpgsql"] then
    if extracted : PostgresGrammar.quotedRoutineLiteral? source = some stored then
      match shape : r.body with
      | .plpgsql block =>
        match bound : compileContext state d with
        | some context =>
          if aliases : (argumentAliases d).Nodup then
            match checkBlock stored block context with
            | .ok checked => return some ⟨⟨⟨outer,header,lang,extracted,block,shape,aliases,context,bound,checked⟩⟩⟩
            | .error (.unsupported _) => return none
            | .error e => throw e
          else throw (SelectContract.invalid "postgresql.42P13" "PL/pgSQL parameter name duplicates a positional alias")
        | none => throw outside
      | _ => return none
  return none

/-- Registration never implies that an invocation can resolve its SQL.
When the session disables the validator, the catalog still records the exact
AS string, but the certificate contains no assertion of compilation. -/
structure RegisteredPL (source : String) (r : Advanced.Routine) (state : Option LanguageRoutineContract.State) where
  definition : Advanced.RoutineDeclaration
  outer : Advanced.parse source = .ok (.routine r)
  header : Advanced.quotedRoutineHeader? source = some definition
  language : definition.languages = ["plpgsql"]
  block : Advanced.PLProgram
  shape : r.body = .plpgsql block
  registration : LanguageRoutineContract.Registered state definition
    (fun stored => Nonempty (StoredPLDefinition source r definition state stored))
  extracted : PostgresGrammar.quotedRoutineLiteral? source = some registration.certificate.row.source
  validator : registration.before.plpgsqlValidator = some registration.certificate.lang.validator
  hasValidator : registration.certificate.lang.validator ≠ 0
  compiled : registration.before.checkFunctionBodies = true →
    Nonempty (StoredPLDefinition source r definition state registration.certificate.row.source)

private theorem compiledBody {s : LanguageRoutineContract.State} {l : LanguageRoutineContract.Language}
    (observed : l.name = "plpgsql" ∧ l.oid ≠ 12 ∧ l.oid ≠ 13)
    (bound : LanguageRoutineContract.BodyBound s l text file P) :
    s.plpgsqlValidator = some l.validator ∧ l.validator ≠ 0 ∧ (s.checkFunctionBodies = true → P text) := by
  obtain ⟨named,notInternal,notC⟩ := observed
  cases bound with
  | plCompiled _ _ builtin checked => exact ⟨builtin.2.2,builtin.2.1,fun _ => checked⟩
  | sqlAnalyzed _ _ builtin _ => simp_all
  | deferred disabled _ builtin =>
    rcases builtin with sql | pl
    · simp_all
    · exact ⟨pl.2.2,pl.2.1,by simp [disabled]⟩
  | internal id _ _ _ => exact False.elim (notInternal id)
  | objectFile id _ _ _ _ => exact False.elim (notC id)
  | noValidator externalLang _ => exact False.elim (externalLang.2 named)

def registerPL (source : String) (r : Advanced.Routine) (state : Option LanguageRoutineContract.State) (params : SelectContract.ParameterEnv) (fuel : Nat)
    (outer : Advanced.parse source = .ok (.routine r)) : Except SelectContract.Failure (RegisteredPL source r state) := do
  match header : Advanced.quotedRoutineHeader? source, shape : r.body with
  | some d, .plpgsql block =>
    if lang : d.languages = ["plpgsql"] then
      let registered ← LanguageRoutineContract.checkWithValidator state d params fuel
        (fun text => Nonempty (StoredPLDefinition source r d state text)) (checkStoredPL source r d outer header state)
      let l := registered.certificate.lang
      if observed : l.name = "plpgsql" ∧ l.oid ≠ 12 ∧ l.oid ≠ 13 then
        if extracted : PostgresGrammar.quotedRoutineLiteral? source = some registered.certificate.row.source then
          let evidence := compiledBody observed registered.certificate.validated
          return ⟨d,outer,header,lang,block,shape,registered,extracted,evidence.1,evidence.2.1,evidence.2.2⟩
    throw outside
  | _,_ => throw outside

def plRegistrationApplies (state : Option LanguageRoutineContract.State) (r : Advanced.Routine) : Bool :=
  state.isSome && (r.body matches .plpgsql _)

def missingCatalog : SelectContract.Diagnostic :=
  ⟨"plpgsql.creation_catalog", "PL/pgSQL creation requires languageRoutineState with the namespace, signature and validator snapshot"⟩

end SQLean.PostgresScript.PLDefinition
