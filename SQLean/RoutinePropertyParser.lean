import SQLean.RelationTargetParser
import SQLean.RoleSettingParser

namespace SQLean.Advanced.RoutinePropertyParser
open PostgresGrammar PostgresGrammar.TypedTokens RelationTargetParser

private def number (eof : Nat) : Parser String := do
  let sign ← if ← takeKind "'-'" then pure "-" else if ← takeKind "'+'" then pure "+" else pure ""
  let p :: tail ← get | errorAt eof "expected a number"
  unless kind p "ICONST" || kind p "FCONST" do errorAt eof "expected a number"
  set tail
  return sign ++ p.token.lexeme

private def property (eof : Nat) : Parser RoutineProperty := do
  if ← takeKind "IMMUTABLE" then return .volatility "immutable"
  if ← takeKind "STABLE" then return .volatility "stable"
  if ← takeKind "VOLATILE" then return .volatility "volatile"
  if ← takeKind "STRICT_P" then return .strict true
  let called ← takeKind "CALLED"
  if called || (← takeKind "RETURNS") then
    unless called do expectKind "NULL_P" eof
    expectKind "ON" eof
    expectKind "NULL_P" eof
    expectKind "INPUT_P" eof
    return .strict (!called)
  let external_ ← takeKind "EXTERNAL"
  if external_ || (← get).head?.any (kind · "SECURITY") then
    expectKind "SECURITY" eof
    if ← takeKind "DEFINER" then return .security true
    expectKind "INVOKER" eof
    return .security false
  if ← takeKind "LEAKPROOF" then return .leakproof true
  if ← takeKind "NOT" then do expectKind "LEAKPROOF" eof; return .leakproof false
  if ← takeKind "PARALLEL" then return .parallelSafety (← name false eof)
  if ← takeKind "COST" then return .cost (← number eof)
  if ← takeKind "ROWS" then return .rows (← number eof)
  if ← takeKind "SUPPORT" then return .support (← qualified eof)
  let tail ← get
  -- An ALTER routine action list has no commas between actions. Try a complete
  -- FunctionSetResetClause only where the following action can start.
  let actionStart := fun t => ["IMMUTABLE","STABLE","VOLATILE","STRICT_P","CALLED","RETURNS","EXTERNAL",
    "SECURITY","LEAKPROOF","NOT","PARALLEL","COST","ROWS","SUPPORT","SET","RESET","RESTRICT","LANGUAGE","AS","WINDOW","TRANSFORM","RETURN","BEGIN_P","';'"].any (kind t)
  for n in (List.range (tail.length + 1)).reverse do
    if n > 0 && (n == tail.length || tail[n]?.any actionStart) then
      if let .ok edit := RoleSettingParser.parseEdit (tail.take n) eof then
        if edit matches .configuration (.special _ (.transaction ..)) then
          errorAt eof "transaction modes are not routine properties"
        set (tail.drop n)
        return .config edit
  errorAt eof "expected a PostgreSQL routine property"

/-- CREATE and ALTER share common_func_opt_item in gram.y. Return the
character offset of the next option for the public recursive descent parser. -/
def parseFirst (source : String) : Except ParseError (RoutineProperty × Nat) := do
  let lexed ← (PostgresGrammar.lex source).mapError (sourceError source)
  let (p,rest) ← ((property source.utf8ByteSize).run lexed.pieces).mapError (sourceError source)
  let offset := rest.head?.map (·.token.startOffset) |>.getD source.utf8ByteSize
  return (p,(sourceError source ⟨offset,""⟩).position.offset)

private def command (eof : Nat) (getRoutine : String → Except ParseError ConversionFunction) : Parser AlterRoutineProperties := do
  expectKind "ALTER" eof
  let k ← if ← takeKind "FUNCTION" then pure DroppedRoutineKind.function else
    if ← takeKind "PROCEDURE" then pure .procedure else do expectKind "ROUTINE" eof; pure .routine
  let before ← get
  -- A type_func_name_keyword can name an unqualified function. The callback
  -- parses the whole identity, including the optional argument list.
  match before with
  | first :: rest =>
    if (Generated.keyword first.token.lexeme.toLower).any
        (fun k => k.symbol == first.token.kind && k.category == "TYPE_FUNC_NAME_KEYWORD") then
      set rest
    else let _ ← qualified eof
  | [] => errorAt eof "expected a routine identity"
  if ← takeKind "'('" then let _ ← enclosedSql eof
  let span := before.take (before.length - (← get).length)
  let sql := String.join (span.map fun p => p.trivia ++ p.token.lexeme)
  let .ok id := getRoutine sql | errorAt eof "expected an input routine signature"
  let mut props := #[]
  for _ in [:(← get).length] do
    if (← get).isEmpty || (← get).head?.any (kind · "RESTRICT") then break
    props := props.push (← property eof)
  let _ ← takeKind "RESTRICT"
  unless !props.isEmpty && (← get).isEmpty do errorAt eof "expected routine properties"
  return ⟨k,id,props.toList⟩

def parse (source : String) (pieces : Input) (getRoutine : String → Except ParseError ConversionFunction) : Except ParseError AlterRoutineProperties := do
  let core := if pieces.getLast?.any (kind · "';'") then pieces.dropLast else pieces
  return (← ((command source.utf8ByteSize getRoutine).run core).mapError (sourceError source)).1

end SQLean.Advanced.RoutinePropertyParser
