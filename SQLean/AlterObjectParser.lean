import SQLean.RelationTargetParser

namespace SQLean.Advanced.AlterObjectParser
open PostgresGrammar PostgresGrammar.TypedTokens RelationTargetParser

def accepts (pieces : Input) : Bool := Id.run do
  let core := if pieces.getLast?.any (kind · "';'") then pieces.dropLast else pieces
  match core.reverse with
  | value :: b :: c :: tail =>
    return (kind b "SCHEMA" && kind c "SET" && !kind value "SCONST") ||
      (kind b "EXTENSION" && kind c "ON" && tail.head?.any (kind · "DEPENDS"))
  | _ => return false

private def ident (eof : Nat) (getRoutine : String → Except ParseError ConversionFunction) : Parser AlterIdentity := do
  let routineKind ← if ← takeKind "FUNCTION" then pure (some DroppedRoutineKind.function) else
    if ← takeKind "PROCEDURE" then pure (some .procedure) else
    if ← takeKind "ROUTINE" then pure (some .routine) else pure none
  if let some r := routineKind then
    let input ← get
    let extClause := (input.reverse.drop 1).head?.any (kind · "EXTENSION")
    let required := if extClause then 4 else 3
    let identityTokens := input.take (input.length - required)
    let read (tokens : Input) := getRoutine (String.join (tokens.map fun p => p.trivia ++ p.token.lexeme))
    -- NO is also a legal routine identifier. Treat it as negation only when
    -- the preceding tokens already constitute a complete routine identity.
    if extClause && identityTokens.getLast?.any (kind · "NO") then
      if let .ok f := read identityTokens.dropLast then
        set (input.drop identityTokens.dropLast.length)
        return .routine r f
    let .ok f := read identityTokens | errorAt eof "expected a routine identity with positional argument types"
    set (input.drop identityTokens.length)
    return .routine r f
  if ← takeKind "TRIGGER" then
    let triggerName ← name false eof
    expectKind "ON" eof
    return .trigger triggerName (← qualified eof)
  let k ← if ← takeKind "TABLE" then pure CommentKind.table else
    if ← takeKind "MATERIALIZED" then do expectKind "VIEW" eof; pure .materializedView else
    if ← takeKind "VIEW" then pure .view else
    if ← takeKind "INDEX" then pure .index else
    if ← takeKind "FOREIGN" then do expectKind "TABLE" eof; pure .foreignTable else
    if ← takeKind "SEQUENCE" then pure .sequence else errorAt eof "unsupported object kind for ALTER"
  let conditional ← takeKind "IF_P"
  if conditional then expectKind "EXISTS" eof
  return .relation k (← target eof) conditional

private def command (eof : Nat) (getRoutine : String → Except ParseError ConversionFunction) : Parser AlterObject := do
  expectKind "ALTER" eof
  let t ← ident eof getRoutine
  if ← takeKind "SET" then
    expectKind "SCHEMA" eof
    return ⟨t,.setSchema (← name false eof)⟩
  let remove ← takeKind "NO"
  expectKind "DEPENDS" eof
  expectKind "ON" eof
  expectKind "EXTENSION" eof
  return ⟨t,.extensionDependency remove (← name false eof)⟩

def parse (source : String) (pieces : Input) (getRoutine : String → Except ParseError ConversionFunction) : Except ParseError AlterObject := do
  let core := if pieces.getLast?.any (kind · "';'") then pieces.dropLast else pieces
  let (result, rest) ← ((command source.utf8ByteSize getRoutine).run core).mapError (sourceError source)
  if let p :: _ := rest then throw (sourceError source ⟨p.token.startOffset,"unexpected trailing ALTER clause"⟩)
  return result

def collationVersion (source : String) (pieces : Input) : Except ParseError ConstraintRef := do
  let core := if pieces.getLast?.any (kind · "';'") then pieces.dropLast else pieces
  let parseRef : Parser ConstraintRef := do
    let r ← qualified source.utf8ByteSize
    expectKind "REFRESH" source.utf8ByteSize
    expectKind "VERSION_P" source.utf8ByteSize
    unless (← get).isEmpty do errorAt source.utf8ByteSize "unexpected collation clause"
    return r
  return (← (parseRef.run (core.drop 2)).mapError (sourceError source)).1

def library (source : String) : Except ParseError String := parseWith source fun pieces eof => do
  let [_,p] := pieces | throw ⟨eof,"expected one library filename"⟩
  if kind p "SCONST" then
    if let some filename := p.value? then return filename
  throw ⟨p.token.startOffset,"expected a PostgreSQL string literal"⟩

end SQLean.Advanced.AlterObjectParser
