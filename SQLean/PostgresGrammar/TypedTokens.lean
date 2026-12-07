import SQLean.PostgresGrammar.Lexer
import SQLean.SyntaxBase

namespace SQLean.PostgresGrammar.TypedTokens

def kind (piece : SourcePiece) (name : String) : Bool :=
  Generated.tokenKind name == some piece.token.kind

def colId (piece : SourcePiece) : Except LexError String := do
  if kind piece "IDENT" then
    if let some value := piece.value? then return value
  if let some keyword := Generated.keyword piece.token.lexeme.toLower then
    if keyword.symbol == piece.token.kind &&
        ["UNRESERVED_KEYWORD", "COL_NAME_KEYWORD"].contains keyword.category then
      return keyword.spelling
  throw ⟨piece.token.startOffset, "expected a PostgreSQL identifier"⟩

def sourceError (source : String) (error : LexError) : ParseError := Id.run do
  let mut pos : SourcePos := {}
  let mut bytes := 0
  for c in source.toList do
    if bytes ≥ error.offset then break
    bytes := bytes + c.utf8Size
    pos := if c == '\n' then ⟨pos.offset + 1, pos.line + 1, 1⟩
      else ⟨pos.offset + 1, pos.line, pos.column + 1⟩
  return ⟨pos, error.message⟩

def parseWith (source : String) (command : List SourcePiece → Nat → Except LexError α) : Except ParseError α := do
  let lexed ← (PostgresGrammar.lex source).mapError (sourceError source)
  let pieces := if lexed.pieces.getLast?.any (kind · "';'") then lexed.pieces.dropLast else lexed.pieces
  (command pieces source.utf8ByteSize).mapError (sourceError source)

end SQLean.PostgresGrammar.TypedTokens
