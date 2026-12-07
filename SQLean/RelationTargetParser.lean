import SQLean.AdvancedSyntax
import SQLean.PostgresGrammar.TypedTokens

namespace SQLean.Advanced.RelationTargetParser
open PostgresGrammar PostgresGrammar.TypedTokens

abbrev Input := List SourcePiece
abbrev Parser := StateT Input (Except LexError)

def errorAt (eof : Nat) (message : String) : Parser α := do
  throw ⟨((← get).head?.map (·.token.startOffset)).getD eof, message⟩

def takeKind (symbol : String) : Parser Bool := do
  if let x :: xs := ← get then
    if kind x symbol then
      set xs
      return true
  return false

def expectKind (symbol : String) (eof : Nat) : Parser Unit := do
  unless ← takeKind symbol do errorAt eof s!"expected {symbol}"

def name (afterDot : Bool) (eof : Nat) : Parser Name := do
  let x :: xs := ← get | errorAt eof "expected a table name"
  set xs
  if afterDot then
    if let some kw := Generated.keyword x.token.lexeme.toLower then
      if kw.symbol == x.token.kind then return kw.spelling
  liftM (colId x)

def qualified (eof : Nat) : Parser ConstraintRef := do
  let a ← name false eof
  unless ← takeKind "'.'" do return ⟨a, none, none⟩
  let b ← name true eof
  unless ← takeKind "'.'" do return ⟨b, some a, none⟩
  return ⟨← name true eof, some b, some a⟩

def target (eof : Nat) : Parser TruncateTarget := do
  let noChildren ← takeKind "ONLY"
  let grouped ← if noChildren then takeKind "'('" else pure false
  let ref ← qualified eof
  let t : TruncateTarget := ⟨ref.name, ref.schema, ref.database, .descendants⟩
  if grouped then expectKind "')'" eof
  if noChildren then return {t with inheritance := .only}
  if ← takeKind "'*'" then return {t with inheritance := .explicitDescendants}
  return t

def enclosedSql (eof : Nat) : Parser String := do
  let mut depth := 0
  let mut body := ""
  for _ in [:(← get).length] do
    let p :: rest ← get | errorAt eof "unclosed SQL parentheses"
    set rest
    if kind p "')'" then
      if depth == 0 then return body
      depth := depth-1
    if kind p "'('" then depth := depth+1
    body := body ++ p.trivia ++ p.token.lexeme
  errorAt eof "unclosed SQL parentheses"

end SQLean.Advanced.RelationTargetParser
