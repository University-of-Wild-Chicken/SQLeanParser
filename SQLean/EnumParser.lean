import SQLean.EnumSyntax
import SQLean.PostgresGrammar.TypedTokens

namespace SQLean.Advanced.EnumParser
open PostgresGrammar PostgresGrammar.TypedTokens

private abbrev Parser := StateT (List SourcePiece) (Except LexError)

private def failAt (eof : Nat) (message : String) : Parser α := do
  throw ⟨((← get).head?.map (·.token.startOffset)).getD eof, message⟩

private def take (symbol : String) : Parser Bool := do
  if let x :: xs := ← get then
    if kind x symbol then set xs; return true
  return false

private def expect (eof : Nat) (symbol : String) : Parser Unit := do
  unless ← take symbol do failAt eof s!"expected {symbol}"

private def identifier (eof : Nat) (afterDot : Bool) : Parser Name := do
  let x :: xs := ← get | failAt eof "expected an enum type identifier"
  set xs
  if afterDot then
    if let some kw := Generated.keyword x.token.lexeme.toLower then
      if kw.symbol == x.token.kind then return kw.spelling
  liftM (colId x)

private def literal (eof : Nat) : Parser String := do
  if let x :: xs := ← get then
    if kind x "SCONST" then
      if let some value := x.value? then set xs; return value
  failAt eof "expected an enum string label"

private def readEdit (eof : Nat) (create : Bool) : Parser EnumEdit := do
  if create then
    expect eof "AS"
    expect eof "ENUM_P"
    expect eof "'('"
    if ← take "')'" then return .create []
    let first ← literal eof
    let mut rest := #[]
    for _ in [:(← get).length] do
      unless ← take "','" do break
      rest := rest.push (← literal eof)
    expect eof "')'"
    return .create (first :: rest.toList)
  if ← take "RENAME" then
    expect eof "VALUE_P"
    let old ← literal eof
    expect eof "TO"
    return .rename old (← literal eof)
  expect eof "ADD_P"
  expect eof "VALUE_P"
  let cond ← take "IF_P"
  if cond then expect eof "NOT"; expect eof "EXISTS"
  let new ← literal eof
  let placement ← if ← take "BEFORE" then pure (some (.before (← literal eof)))
    else if ← take "AFTER" then pure (some (.after (← literal eof))) else pure none
  return .add new cond placement

def parseAfterType (source : String) (create : Bool) (pieces : List SourcePiece) : Except ParseError EnumDDL := do
  let eof := source.utf8ByteSize
  let work : Parser EnumDDL := do
    let first ← identifier eof false
    let (database,schema,name) ← if ← take "'.'" then do
      let second ← identifier eof true
      if ← take "'.'" then pure (some first,some second,← identifier eof true)
      else pure (none,some first,second)
    else pure (none,none,first)
    let edit ← readEdit eof create
    let _ ← take "';'"
    unless (← get).isEmpty do failAt eof "unexpected trailing enum DDL input"
    return ⟨schema,name,edit,database⟩
  (work.run' pieces).mapError (sourceError source)

end SQLean.Advanced.EnumParser
