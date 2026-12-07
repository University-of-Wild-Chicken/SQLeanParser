import SQLean.RelationTargetParser
namespace SQLean.Advanced.CommentParser
open PostgresGrammar PostgresGrammar.TypedTokens RelationTargetParser

private def objectKind (eof : Nat) : Parser CommentKind := do
  if ← takeKind "MATERIALIZED" then expectKind "VIEW" eof; return .materializedView
  if ← takeKind "FOREIGN" then expectKind "TABLE" eof; return .foreignTable
  for (token,k) in [("TABLE",CommentKind.table),("VIEW",.view),("INDEX",.index),("SEQUENCE",.sequence),
      ("COLUMN",.column),("SCHEMA",.schema),("DATABASE",.database),("TABLESPACE",.tablespace),("ROLE",.role)] do
    if ← takeKind token then return k
  errorAt eof "unsupported comment object kind"

private def program (eof : Nat) : Parser CommentOn := do
  expectKind "COMMENT" eof
  expectKind "ON" eof
  let k ← objectKind eof
  let mut path := #[← name false eof]
  for _ in [:(← get).length] do
    unless ← takeKind "'.'" do break
    path := path.push (← name true eof)
  expectKind "IS" eof
  let value ← if ← takeKind "NULL_P" then pure none else do
    let p :: rest ← get | errorAt eof "expected a comment string or NULL"
    unless kind p "SCONST" do errorAt eof "expected a comment string or NULL"
    let some value := p.value? | errorAt eof "missing decoded comment string"
    set rest
    pure (some value)
  unless (← get).isEmpty do errorAt eof "unexpected COMMENT input"
  return ⟨k,path.toList,value⟩

def parse (source : String) : Except ParseError CommentOn :=
  parseWith source fun pieces eof => (program eof).run' pieces
end SQLean.Advanced.CommentParser
