import SQLean.RelationTargetParser
namespace SQLean.Advanced.HandlerParser
open PostgresGrammar PostgresGrammar.TypedTokens RelationTargetParser

def starts (pieces : List SourcePiece) := Id.run do
  let words := pieces.drop 1 |>.dropWhile (fun p => ["OR","REPLACE","TRUSTED","PROCEDURAL","DEFAULT"].any (kind p))
  return words.head?.any fun p => ["LANGUAGE","ACCESS","CONVERSION_P"].any (kind p)

private def quoted (eof : Nat) : Parser String := do
  let p :: xs ← get | errorAt eof "missing encoding name"
  unless kind p "SCONST" do errorAt eof "expected a quoted encoding name"
  let some v := p.value? | errorAt eof "missing encoding name"
  set xs
  return v

def parse (source : String) : Except ParseError Statement := parseWith source fun ps eof => do
  let parser : Parser Statement := do
    expectKind "CREATE" eof
    let replace ← takeKind "OR"
    if replace then expectKind "REPLACE" eof
    let trusted ← takeKind "TRUSTED"
    let _ ← takeKind "PROCEDURAL"
    let cmd ← if ← takeKind "LANGUAGE" then do
      let lang ← name false eof
      if ← takeKind "HANDLER" then
        let call ← qualified eof
        let inlineFn ← if ← takeKind "INLINE_P" then some <$> qualified eof else pure none
        let validator ← if ← takeKind "VALIDATOR" then some <$> qualified eof else do
          if ← takeKind "NO" then expectKind "VALIDATOR" eof
          pure none
        pure (Statement.handlerDDL (.language replace trusted lang call inlineFn validator))
      else pure (.extensionDDL ⟨lang,.create replace []⟩)
    else do
      if ← takeKind "ACCESS" then do
        expectKind "METHOD" eof
        let n ← name false eof
        expectKind "TYPE_P" eof
        let tab ← takeKind "TABLE"
        unless tab do expectKind "INDEX" eof
        expectKind "HANDLER" eof
        pure (.handlerDDL (.accessMethod tab n (← qualified eof)))
      else do
        let preferred ← takeKind "DEFAULT"
        expectKind "CONVERSION_P" eof
        let n ← qualified eof
        expectKind "FOR" eof
        let a ← quoted eof
        expectKind "TO" eof
        let b ← quoted eof
        expectKind "FROM" eof
        pure (.handlerDDL (.conversion preferred n a b (← qualified eof)))
    unless (← get).isEmpty do errorAt eof "unexpected handler declaration input"
    return cmd
  parser.run' ps

end SQLean.Advanced.HandlerParser
