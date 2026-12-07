import SQLean.RelationTargetParser

namespace SQLean.Advanced.TruncateParser
open PostgresGrammar PostgresGrammar.TypedTokens RelationTargetParser

private def command (eof : Nat) : Parser TruncateTable := do
  expectKind "TRUNCATE" eof
  let _ ← takeKind "TABLE"
  let first ← target eof
  let mut rest := #[]
  for _ in [:(← get).length] do
    unless ← takeKind "','" do break
    rest := rest.push (← target eof)
  let restart ← takeKind "RESTART"
  if restart then expectKind "IDENTITY_P" eof
  else if ← takeKind "CONTINUE_P" then expectKind "IDENTITY_P" eof
  let cascade ← takeKind "CASCADE"
  unless cascade do let _ ← takeKind "RESTRICT"
  unless (← get).isEmpty do errorAt eof "unexpected trailing TRUNCATE input"
  return ⟨first, rest.toList, restart, cascade⟩

def parse (source : String) : Except ParseError TruncateTable :=
  parseWith source (fun pieces eof => (command eof).run' pieces)

end SQLean.Advanced.TruncateParser
