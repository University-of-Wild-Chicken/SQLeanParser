import SQLean.ObjectPrivilegeParser

namespace SQLean.Advanced.TextSearchParser
open PostgresGrammar PostgresGrammar.TypedTokens RelationTargetParser ObjectPrivilegeParser

private def value (eof : Nat) : Parser MaintenanceValue := do
  unless ← takeKind "'='" do return .omitted
  let neg ← takeKind "'-'"
  let pos ← if neg then pure false else takeKind "'+'"
  let t :: ts ← get | errorAt eof "missing dictionary option value"
  if let some n := tokenInteger? t.token then
    set ts
    return .integer (if neg then -(n : Int) else n)
  if kind t "FCONST" then
    set ts
    return .numeric ((if neg then "-" else "") ++ t.token.lexeme)
  if neg || pos then errorAt eof "expected a signed numeric dictionary option"
  if kind t "SCONST" then
    let some s := t.value? | errorAt eof "invalid dictionary option string"
    set ts
    return .text s
  return .text (← name true eof)

/-- The scanner's lookahead token also spells WITH when the first
dictionary is named TIME or ORDINALITY. gram.y admits both in any_with. -/
private def anyWith (eof : Nat) : Parser Unit := do
  unless ← takeKind "WITH_LA" do expectKind "WITH" eof

private def mapping (eof : Nat) : Parser MappingEdit := do
  if ← takeKind "DROP" then
    expectKind "MAPPING" eof
    let skip ← takeKind "IF_P"
    if skip then expectKind "EXISTS" eof
    expectKind "FOR" eof
    return .drop skip (← separated (name false eof))
  let add ← takeKind "ADD_P"
  unless add do expectKind "ALTER" eof
  expectKind "MAPPING" eof
  let tokens ← if ← takeKind "FOR" then separated (name false eof) else pure []
  if !add && (← takeKind "REPLACE") then
    let old ← qualified eof
    anyWith eof
    return .replace tokens old (← qualified eof)
  unless !tokens.isEmpty do errorAt eof "a mapping requires token names"
  anyWith eof
  return .assign (!add) tokens (← separated (qualified eof))

def parse (source : String) : Except ParseError TextSearchEdit := parseWith source fun ps eof => do
  let parser : Parser TextSearchEdit := do
    expectKind "ALTER" eof
    expectKind "TEXT_P" eof
    expectKind "SEARCH" eof
    let x ← if ← takeKind "DICTIONARY" then do
      let r ← qualified eof
      expectKind "'('" eof
      let opts ← separated (do pure (← name true eof, ← value eof))
      expectKind "')'" eof
      pure (TextSearchEdit.dictionary r opts)
    else do
      expectKind "CONFIGURATION" eof
      let r ← qualified eof
      pure (.configuration r (← mapping eof))
    unless (← get).isEmpty do errorAt eof "unexpected text search input"
    return x
  parser.run' ps

end SQLean.Advanced.TextSearchParser
