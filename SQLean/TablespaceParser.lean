import SQLean.ObjectPrivilegeParser
namespace SQLean.Advanced.TablespaceParser
open PostgresGrammar PostgresGrammar.TypedTokens RelationTargetParser ObjectPrivilegeParser

private def argument (eof : Nat) : Parser String := do
  let neg ← takeKind "'-'"
  let pos ← if neg then pure false else takeKind "'+'"
  let p::rest ← get | errorAt eof "missing tablespace option value"
  if kind p "ICONST" || kind p "FCONST" then
    let lexeme := p.token.lexeme
    unless lexeme.toList.all (fun c => c.isDigit || ".Ee+-".toList.contains c) do errorAt eof "expected decimal option"
    let val := if kind p "ICONST" then (lexeme.toNat?.map toString).getD lexeme else lexeme
    set rest
    return (if neg && !(kind p "ICONST" && val == "0") then "-" else "") ++ val
  if neg || pos then errorAt eof "expected numerical tablespace option"
  if kind p "Op" then
    set rest
    return p.token.lexeme
  if kind p "SCONST" then
    let some v := p.value? | errorAt eof "missing decoded option text"
    set rest; return v
  name true eof

private def options (eof : Nat) : Parser (List TablespaceOption) := do
  expectKind "'('" eof
  let opt : Parser TablespaceOption := do
    let first ← name true eof
    let (ns,n) ← if ← takeKind "'.'" then pure (some first,← name true eof) else pure (none,first)
    let v ← if ← takeKind "'='" then some <$> argument eof else pure none
    return ⟨n,v,ns⟩
  let xs ← separated opt
  expectKind "')'" eof
  return xs

private def alter (eof : Nat) : Parser TablespaceEdit := do
  if ← takeKind "RENAME" then
    expectKind "TO" eof
    return .rename (← name false eof)
  if ← takeKind "OWNER" then
    expectKind "TO" eof
    return .owner (← role eof)
  let reset ← takeKind "RESET"
  unless reset do expectKind "SET" eof
  return .options reset (← options eof)

private def program (eof : Nat) : Parser TablespaceDDL := do
  let create ← takeKind "CREATE"
  let drop ← if create then pure false else takeKind "DROP"
  unless create || drop do expectKind "ALTER" eof
  expectKind "TABLESPACE" eof
  let conditional ← if drop then takeKind "IF_P" else pure false
  if conditional then expectKind "EXISTS" eof
  let n ← name false eof
  let edit ← if create then do
      let owner ← if ← takeKind "OWNER" then some <$> role eof else pure none
      expectKind "LOCATION" eof
      let p::rest ← get | errorAt eof "missing tablespace location"
      unless kind p "SCONST" do errorAt eof "expected a quoted tablespace location"
      let some loc := p.value? | errorAt eof "missing decoded location"
      set rest
      let os ← if ← takeKind "WITH" then options eof else pure []
      pure (TablespaceEdit.create owner loc os)
    else if drop then pure (.drop conditional)
    else alter eof
  unless (← get).isEmpty do errorAt eof "unexpected tablespace clause"
  return ⟨n,edit⟩

def parse (source : String) : Except ParseError TablespaceDDL :=
  parseWith source fun pieces eof => (program eof).run' pieces
end SQLean.Advanced.TablespaceParser
