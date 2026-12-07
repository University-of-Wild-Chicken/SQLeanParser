import SQLean.RoleSyntax
import SQLean.CreateSchemaParser

namespace SQLean.Advanced.MembershipParser
open PostgresGrammar PostgresGrammar.TypedTokens

private abbrev Parser := StateT (List SourcePiece) (Except LexError)
private def failP (eof : Nat) (why : String) : Parser α := do
  throw ⟨((← get).head?.map (·.token.startOffset)).getD eof,why⟩
private def next (eof : Nat) : Parser SourcePiece := do
  let x :: xs := ← get | failP eof "missing role membership clause"
  set xs
  return x
private def eat (sym : String) : Parser Bool := do
  if let x :: xs := ← get then
    if kind x sym then set xs; return true
  return false
private def expect (eof : Nat) (sym : String) : Parser Unit := do
  unless ← eat sym do failP eof s!"expected {sym}"
private def word (p : SourcePiece) : Except LexError String := do
  if let some kw := Generated.keyword p.token.lexeme.toLower then
    if kw.symbol == p.token.kind then return kw.spelling
  colId p
private def separated (p : Parser α) : Parser (List α) := do
  let mut values := #[← p]
  for _ in [:(← get).length] do
    unless ← eat "','" do break
    values := values.push (← p)
  return values.toList

private def target (eof : Nat) : Parser MembershipTarget := do
  let p ← next eof
  let name ← if kind p "ALTER" && (← eat "SYSTEM_P") then pure "alter system" else liftM (word p)
  let columns ← if ← eat "'('" then do
    let ns ← separated (do liftM (colId (← next eof)))
    expect eof "')'"
    pure ns
    else pure []
  return ⟨name,columns⟩

private def role (eof : Nat) : Parser SchemaRole := do liftM (CreateSchemaParser.role (← next eof))
private def optionValue (eof : Nat) : Parser Bool := do
  if ← eat "OPTION" then return true
  if ← eat "TRUE_P" then return true
  if ← eat "FALSE_P" then return false
  failP eof "expected OPTION, TRUE, or FALSE"
private def grantOpts (eof : Nat) : Parser (List (Name × Bool)) := do
  unless ← eat "WITH" do return []
  let mut acc := #[(← liftM (word (← next eof)), ← optionValue eof)]
  for _ in [:(← get).length] do
    unless ← eat "','" do break
    acc := acc.push (← liftM (word (← next eof)), ← optionValue eof)
  return acc.toList

def parse (source : String) (grant : Bool) (pieces : List SourcePiece) : Except ParseError RoleEdit := do
  let eof := source.utf8ByteSize
  let p : Parser RoleEdit := do
    let mut revoked := none
    if !grant && (← get)[1]?.any (kind · "OPTION") then
      revoked := some (← liftM (word (← next eof)))
      expect eof "OPTION"
      expect eof "FOR"
    let targets ← separated (target eof)
    expect eof (if grant then "TO" else "FROM")
    let members ← separated (role eof)
    let opts ← if grant then grantOpts eof else pure []
    let issuer ← if ← eat "GRANTED" then do expect eof "BY"; pure (some (← role eof)) else pure none
    let cascade ← if grant then pure false else do
      if ← eat "CASCADE" then pure true else let _ ← eat "RESTRICT"; pure false
    let _ ← eat "';'"
    unless (← get).isEmpty do failP eof "unexpected trailing membership input"
    let options : MembershipOptions := if grant then .grant opts else .revoke revoked cascade
    if let [⟨name,[]⟩] := targets then
      if let [member] := members then
        if let some edit := options.resolve then return .membership ⟨name,member,issuer,edit⟩
    return .membershipList ⟨targets,members,issuer,options⟩
  (p.run' pieces).mapError (sourceError source)

end SQLean.Advanced.MembershipParser
