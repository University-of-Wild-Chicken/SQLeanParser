import SQLean.ObjectPrivilegeParser
namespace SQLean.Advanced.DefaultPrivilegeParser
open PostgresGrammar PostgresGrammar.TypedTokens RelationTargetParser ObjectPrivilegeParser

private def program (eof : Nat) : Parser DefaultPrivileges := do
  expectKind "ALTER" eof
  expectKind "DEFAULT" eof
  expectKind "PRIVILEGES" eof
  let mut scopes := #[]
  for _ in [:(← get).length] do
    if ← takeKind "IN_P" then
      expectKind "SCHEMA" eof
      scopes := scopes.push (.schemas (← separated (name false eof)))
    else if ← takeKind "FOR" then
      unless ← takeKind "USER" do expectKind "ROLE" eof
      scopes := scopes.push (.roles (← separated (role eof)))
    else break
  let grant ← takeKind "GRANT"
  unless grant do expectKind "REVOKE" eof
  let only ← if grant then pure false else takeKind "GRANT"
  if only then expectKind "OPTION" eof; expectKind "FOR" eof
  let requested ← privileges eof
  expectKind "ON" eof
  let k ← if ← takeKind "TABLES" then pure DefaultPrivilegeKind.tables
    else if ← takeKind "SEQUENCES" then pure .sequences
    else if ← takeKind "TYPES_P" then pure .types
    else if ← takeKind "SCHEMAS" then pure .schemas
    else if ← takeKind "FUNCTIONS" then pure .routines
    else do expectKind "ROUTINES" eof; pure .routines
  expectKind (if grant then "TO" else "FROM") eof
  let people ← separated (grantee eof)
  let edit ← if grant then do
      let grantable ← takeKind "WITH"
      if grantable then expectKind "GRANT" eof; expectKind "OPTION" eof
      pure (PrivilegeEdit.grant grantable)
    else do
      let cascade ← takeKind "CASCADE"
      unless cascade do let _ ← takeKind "RESTRICT"; pure ()
      pure (.revoke only cascade)
  unless (← get).isEmpty do errorAt eof "unexpected default privilege clause"
  return ⟨scopes.toList,edit,requested,k,people⟩

def parse (source : String) : Except ParseError DefaultPrivileges :=
  parseWith source fun pieces eof => (program eof).run' pieces
end SQLean.Advanced.DefaultPrivilegeParser
