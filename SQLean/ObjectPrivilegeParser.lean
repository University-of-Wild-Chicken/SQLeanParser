import SQLean.RelationTargetParser
import SQLean.CreateSchemaParser

namespace SQLean.Advanced.ObjectPrivilegeParser
open PostgresGrammar PostgresGrammar.TypedTokens RelationTargetParser

def separated (p : Parser α) : Parser (List α) := do
  let mut values := #[← p]
  for _ in [:(← get).length] do
    unless ← takeKind "','" do break
    values := values.push (← p)
  return values.toList

private def columns (eof : Nat) : Parser (List Name) := do
  unless ← takeKind "'('" do return []
  let ns ← separated (name false eof)
  expectKind "')'" eof
  return ns

def privileges (eof : Nat) : Parser PrivilegeSelection := do
  if ← takeKind "ALL" then
    let _ ← takeKind "PRIVILEGES"
    return .all (← columns eof)
  let entry : Parser AccessPrivilege := do
    let tokens ← get
    if ← takeKind "ALTER" then
      if ← takeKind "SYSTEM_P" then return ⟨"alter system",[]⟩
      set tokens
    let n ← name true eof
    return ⟨n, ← columns eof⟩
  return .listed (← separated entry)

private def objectKind (eof : Nat) : Parser PrivilegeObjectKind := do
  if ← takeKind "FOREIGN" then
    if ← takeKind "SERVER" then return .foreignServer
    expectKind "DATA_P" eof
    expectKind "WRAPPER" eof
    return .foreignWrapper
  for (token,k) in [("SEQUENCE",PrivilegeObjectKind.sequence), ("DATABASE",.database), ("SCHEMA",.schema),
      ("DOMAIN_P",.domain), ("TYPE_P",.typeName), ("LANGUAGE",.language), ("TABLESPACE",.tablespace)] do
    if ← takeKind token then return k
  let _ ← takeKind "TABLE"
  return .table

private def targets (eof : Nat) : Parser PrivilegeTargets := do
  if ← takeKind "ALL" then
    let sequences ← takeKind "SEQUENCES"
    unless sequences do expectKind "TABLES" eof
    expectKind "IN_P" eof
    expectKind "SCHEMA" eof
    return .inSchemas sequences (← separated (name false eof))
  let k ← objectKind eof
  let refs ← separated (qualified eof)
  return .objects k refs

def role (eof : Nat) : Parser SchemaRole := do
  let r :: rest ← get | errorAt eof "expected a grantee"
  set rest
  liftM (CreateSchemaParser.role r)

def grantee (eof : Nat) : Parser SchemaRole := do
  let _ ← takeKind "GROUP_P"
  role eof

def parse (sql : String) : Except ParseError ObjectPrivileges :=
  parseWith sql fun pieces eof => (do
    let grant ← takeKind "GRANT"
    unless grant do expectKind "REVOKE" eof
    let optionOnly ← if grant then pure false else takeKind "GRANT"
    if optionOnly then expectKind "OPTION" eof; expectKind "FOR" eof
    let requests ← privileges eof
    expectKind "ON" eof
    let objects ← targets eof
    expectKind (if grant then "TO" else "FROM") eof
    let recipients ← separated (grantee eof)
    let withOption ← if grant then takeKind "WITH" else pure false
    if withOption then expectKind "GRANT" eof; expectKind "OPTION" eof
    let issuer ← if ← takeKind "GRANTED" then do expectKind "BY" eof; pure (some (← role eof)) else pure none
    let cascade ← if grant then pure false else takeKind "CASCADE"
    if !grant && !cascade then let _ ← takeKind "RESTRICT"; pure ()
    unless (← get).isEmpty do errorAt eof "unexpected object privilege clause"
    return ObjectPrivileges.mk (if grant then .grant withOption else .revoke optionOnly cascade) requests objects recipients issuer
    ).run' pieces

end SQLean.Advanced.ObjectPrivilegeParser
