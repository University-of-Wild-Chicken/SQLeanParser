import SQLean.CreateSchemaSyntax
import SQLean.PostgresGrammar.TypedTokens

namespace SQLean.Advanced.CreateSchemaParser
open PostgresGrammar PostgresGrammar.TypedTokens

def writtenRole (p : SourcePiece) : Except LexError SchemaRole := do
  if kind p "CURRENT_ROLE" then return .currentRole
  if kind p "CURRENT_USER" then return .currentUser
  if kind p "SESSION_USER" then return .sessionUser
  let name ← match Generated.keyword p.token.lexeme.toLower with
    | some k => if k.symbol == p.token.kind && k.category == "TYPE_FUNC_NAME_KEYWORD" then pure k.spelling else colId p
    | none => colId p
  return if name == "public" then .publicRole else .named name

def role (p : SourcePiece) : Except LexError SchemaRole := do
  let r ← writtenRole p
  if r == .named "none" then throw ⟨p.token.startOffset, "role name none is reserved"⟩
  return r

def parseAfterSchema (source : String) (remaining : List SourcePiece) : Except ParseError CreateSchema := do
  let args := if remaining.getLast?.any (kind · "';'") then remaining.dropLast else remaining
  let (ifNotExists, tail) := match args with
    | a :: b :: c :: rest => if kind a "IF_P" && kind b "NOT" && kind c "EXISTS" then (true, rest) else (false, args)
    | _ => (false, args)
  let target : Except LexError SchemaTarget := do
    match tail with
    | [n] => return .named (← colId n) none
    | [a, r] => if kind a "AUTHORIZATION" then return .authorization (← role r)
    | [n, a, r] => if kind a "AUTHORIZATION" then return .named (← colId n) (some (← role r))
    | _ => pure ()
    throw ⟨(tail.head?.map (·.token.startOffset)).getD source.utf8ByteSize,
      "expected a schema name, an AUTHORIZATION role, or both"⟩
  return ⟨ifNotExists, ← target.mapError (sourceError source)⟩

end SQLean.Advanced.CreateSchemaParser
