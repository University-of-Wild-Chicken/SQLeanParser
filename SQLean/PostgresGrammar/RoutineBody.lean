import SQLean.PostgresGrammar
import SQLean.PostgresGrammar.ReductionErrors

namespace SQLean.PostgresGrammar

/-- A quoted AS literal can contain invalid SQL while its enclosing CREATE
statement passes raw parsing. Keep scanner, syntax and reduction diagnostics at
the body-validation stage. Resource failures have no PostgreSQL SQLSTATE. -/
def routineBodyError? (text : String) : Option String :=
  match parse text with
  | .ok p => (ReductionErrors.first p.lexical.pieces p.grammatical.tree).map (·.reason.sqlstate)
  | .error (.grammatical (.syntax ..)) => some "42601"
  | .error (.lexical err) =>
    if ["unterminated block comment","unterminated quoted token","unterminated escape string",
      "unterminated dollar-quoted string","zero-length delimited identifier"].contains err.message then
      some "42601"
    else none
  | _ => none

private def leaves : GrammarTree → List Token
  | .terminal tok => [tok]
  | .rule _ children => children.flatMap leaves

private def bodyLiteral (grammar : Grammar) (symbol : Nat) : GrammarTree → Option PostgresGrammar.Token
  | .terminal _ => none
  | t@(.rule rule children) =>
    if (grammar.productions[rule]?).any (·.lhs == symbol) then
      match leaves t with | [token] => some token | _ => none
    else (children.map (bodyLiteral grammar symbol)).findSome? id

/-- Decode the single literal selected by the upstream func_as production. -/
def quotedRoutineLiteral? (declaration : String) : Option String := do
  let parsed ← (PostgresGrammar.parse declaration).toOption
  let symbol ← Generated.nonterminals.find? (·.1 == "func_as")
  let token ← bodyLiteral Generated.grammar symbol.2 parsed.grammatical.tree
  let piece ← parsed.lexical.pieces.find? (·.token == token)
  guard (Generated.tokenKind "SCONST" == some token.kind)
  piece.value?

end SQLean.PostgresGrammar
