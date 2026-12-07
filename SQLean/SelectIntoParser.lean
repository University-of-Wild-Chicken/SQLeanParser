import SQLean.RelationTargetParser
import SQLean.PostgresGrammar

namespace SQLean.Advanced.SelectIntoParser
open PostgresGrammar PostgresGrammar.TypedTokens RelationTargetParser

private def symbol (rule : Nat) : Option String := do
  let d ← Generated.grammar.productions[rule]?
  let s ← Generated.nonterminals.find? (fun e => e.2 == d.lhs)
  return s.1

private def tokens : GrammarTree → List PostgresGrammar.Token
  | .terminal t => [t]
  | .rule _ children => children.flatMap tokens

/-- Only the leftmost SELECT can give a whole statement its INTO target.
Skip CTE definitions, expressions, derived tables and sibling set operands. -/
private def intoTokens (fuel : Nat) (tree : GrammarTree) : Option (List PostgresGrammar.Token) := do
  let fuel + 1 := fuel | none
  let .rule r children := tree | none
  let name ← symbol r
  if name == "into_clause" then
    let ts := tokens tree
    guard (!ts.isEmpty)
    return ts
  let path := ["parse_toplevel","stmtmulti","toplevel_stmt","stmt","ViewStmt","CreateAsStmt","CreateMatViewStmt","SelectStmt",
               "select_no_parens","select_with_parens","select_clause","simple_select","into_clause"]
  guard (path.contains name)
  -- An empty stmtmulti prefix can precede the sole statement after leading semicolons.
  if name == "stmtmulti" then return ← children.findSome? (intoTokens fuel)
  let child ← children.find? (fun | .rule k _ => (symbol k).any path.contains | _ => false)
  intoTokens fuel child

private def target (eof : Nat) : RelationTargetParser.Parser SelectIntoTarget := do
  expectKind "INTO" eof
  let hasScope ← if ← takeKind "LOCAL" then pure true else takeKind "GLOBAL"
  let temp ← if ← takeKind "TEMP" then pure true else takeKind "TEMPORARY"
  if hasScope && !temp then errorAt eof "LOCAL and GLOBAL require TEMPORARY"
  let mode ← if temp then pure IntoPersistence.temporary else if ← takeKind "UNLOGGED" then pure .unlogged else pure .permanent
  let _ ← takeKind "TABLE"
  let relation ← qualified eof
  unless (← get).isEmpty do errorAt eof "invalid SELECT INTO relation name"
  return ⟨mode,relation⟩

/-- The retained statement text excludes exactly the pinned grammar's target clause. -/
def detach (source : String) : Option (SelectIntoTarget × String) := do
  let parsed ← (PostgresGrammar.parse source).toOption
  let ts ← intoTokens (parsed.lexical.pieces.length + 16) parsed.grammatical.tree
  let lo := (← ts.head?).startOffset
  let hi := (← ts.getLast?).endOffset
  let before := parsed.lexical.pieces.takeWhile (fun p => p.token.startOffset < lo)
  let remaining := parsed.lexical.pieces.drop before.length
  let within := remaining.takeWhile (fun p => p.token.endOffset ≤ hi)
  let after := remaining.drop within.length
  let dest ← ((target hi).run' within).toOption
  return (dest,reconstruct before " " ++ reconstruct after parsed.lexical.trailing)

/-- Follow the outer SELECT's single FROM range down to its parenthesized query.
Expressions, CTEs, joins and other ranges cannot supply this child. -/
private def derivedTokens (fuel : Nat) (tree : GrammarTree) : Option (List PostgresGrammar.Token) := do
  let fuel + 1 := fuel | none
  let .rule r children := tree | none
  let name ← symbol r
  let path := ["parse_toplevel","stmtmulti","toplevel_stmt","stmt","SelectStmt","select_no_parens",
               "select_clause","simple_select","from_clause","from_list","table_ref"]
  guard (path.contains name)
  if name == "table_ref" then
    let range ← children.find? fun | .rule k _ => symbol k == some "select_with_parens" | _ => false
    return tokens range
  children.findSome? (derivedTokens fuel)

/-- Extract the child by PostgreSQL token byte offsets. The temporary one-row
query lets the ordinary SELECT parser read the surrounding clauses and alias. -/
def derivedInput? (source : String) : Option (String × String) := do
  let parsed ← (PostgresGrammar.parse source).toOption
  let ts ← derivedTokens (parsed.lexical.pieces.length + 16) parsed.grammatical.tree
  let first ← ts.head?
  let last ← ts.getLast?
  guard (first.lexeme == "(" && last.lexeme == ")")
  let bytes := source.toUTF8
  let before ← String.fromUTF8? (bytes.extract 0 first.startOffset)
  let child ← String.fromUTF8? (bytes.extract first.endOffset last.startOffset)
  let after ← String.fromUTF8? (bytes.extract last.endOffset bytes.size)
  return (before ++ "(SELECT 1)" ++ after, child)

end SQLean.Advanced.SelectIntoParser
