import SQLean.PostgresGrammar.Exclusion
import SQLean.PostgresGrammar.Lexer
import SQLean.PostgresGrammar.RawParseMode

/-! The PostgreSQL 16 grammar API returns a concrete syntax tree and a
kernel-checked derivation over the pinned productions. Its source renderer
preserves the input exactly. SQL typing, name resolution, C semantic actions,
and execution remain distinct from this grammar-level certificate. -/
namespace SQLean.PostgresGrammar

inductive ParseFailure where
  | lexical (error : LexError)
  | grammatical (error : Failure)
  deriving Repr

structure Parsed (source : String) where
  lexical : Lexed source
  grammatical : Certificate Generated.grammar lexical.tokens

private def parseSource (source : String) (parserTokens : List Token → List Token) (fuel : Nat) :
    Except ParseFailure ((lexical : Lexed source) ×
      Certificate Generated.grammar (parserTokens lexical.tokens)) := do
  let lexical ← (lex source).mapError .lexical
  let grammatical ← (parseTokens Generated.grammar Generated.tables
    (parserTokens lexical.tokens) fuel).mapError .grammatical
  pure ⟨lexical, grammatical⟩

def parse (source : String) (fuel : Nat := 1000000) : Except ParseFailure (Parsed source) := do
  let ⟨lexical, grammatical⟩ ← parseSource source id fuel
  pure ⟨lexical, grammatical⟩

def Parsed.render {source : String} (parsed : Parsed source) : String :=
  reconstruct parsed.lexical.pieces parsed.lexical.trailing

theorem Parsed.render_exact {source : String} (parsed : Parsed source) :
    parsed.render = source :=
  parsed.lexical.preserved

theorem Parsed.grammar_valid {source : String} (parsed : Parsed source) :
    Derives Generated.grammar (.nonterminal Generated.grammar.startSymbol)
      parsed.lexical.tokens parsed.grammatical.tree :=
  parsed.grammatical.valid

/-- A complete entry-mode derivation and its fragment subtree. Only the
outer derivation sees the control token injected by PostgreSQL's raw parser. -/
structure ModeParsed (mode : RawParseMode) (source : String) where
  lexical : Lexed source
  grammatical : Certificate Generated.grammar (mode.parserTokens lexical.tokens)
  fragmentTree : GrammarTree
  fragment_valid : Derives Generated.grammar (.nonterminal mode.fragmentKind)
    lexical.tokens fragmentTree
  fragment_child : mode.IsFragmentChild grammatical.tree fragmentTree

def parseMode (mode : RawParseMode) (source : String) (fuel : Nat := 1000000) :
    Except ParseFailure (ModeParsed mode source) := do
  let ⟨lexical, grammatical⟩ ← parseSource source mode.parserTokens fuel
  let some fragment := mode.fragment? lexical.tokens grammatical
    | throw (.grammatical (.invalidTables "unexpected production for raw parser entry mode"))
  pure ⟨lexical, grammatical, fragment.val, fragment.property.1, fragment.property.2⟩

def ModeParsed.render {mode : RawParseMode} {source : String} (parsed : ModeParsed mode source) :
    String := reconstruct parsed.lexical.pieces parsed.lexical.trailing

theorem ModeParsed.render_exact {mode : RawParseMode} {source : String}
    (parsed : ModeParsed mode source) : parsed.render = source :=
  parsed.lexical.preserved

theorem ModeParsed.grammar_valid {mode : RawParseMode} {source : String}
    (parsed : ModeParsed mode source) :
    Derives Generated.grammar (.nonterminal Generated.grammar.startSymbol)
      (mode.parserTokens parsed.lexical.tokens) parsed.grammatical.tree :=
  parsed.grammatical.valid

/-- Failure to find an exclusion chart says nothing about derivability. A
successful search binds the negative proof to the actual source lexer result. -/
structure Rejected (mode : RawParseMode) (source : String) where
  lexical : Lexed source
  scanned : lex source = .ok lexical
  excluded : Exclusion.Certificate Generated.grammar (mode.parserTokens lexical.tokens)

def exclude? (mode : RawParseMode) (source : String) (maxTokens := 16) (depth := 64) :
    Option (Rejected mode source) := do
  match h : lex source with
  | .error _ => none
  | .ok lexical =>
    let ts := mode.parserTokens lexical.tokens
    guard (ts.length ≤ maxTokens)
    return ⟨lexical,h,← Exclusion.check Generated.grammar ts depth⟩

theorem Rejected.no_tree (r : Rejected mode source) (tree : GrammarTree) :
    ¬ Derives Generated.grammar (.nonterminal Generated.grammar.startSymbol)
      (mode.parserTokens r.lexical.tokens) tree := r.excluded.excludes tree

end SQLean.PostgresGrammar
