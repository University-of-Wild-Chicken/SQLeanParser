import SQLean.PostgresGrammar.Entry
import SQLean.PostgresGrammar.Parser
import SQLean.PostgresGrammar.Generated

/-! PostgreSQL's raw parser selects a fragment grammar by supplying a private
leading terminal. The fragment subtree derives exactly the source tokens. -/
namespace SQLean.PostgresGrammar

def RawParseMode.fragmentName : RawParseMode → String
  | .default => "stmtmulti"
  | .typeName => "Typename"
  | .plpgsqlExpr => "PLpgSQL_Expr"
  | .plpgsqlAssign1 | .plpgsqlAssign2 | .plpgsqlAssign3 => "PLAssignStmt"

def RawParseMode.fragmentKind (mode : RawParseMode) : Nat :=
  -- Zero is the EOF terminal and cannot identify a fragment nonterminal.
  ((Generated.nonterminals.find? (fun entry => entry.1 == mode.fragmentName)).map Prod.snd).getD 0

private def RawParseMode.terminalName? : RawParseMode → Option String
  | .default => none
  | .typeName => some "MODE_TYPE_NAME"
  | .plpgsqlExpr => some "MODE_PLPGSQL_EXPR"
  | .plpgsqlAssign1 => some "MODE_PLPGSQL_ASSIGN1"
  | .plpgsqlAssign2 => some "MODE_PLPGSQL_ASSIGN2"
  | .plpgsqlAssign3 => some "MODE_PLPGSQL_ASSIGN3"

/-- A zero-width parser control token. Its kind is looked up independently of
lexing. A missing terminal maps to EOF, which parseTokens rejects as input. -/
def RawParseMode.marker? (mode : RawParseMode) : Option Token :=
  mode.terminalName?.map fun name => { kind := (Generated.tokenKind name).getD 0 }

def RawParseMode.parserTokens (mode : RawParseMode) (tokens : List Token) : List Token :=
  mode.marker?.toList ++ tokens

private theorem rootChildren {g : Grammar} {input : List Token} {id lhs : Nat}
    {trees : List GrammarTree} {rhs : List Symbol}
    (valid : Derives g (.nonterminal lhs) input (.rule id trees))
    (member : g.productions[id]? = some ⟨lhs, rhs⟩) :
    DerivesList g rhs input trees := by
  cases valid with
  | rule _ d h children =>
    have eq := Option.some.inj (h.symm.trans member)
    cases d
    cases eq
    exact children

private theorem oneChild {g : Grammar} {s : Symbol} {input : List Token} {tree : GrammarTree}
    (valid : DerivesList g [s] input [tree]) : Derives g s input tree := by
  cases valid with
  | cons head tail =>
    cases tail
    simpa using head

private theorem terminalSingleton {g : Grammar} {k : Nat} {ts : List Token} {t : GrammarTree}
    (h : Derives g (.terminal k) ts t) : ∃ tok, ts = [tok] ∧ t = .terminal tok := by
  cases h
  exact ⟨_, rfl, rfl⟩

private theorem afterMarker {g : Grammar} {s : Symbol} {marker : Token} {input : List Token}
    {mt tree : GrammarTree}
    (valid : DerivesList g [.terminal marker.kind, s] (marker :: input) [mt, tree]) :
    mt = .terminal marker ∧ Derives g s input tree := by
  generalize ht : marker :: input = tokens at valid
  cases valid with
  | cons head tail =>
    obtain ⟨tok, rfl, rfl⟩ := terminalSingleton head
    simp at ht
    exact ⟨by rw [ht.1], by rw [ht.2]; exact oneChild tail⟩

/-- The selected fragment occupies the only payload position of the outer
production. In a non-default mode its sibling is the exact control terminal. -/
def RawParseMode.IsFragmentChild (mode : RawParseMode) (outer fragment : GrammarTree) : Prop :=
  ∃ id, outer = .rule id (mode.marker?.toList.map GrammarTree.terminal ++ [fragment])

/-- Extract the immediate fragment child and its derivation from the parser's
actual tree. Check the root's production against the selected entry mode. -/
def RawParseMode.fragment? (mode : RawParseMode) (input : List Token)
    (certificate : Certificate Generated.grammar (mode.parserTokens input)) :
    Option { tree // Derives Generated.grammar (.nonterminal mode.fragmentKind) input tree ∧
      mode.IsFragmentChild certificate.tree tree } :=
  let g := Generated.grammar
  let s := Symbol.nonterminal mode.fragmentKind
  match hm : mode.marker?, ht : certificate.tree with
  | none, .rule id [child] =>
    if member : g.productions[id]? = some ⟨g.startSymbol, [s]⟩ then
      some ⟨child, by
        have valid := certificate.valid
        rw [ht] at valid
        have children := rootChildren valid member
        constructor
        · simpa [RawParseMode.parserTokens, hm] using oneChild children
        · exact ⟨id, by simp [hm]⟩⟩
    else none
  | some marker, .rule id [markerTree, child] =>
    if member : g.productions[id]? = some ⟨g.startSymbol, [.terminal marker.kind, s]⟩ then
      some ⟨child, by
        have valid := certificate.valid
        rw [ht] at valid
        have children := rootChildren valid member
        obtain ⟨treeEq, fragment⟩ := afterMarker (marker := marker) (mt := markerTree)
          (input := input) (tree := child) (s := s)
          (by simpa [RawParseMode.parserTokens, hm] using children)
        exact ⟨fragment, id, by simp [hm, treeEq]⟩⟩
    else none
  | _, _ => none

end SQLean.PostgresGrammar
