import SQLean.PostgresGrammar
import Lean.Data.Json

namespace SQLean.PostgresGrammar
open Lean (toJson)
set_option maxRecDepth 8192

def GrammarTree.productionIds : GrammarTree → List Nat
  | .terminal _ => []
  | .rule production children => production :: children.flatMap GrammarTree.productionIds

private def nonterminalName (names : Array (String × Nat)) (symbol : Nat) : String :=
  (names.find? (fun pair => pair.2 == symbol)).map Prod.fst |>.getD "unknown"

/-- Stop at each outer stmt so function-body statements are not miscounted
as additional top-level source examples. Empty statements contribute no family. -/
def GrammarTree.statementFamilies (grammar : Grammar) (names : Array (String × Nat)) :
    GrammarTree → List String
  | .terminal _ => []
  | .rule production children =>
      match grammar.productions[production]? with
      | none => []
      | some definition =>
          let name := nonterminalName names definition.lhs
          if name == "stmt" then definition.rhs.filterMap fun symbol => match symbol with
            | .nonterminal kind => some (nonterminalName names kind)
            | .terminal _ => none
          else if name == "TransactionStmtLegacy" then [name]
          else if ["parse_toplevel", "stmtmulti", "toplevel_stmt"].contains name then
            children.flatMap (GrammarTree.statementFamilies grammar names)
          else []

/-- JSON is an inspectable report of an in-process proof-carrying result,
not an independently serialized proof object. -/
def reportMode (mode : RawParseMode) (source : String) (fuel : Nat := 1000000) (proveRejection := false)
    (includePreorder := false) : Lean.Json × UInt32 :=
  let common : List (String × Lean.Json) := [
    ("profile", toJson "postgresql-16.15-grammar-v0.1"),
    ("postgresqlCommit", toJson "f0595c3d839debdb140903621c1b44a4f4d86256"),
    ("staticValidity", toJson "not-checked"),
    ("grammarSemanticActions", toJson "not-checked")] ++
    (if mode == .default then [] else [("parseMode", toJson mode.label)])
  match parseMode mode source fuel with
  | .ok parsed =>
      let tokens := parsed.lexical.tokens.map fun token => Lean.Json.mkObj [
        ("kind", toJson ((Generated.terminals.find?
          (fun info => info.symbol == token.kind)).map (·.name) |>.getD "unknown")),
        ("lexeme", toJson token.lexeme), ("start", toJson token.startOffset),
        ("end", toJson token.endOffset)]
      let families := if mode == .default then
        parsed.grammatical.tree.statementFamilies Generated.grammar Generated.nonterminals
        else []
      let root := if mode == .default then [] else [("fragmentRoot", toJson mode.fragmentName)]
      let ids := parsed.grammatical.tree.productionIds
      let preorder := if includePreorder then [("productionPreorder", toJson ids)] else []
      (Lean.Json.mkObj (common ++ root ++ preorder ++ [
        ("status", toJson "grammar-accepted"),
        ("evidence", toJson "context-free-derivation"),
        ("productionIds", toJson ids.eraseDups),
        ("statementFamilies", toJson families),
        ("sourcePreservation", toJson "exact"),
        ("sql", toJson parsed.render), ("tokens", toJson tokens)]), 0)
  | .error error =>
      let inconclusive := match error with
        | .grammatical .inconclusive => true
        | _ => false
      let excluded := if proveRejection && !inconclusive then exclude? mode source else none
      let negative := excluded.toList.flatMap fun witness => [
        ("sql", toJson (reconstruct witness.lexical.pieces witness.lexical.trailing)),
        ("sourcePreservation", toJson "exact"), ("chartEntries", toJson witness.excluded.chart.size)]
      (Lean.Json.mkObj (common ++ negative ++ [
        ("status", toJson (if inconclusive then "inconclusive" else "grammar-rejected")),
        ("evidence", toJson (if excluded.isSome then "context-free-exclusion" else "none")), ("diagnostic", toJson (reprStr error))]),
        if inconclusive then 4 else 1)

/-- Report a full SQL statement list in PostgreSQL's default raw parse mode. -/
def report (source : String) (fuel : Nat := 1000000) : Lean.Json × UInt32 :=
  reportMode .default source fuel

end SQLean.PostgresGrammar
