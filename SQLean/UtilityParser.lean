import SQLean.AdvancedSyntax
import SQLean.PostgresGrammar.TypedTokens

namespace SQLean.Advanced.UtilityParser
open PostgresGrammar PostgresGrammar.TypedTokens

def keywords := ["listen", "unlisten", "notify", "checkpoint", "discard"]

private def command (pieces : List SourcePiece) (endOffset : Nat) : Except LexError UtilityStatement := do
  let head :: rest := pieces | throw ⟨endOffset, "expected a utility statement"⟩
  let bad := fun (remaining : List SourcePiece) message =>
    LexError.mk ((remaining.head?.map (·.token.startOffset)).getD endOffset) message
  if kind head "CHECKPOINT" then
    if rest.isEmpty then return .checkpoint
    throw (bad rest "unexpected input after CHECKPOINT")
  let arg :: tail := rest | throw (bad rest "utility statement requires an argument")
  if kind head "NOTIFY" then
    let name ← colId arg
    if tail.isEmpty then return .notify name none
    if let [comma, payload] := tail then
      if kind comma "','" && kind payload "SCONST" then
        if let some value := payload.value? then return .notify name (some value)
    throw (bad tail "expected a comma and a string literal after the NOTIFY channel")
  if !tail.isEmpty then throw (bad tail "unexpected trailing utility input")
  if kind head "LISTEN" then return .listen (← colId arg)
  if kind head "UNLISTEN" then
    if kind arg "'*'" then return .unlisten none
    return .unlisten (some (← colId arg))
  if kind head "DISCARD" then
    if kind arg "ALL" then return .discard .all
    if kind arg "TEMP" || kind arg "TEMPORARY" then return .discard .temp
    if kind arg "PLANS" then return .discard .plans
    if kind arg "SEQUENCES" then return .discard .sequences
    throw (bad rest "expected ALL, TEMP, TEMPORARY, PLANS or SEQUENCES")
  throw (bad pieces "unknown utility statement")

def parse (source : String) : Except ParseError UtilityStatement := parseWith source command

end SQLean.Advanced.UtilityParser
