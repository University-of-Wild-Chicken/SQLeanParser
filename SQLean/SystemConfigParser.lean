import SQLean.GucSyntax
import SQLean.PostgresGrammar.TypedTokens

namespace SQLean.Advanced.SystemConfigParser
open PostgresGrammar PostgresGrammar.TypedTokens

def path (eof : Nat) : List SourcePiece → Except LexError (List String)
  | [] => throw ⟨eof,"expected a parameter name"⟩
  | [p] => return [← colId p]
  | p :: dot :: tail => do
    unless kind dot "'.'" do throw ⟨dot.token.startOffset,"expected a dotted parameter name"⟩
    return (← colId p) :: (← path eof tail)

private def number (p : SourcePiece) (negative : Bool) : Except LexError ConfigValue := do
  if let some n := tokenInteger? p.token then return .integer (if negative then -(n : Int) else n)
  if kind p "FCONST" then return .numeric ((if negative then "-" else "") ++ p.token.lexeme)
  throw ⟨p.token.startOffset,"expected a numeric setting value"⟩

def value (eof : Nat) : List SourcePiece → Except LexError ConfigValue
  | [p] => do
    if kind p "SCONST" || kind p "IDENT" then
      if let some s := p.value? then return .text s
    if let some kw := Generated.keyword p.token.lexeme.toLower then
      if kw.symbol == p.token.kind && (kw.category != "RESERVED_KEYWORD" || ["true","false","on"].contains kw.spelling) then
        return .text kw.spelling
    number p false
  | [sign,p] => do
    unless kind sign "'+'" || kind sign "'-'" do throw ⟨sign.token.startOffset,"expected a numeric sign"⟩
    number p (kind sign "'-'")
  | _ => throw ⟨eof,"expected one configuration value"⟩

def values (eof : Nat) (vals : List SourcePiece) : Except LexError (List ConfigValue) := do
  let groups := vals.foldl (init := ([[]] : List (List SourcePiece))) fun groups p =>
    if kind p "','" then [] :: groups else (p :: groups.head!) :: groups.tail
  groups.reverse.mapM (fun ps => value eof ps.reverse)

def parse (source : String) : Except ParseError SystemConfig := parseWith source fun pieces eof => do
  let _ :: _ :: op :: args := pieces | throw ⟨eof,"incomplete ALTER SYSTEM command"⟩
  if kind op "RESET" then
    if let [p] := args then if kind p "ALL" then return .resetAll
    return .reset (← path eof args)
  unless kind op "SET" do throw ⟨op.token.startOffset,"expected SET or RESET"⟩
  let (key,rest) := args.span fun p => !(kind p "TO" || kind p "'='")
  let _ :: vals := rest | throw ⟨eof,"expected TO or ="⟩
  let n ← path eof key
  if let [p] := vals then if kind p "DEFAULT" then return .set n none
  return .set n (some (← values eof vals))

end SQLean.Advanced.SystemConfigParser
