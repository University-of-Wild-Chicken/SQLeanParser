import SQLean.AdvancedSyntax
import SQLean.SelectIntoParser

namespace SQLean.Advanced.CursorParser
open PostgresGrammar PostgresGrammar.TypedTokens

private def signed? : List SourcePiece → Option Int
  | [p] => Int.ofNat <$> tokenInteger? p.token
  | [sign, p] => do
    let n ← tokenInteger? p.token
    if kind sign "'-'" then return -(Int.ofNat n)
    guard (kind sign "'+'")
    return Int.ofNat n
  | _ => none

private def count? (pieces : List SourcePiece) : Option (Option Int) := do
  if pieces.isEmpty then return some 1
  if pieces.length == 1 && pieces.head?.any (kind · "ALL") then return none
  return some (← signed? pieces)

private def direction? (pieces : List SourcePiece) : Option CursorDirection := do
  let first :: rest := pieces | return .forward (some 1)
  if kind first "FORWARD" then return .forward (← count? rest)
  if kind first "BACKWARD" then return .backward (← count? rest)
  if kind first "RELATIVE_P" then return .relative (← signed? rest)
  if kind first "ABSOLUTE_P" then return .absolute (← signed? rest)
  if rest.isEmpty then
    if kind first "NEXT" then return .forward (some 1)
    if kind first "PRIOR" then return .backward (some 1)
    if kind first "FIRST_P" then return .absolute 1
    if kind first "LAST_P" then return .absolute (-1)
  return .forward (← count? pieces)

private def cursorOptions : List SourcePiece → Option (List CursorOption)
  | [] => some []
  | x :: xs => do
    if kind x "NO" then
      let y :: ys := xs | none
      guard (kind y "SCROLL")
      return .noScroll :: (← cursorOptions ys)
    let option ← if kind x "SCROLL" then some CursorOption.scroll else if kind x "BINARY" then some .binary
      else if kind x "INSENSITIVE" then some .insensitive else if kind x "ASENSITIVE" then some .asensitive else none
    return option :: (← cursorOptions xs)

def parse (source : String) (query : String → Except ParseError Query) : Except ParseError CursorCommand := do
  let lexed ← (PostgresGrammar.lex source).mapError (sourceError source)
  let ps := if lexed.pieces.getLast?.any (kind · "';'") then lexed.pieces.dropLast else lexed.pieces
  let bad := fun (pieces : List SourcePiece) message => sourceError source
    ⟨(pieces.head?.map (·.token.startOffset)).getD source.utf8ByteSize, message⟩
  let first :: rest := ps | throw (bad ps "expected a cursor command")
  let name := fun p => (colId p).mapError (sourceError source)
  if kind first "CLOSE" then
    let [p] := rest | throw (bad rest "expected a single cursor name or ALL")
    if kind p "ALL" then return .close none
    return .close (some (← name p))
  if kind first "DECLARE" then
    let n :: options := rest | throw (bad rest "expected cursor name")
    let opts := options.takeWhile (fun p => !kind p "CURSOR")
    let some parsed := cursorOptions opts | throw (bad opts "invalid DECLARE cursor options")
    let _ :: tail := options.drop opts.length | throw (bad [] "expected CURSOR")
    let (hold, queryTokens) ← match tail with
      | marker :: h :: f :: remaining =>
        if (kind marker "WITH" || kind marker "WITHOUT") && kind h "HOLD" && kind f "FOR" then
          pure (some (kind marker "WITH"), remaining)
        else if kind marker "FOR" then pure (none, tail.drop 1)
        else throw (bad tail "expected [WITH/WITHOUT HOLD] FOR")
      | f :: sql => if kind f "FOR" then pure (none, sql) else throw (bad tail "expected FOR")
      | [] => throw (bad tail "expected FOR")
    let sql := reconstruct queryTokens ""
    let (body,into) ← match query sql with
      | .ok q => pure (q,none)
      | .error original => do
        let some (dest,child) := SelectIntoParser.detach sql | throw original
        pure (← query child,some dest)
    return .declare ⟨← name n, parsed, hold, body, into⟩
  if !(kind first "FETCH" || kind first "MOVE") then throw (bad ps "expected FETCH or MOVE")
  let some n := rest.getLast? | throw (bad rest "expected a cursor name")
  let args := rest.dropLast
  let dir := if args.getLast?.any (fun p => kind p "FROM" || kind p "IN_P") then args.dropLast else args
  let some d := direction? dir | throw (bad dir "invalid FETCH or MOVE direction/count")
  return .fetch (kind first "MOVE") d (← name n)

end SQLean.Advanced.CursorParser
