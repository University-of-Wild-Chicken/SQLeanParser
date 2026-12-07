import SQLean.TransactionSyntax
import SQLean.PostgresGrammar.TypedTokens

namespace SQLean.Advanced.TransactionParser
open PostgresGrammar PostgresGrammar.TypedTokens

def keywords := ["begin", "start", "commit", "end", "rollback", "abort", "savepoint", "release"]

private def modes : List (List String × TransactionMode) := [
  (["ISOLATION", "LEVEL", "READ", "UNCOMMITTED"], .isolation .readUncommitted),
  (["ISOLATION", "LEVEL", "READ", "COMMITTED"], .isolation .readCommitted),
  (["ISOLATION", "LEVEL", "REPEATABLE", "READ"], .isolation .repeatableRead),
  (["ISOLATION", "LEVEL", "SERIALIZABLE"], .isolation .serializable),
  (["READ", "ONLY"], .readOnly true), (["READ", "WRITE"], .readOnly false),
  (["DEFERRABLE"], .deferrable true), (["NOT", "DEFERRABLE"], .deferrable false)]

private def matchesKinds : List SourcePiece → List String → Bool
  | _, [] => true
  | p :: pieces, k :: kinds => kind p k && matchesKinds pieces kinds
  | [], _ :: _ => false

def parseModes (noUnit : List SourcePiece) (eof : Nat) : Except LexError (List TransactionMode) := do
  let bad := fun (pieces : List SourcePiece) msg => LexError.mk ((pieces.head?.map (·.token.startOffset)).getD eof) msg
  let mut remaining := noUnit
  let mut parsed := #[]
  for _ in [:noUnit.length] do
    if remaining.isEmpty then break
    let some (words, mode) := modes.find? (matchesKinds remaining ·.1)
      | throw (bad remaining "expected a transaction mode")
    parsed := parsed.push mode
    remaining := remaining.drop words.length
    if remaining.head?.any (kind · "','") then
      remaining := remaining.tail!
      if remaining.isEmpty then throw (bad [] "expected a transaction mode after comma")
  return parsed.toList

private def command (pieces : List SourcePiece) (eof : Nat) : Except LexError TransactionStatement := do
  let bad := fun (atPieces : List SourcePiece) message =>
    LexError.mk ((atPieces.head?.map (·.token.startOffset)).getD eof) message
  let first :: rest := pieces | throw (bad [] "expected a transaction command")
  let noUnit := if rest.head?.any (fun p => kind p "TRANSACTION" || kind p "WORK") then rest.tail! else rest
  if kind first "BEGIN_P" || kind first "START" then
    let start := kind first "START"
    if start && !rest.head?.any (kind · "TRANSACTION") then throw (bad rest "expected TRANSACTION after START")
    return .begin (if start then .start else .begin) (← parseModes noUnit eof)
  let name := fun (args : List SourcePiece) (allowMarker : Bool) => do
    match args with
    | [p] => colId p
    | [marker, p] =>
      if allowMarker && kind marker "SAVEPOINT" then colId p
      else throw (bad args "expected one savepoint identifier")
    | _ => throw (bad args "expected one savepoint identifier")
  if kind first "SAVEPOINT" then return .savepoint (← name rest false)
  if kind first "RELEASE" then return .release (← name rest true)
  if kind first "ROLLBACK" && noUnit.head?.any (kind · "TO") then
    return .rollbackTo (← name noUnit.tail! true)
  let chain ← match noUnit with
    | [] => pure false
    | [a, b] => if kind a "AND" && kind b "CHAIN" then pure true else throw (bad noUnit "expected AND [NO] CHAIN")
    | [a, b, c] => if kind a "AND" && kind b "NO" && kind c "CHAIN" then pure false else throw (bad noUnit "expected AND [NO] CHAIN")
    | _ => throw (bad noUnit "expected AND [NO] CHAIN")
  if kind first "COMMIT" || kind first "END_P" then return .commit chain
  if kind first "ROLLBACK" || kind first "ABORT_P" then return .rollback chain
  throw (bad pieces "unknown transaction command")

def twoPhase? (source : String) : Option TwoPhaseCommand := do
  let lexed ← (PostgresGrammar.lex source).toOption
  let parts := if lexed.pieces.getLast?.any (kind · "';'") then lexed.pieces.dropLast else lexed.pieces
  let [a,b,c] := parts | none
  guard (kind c "SCONST")
  let gid ← c.value?
  if kind a "PREPARE" && kind b "TRANSACTION" then return .prepare gid
  guard (kind b "PREPARED" && (kind a "COMMIT" || kind a "ROLLBACK"))
  return .finish (kind a "COMMIT") gid

def parse (source : String) : Except ParseError TransactionStatement := parseWith source command

end SQLean.Advanced.TransactionParser
