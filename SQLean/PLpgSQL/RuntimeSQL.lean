import SQLean.AdvancedParser
import SQLean.ConversionContract.Spec
import SQLean.PostgresGrammar.ReductionErrors

/-! Specialize one PL/pgSQL varchar argument in a command. Require a
single unqualified relation and reparse the complete resulting statement
through the PostgreSQL grammar, reduction checks and typed parser. -/
namespace SQLean.PLpgSQL.RuntimeSQL
open Advanced

def simpleIdentifier (n : String) : Bool :=
  ConversionContract.nameOk n && n.toList.all (fun c => c == '_' || ('a' ≤ c && c ≤ 'z') || c.isDigit) &&
    !n.toList.head?.any Char.isDigit

def command (name : Name) (e : Advanced.Expr) : Option PLCommand := do
  guard (simpleIdentifier name)
  let .concat (.concat (.literal (.text head)) (.parameter (.numbered 1))) (.literal (.text tail)) := e | none
  let text := head ++ name ++ tail
  guard (text.utf8ByteSize ≤ 4096 && !text.contains ';' && !text.contains (Char.ofNat 0))
  let parsed ← (PostgresGrammar.parse text).toOption
  guard (PostgresGrammar.ReductionErrors.first parsed.lexical.pieces parsed.grammatical.tree).isNone
  match ← (Advanced.parse text).toOption with
  | .insert i => do guard (i.table == name && i.schema.isNone); return .template (.insert i)
  | .query q => do
    let .select sel := q.body | none
    guard (q.ctes.isEmpty && sel.source == some (.table name none [] none))
    return .template (.query q)
  | _ => none

end SQLean.PLpgSQL.RuntimeSQL
