import SQLean.InitialCatalog.Collations
import SQLean.InitialCatalog.QueryChild

/-! Resolve deterministic collations on text literals in projection order.
Check each preceding expression before reporting a later absent name. -/
namespace SQLean.InitialCatalog.CollatedSelect
open SelectContract Advanced

def profileName := "sqlean-pg16-initial-collations-v0.1"

def conditions := ["The UTF8 database exposes the pinned encoding-compatible deterministic ICU and libc collations in pg_catalog for the names used in this query."]

private def names : Advanced.Expr → Option (List Name)
  | .literal (.text _) | .null => some []
  | .collate (.literal (.text _)) [n]
  | .collate (.literal (.text _)) ["pg_catalog",n] => do
    guard (TableNamespace.idOK n)
    return [n]
  | _ => none

private def mentions : Advanced.Expr → Option (List Name)
  | .binary op a b => do
    guard (op != .and && op != .or)
    return (← names a) ++ (← names b)
  | .pattern a b _ | .regex a b _ _ | .concat a b => do
    return (← names a) ++ (← names b)
  | .call _ args => do return (← args.mapM names).flatten
  | e => names e

private def environment (needed : List Name) : Profile :=
  let extra := needed.eraseDups.filter (fun n => (CollationEnv.builtin.lookup [n]).isNone)
  let entries := CollationEnv.builtin.entries ++
    extra.map fun n => ⟨.custom ("pg_catalog." ++ n),"pg_catalog",n,some "UTF8",true,true⟩
  Profile.basicV37.withCollations {entries := entries}

private def analyze (q : Advanced.Query) : Option (Except Name (List OutputColumn)) := do
  guard (q.ctes.isEmpty && !q.recursive && q.locking.isEmpty && q.orderBy.isEmpty &&
    q.offset.isNone && q.limit.isNone)
  let .select s := q.body | none
  guard (s.source.isNone && s.whereClause.isNone && s.groupBy.isEmpty && s.having.isNone &&
    !s.distinct && s.distinctOn.isEmpty)
  let mut found := []
  for item in s.items do
    let .expression e alias := item | none
    guard (alias.all TableNamespace.idOK)
    let ns ← mentions e
    if let some missing := ns.find? (fun n => !collationNames.contains n) then return .error missing
    found := ns ++ found
    let _ ← (checkCompleteExpr 256 (environment ns) [] .empty e).toOption
  guard (!found.isEmpty)
  let cert ← (checkQuery (environment found) [] [] q).toOption
  return .ok cert.output

structure Decision (q : Advanced.Query) where
  result : Except Name (List OutputColumn)
  checked : analyze q = some result

def decide? (q : Advanced.Query) : Option (Decision q) :=
  match h : analyze q with
  | none => none
  | some r => some ⟨r,h⟩

end SQLean.InitialCatalog.CollatedSelect
