import SQLean.RelationTargetParser

namespace SQLean.Advanced.TransactionControlParser
open PostgresGrammar PostgresGrammar.TypedTokens RelationTargetParser

private def modes : List (List String × TableLockMode) :=
  [(["ACCESS", "SHARE"], .accessShare), (["ROW", "SHARE"], .rowShare), (["ROW", "EXCLUSIVE"], .rowExclusive),
   (["SHARE", "UPDATE", "EXCLUSIVE"], .shareUpdateExclusive), (["SHARE", "ROW", "EXCLUSIVE"], .shareRowExclusive),
   (["SHARE"], .share), (["EXCLUSIVE"], .exclusive), (["ACCESS", "EXCLUSIVE"], .accessExclusive)]

private def lockMode (eof : Nat) : Parser TableLockMode := do
  unless ← takeKind "IN_P" do return .accessExclusive
  let pieces ← get
  for (symbols, mode) in modes do
    let required := symbols ++ ["MODE"]
    if required.length ≤ pieces.length && (pieces.zip required).all (fun (p, k) => kind p k) then
      set (pieces.drop required.length)
      return mode
  errorAt eof "expected a PostgreSQL table lock mode"

private def targets (element : Parser α) : Parser (α × List α) := do
  let first ← element
  let mut rest := #[]
  for _ in [:(← get).length] do
    unless ← takeKind "','" do break
    rest := rest.push (← element)
  return (first, rest.toList)

private def command (eof : Nat) : Parser TransactionControl := do
  let cmd ← if ← takeKind "LOCK_P" then do
    let _ ← takeKind "TABLE"
    let (first, rest) ← targets (target eof)
    pure (.lockTable first rest (← lockMode eof) (← takeKind "NOWAIT"))
  else do
    expectKind "SET" eof
    expectKind "CONSTRAINTS" eof
    let names ← if ← takeKind "ALL" then pure none else some <$> targets (qualified eof)
    let defer ← takeKind "DEFERRED"
    unless defer do expectKind "IMMEDIATE" eof
    pure (.setConstraints names defer)
  unless (← get).isEmpty do errorAt eof "unexpected trailing transaction control input"
  return cmd

def parse (source : String) : Except ParseError TransactionControl :=
  parseWith source (fun pieces eof => (command eof).run' pieces)

end SQLean.Advanced.TransactionControlParser
