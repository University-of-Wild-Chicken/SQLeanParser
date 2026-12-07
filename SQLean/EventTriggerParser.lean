import SQLean.RelationTargetParser
import SQLean.EventTriggerSyntax
namespace SQLean.Advanced.EventTriggerParser
open PostgresGrammar PostgresGrammar.TypedTokens RelationTargetParser

private def tag (eof : Nat) : Parser String := do
  let x :: xs := ← get | errorAt eof "expected a command tag"
  if kind x "SCONST" then
    if let some s := x.value? then set xs; return s
  errorAt eof "expected a command tag string"

private def filter (eof : Nat) : Parser EventFilter := do
  let n ← name false eof
  expectKind "IN_P" eof
  expectKind "'('" eof
  let mut vals := #[← tag eof]
  for _ in [:(← get).length] do
    unless ← takeKind "','" do break
    vals := vals.push (← tag eof)
  expectKind "')'" eof
  return ⟨n,vals.toList⟩

def parse (sql : String) : Except ParseError EventTriggerDDL :=
  parseWith sql fun pieces eof => (do
    let create ← takeKind "CREATE"
    unless create do expectKind "ALTER" eof
    expectKind "EVENT" eof
    expectKind "TRIGGER" eof
    let id ← name false eof
    let cmd ← if create then do
      expectKind "ON" eof
      let event ← name true eof
      let mut filters := #[]
      if ← takeKind "WHEN" then
        filters := #[← filter eof]
        for _ in [:(← get).length] do
          unless ← takeKind "AND" do break
          filters := filters.push (← filter eof)
      expectKind "EXECUTE" eof
      unless ← takeKind "PROCEDURE" do expectKind "FUNCTION" eof
      let mut ns := #[← name true eof]
      for _ in [:(← get).length] do
        unless ← takeKind "'.'" do break
        ns := ns.push (← name true eof)
      expectKind "'('" eof
      expectKind "')'" eof
      pure (EventTriggerDDL.create id event filters.toList ns.toList)
    else do
      if ← takeKind "DISABLE_P" then pure (.alter id .disabled)
      else do
        expectKind "ENABLE_P" eof
        if ← takeKind "ALWAYS" then pure (.alter id .always)
        else if ← takeKind "REPLICA" then pure (.alter id .replica)
        else pure (.alter id .origin)
    unless (← get).isEmpty do errorAt eof "unexpected event trigger clause"
    return cmd
  ).run' pieces

end SQLean.Advanced.EventTriggerParser
