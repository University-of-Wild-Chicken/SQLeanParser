import SQLean.ObjectPrivilegeParser
namespace SQLean.Advanced.TriggerParser
open PostgresGrammar PostgresGrammar.TypedTokens RelationTargetParser ObjectPrivilegeParser

def starts (pieces : List SourcePiece) :=
  (pieces.drop 1 |>.dropWhile (fun p => ["OR","REPLACE","CONSTRAINT"].any (kind p))).head?.any (kind · "TRIGGER")

private def event (eof : Nat) : Parser TriggerEvent := do
  if ← takeKind "INSERT" then return .insert
  if ← takeKind "DELETE_P" then return .delete
  if ← takeKind "TRUNCATE" then return .truncate
  expectKind "UPDATE" eof
  return .update (← if ← takeKind "OF" then separated (name false eof) else pure [])

private def transitionItem (eof : Nat) : Parser TriggerTransition := do
  let old ← takeKind "OLD"
  unless old do expectKind "NEW" eof
  let table ← takeKind "TABLE"
  unless table do expectKind "ROW" eof
  let _ ← takeKind "AS"
  return ⟨old,table,← name false eof⟩

private def parseAttribute (eof : Nat) : Parser AssertionAttribute := do
  if ← takeKind "INITIALLY" then
    if ← takeKind "DEFERRED" then return .initiallyDeferred true
    expectKind "IMMEDIATE" eof
    return .initiallyDeferred false
  if ← takeKind "NO" then
    expectKind "INHERIT" eof
    return .noInherit
  let neg ← takeKind "NOT"
  if neg && (← takeKind "VALID") then return .notValid
  expectKind "DEFERRABLE" eof
  return .deferrable (!neg)

private def arg (eof : Nat) : Parser String := do
  let t :: ts ← get | errorAt eof "missing trigger argument"
  if let some n := tokenInteger? t.token then
    set ts
    return toString n
  if kind t "FCONST" then
    set ts
    return t.token.lexeme
  if kind t "SCONST" then
    let some s := t.value? | errorAt eof "missing decoded argument"
    set ts
    return s
  name true eof

private def handlerName (eof : Nat) : Parser ConstraintRef := do
  let first :: more ← get | errorAt eof "expected a trigger function"
  if more.head?.any (kind · "'.'") then return ← qualified eof
  if kind first "IDENT" then return ⟨← name false eof,none,none⟩
  if let some kw := Generated.keyword first.token.lexeme.toLower then
    if kw.symbol == first.token.kind && ["UNRESERVED_KEYWORD","TYPE_FUNC_NAME_KEYWORD"].contains kw.category then
      set more
      return ⟨kw.spelling,none,none⟩
  errorAt eof "expected a PostgreSQL function name"

private def comparison (sql : String) : Option TriggerWhen := do
  let ts := (← (PostgresGrammar.lex sql).toOption).pieces
  let p := fun (t : SourcePiece) => if kind t "IDENT" then t.value?.getD "" else t.token.lexeme.toLower
  let words := ts.map p
  let left := words.headD ""
  guard (left == "old" || left == "new")
  let right := if left == "old" then "new" else "old"
  let beginPart := [left,".","*","is"]
  if words == beginPart ++ ["null"] then return .rowNull (left == "old") false
  if words == beginPart ++ ["not","null"] then return .rowNull (left == "old") true
  let endPart := ["distinct","from",right,".","*"]
  if words == beginPart ++ endPart then return .compareRows (left == "old") false
  if words == beginPart ++ ["not"] ++ endPart then return .compareRows (left == "old") true
  none

def parse (source : String) (readExpr : String → Except ParseError Expr) : Except ParseError TriggerDefinition :=
  parseWith source fun ps eof => do
    let parser : Parser TriggerDefinition := do
      expectKind "CREATE" eof
      let replace ← takeKind "OR"
      if replace then expectKind "REPLACE" eof
      let constraint ← takeKind "CONSTRAINT"
      expectKind "TRIGGER" eof
      let n ← name false eof
      let timing ← if ← takeKind "BEFORE" then pure TriggerTiming.before else if ← takeKind "AFTER" then pure .after else do
        expectKind "INSTEAD" eof
        expectKind "OF" eof
        pure .insteadOf
      let mut events := #[← event eof]
      for _ in [:ps.length] do
        unless ← takeKind "OR" do break
        events := events.push (← event eof)
      expectKind "ON" eof
      let rel ← qualified eof
      let fromRel ← if ← takeKind "FROM" then some <$> qualified eof else pure none
      let mut attrs := #[]
      if constraint then
        for _ in [:ps.length] do
          if (← get).head?.any (kind · "FOR") then break
          attrs := attrs.push (← parseAttribute eof)
      let mut trans := #[]
      if ← takeKind "REFERENCING" then
        for _ in [:ps.length] do
          unless (← get).head?.any (fun t => kind t "OLD" || kind t "NEW") do break
          trans := trans.push (← transitionItem eof)
      let row ← if ← takeKind "FOR" then do
        let _ ← takeKind "EACH"
        if ← takeKind "ROW" then pure true else do expectKind "STATEMENT" eof; pure false
      else pure false
      let cond ← if ← takeKind "WHEN" then do
        expectKind "'('" eof
        let sql ← enclosedSql eof
        if let some c := comparison sql then pure (some c) else
          match readExpr sql with
          | .ok e => pure (some (.expression e))
          | .error err => errorAt eof err.message
      else pure none
      expectKind "EXECUTE" eof
      unless ← takeKind "FUNCTION" do expectKind "PROCEDURE" eof
      let fn ← handlerName eof
      expectKind "'('" eof
      let args ← if ← takeKind "')'" then pure [] else do
        -- TriggerFuncArgs may reduce to the empty list before its first comma.
        let _ ← takeKind "','"
        let xs ← separated (arg eof)
        expectKind "')'" eof
        pure xs
      unless (← get).isEmpty do errorAt eof "unexpected trigger definition input"
      return ⟨n,rel,replace,constraint,timing,row,events.toList,trans.toList,fromRel,attrs.toList,cond,fn,args⟩
    parser.run' ps

end SQLean.Advanced.TriggerParser
