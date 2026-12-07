import SQLean.ObjectPrivilegeParser
import SQLean.SelectIntoParser

namespace SQLean.Advanced.CopyParser
open PostgresGrammar PostgresGrammar.TypedTokens RelationTargetParser ObjectPrivilegeParser

private def next (eof : Nat) : Parser SourcePiece := do
  let p :: rest ← get | errorAt eof "incomplete COPY command"
  set rest
  return p

private def literal (eof : Nat) : Parser String := do
  let p ← next eof
  if kind p "SCONST" then if let some s := p.value? then return s
  errorAt eof "expected a string literal"

private def word (eof : Nat) : Parser String := do
  if (← get).head?.any (kind · "SCONST") then literal eof else name true eof

private def optValue (eof : Nat) : Parser CopyValue := do
  let p :: _ ← get | errorAt eof "incomplete COPY option"
  if kind p "','" || kind p "')'" then return .scalar .omitted
  if ← takeKind "'*'" then return .all
  if ← takeKind "'('" then
    let vals ← separated (word eof)
    expectKind "')'" eof
    return .names vals
  let negative ← takeKind "'-'"
  let positive ← if negative then pure false else takeKind "'+'"
  if let n :: rest ← get then
    if let some v := tokenInteger? n.token then
      set rest
      return .scalar (.integer (if negative then -(v : Int) else v))
    if kind n "FCONST" then
      set rest
      return .scalar (.numeric ((if negative then "-" else "") ++ n.token.lexeme))
  if negative || positive then errorAt eof "expected a signed numeric option"
  return .scalar (.text (← word eof))

private def legacy (eof : Nat) : Parser (Name × CopyValue) := do
  let p ← next eof
  if kind p "CSV" || kind p "BINARY" then return ("format",.scalar (.text p.token.lexeme.toLower))
  if kind p "FREEZE" || kind p "HEADER_P" then return (p.token.lexeme.toLower,.scalar .omitted)
  if kind p "FORCE" then
    if ← takeKind "QUOTE" then
      if ← takeKind "'*'" then return ("force_quote",.all)
      return ("force_quote",.names (← separated (name false eof)))
    let neg ← takeKind "NOT"
    expectKind "NULL_P" eof
    return (if neg then "force_not_null" else "force_null", .names (← separated (name false eof)))
  unless ["DELIMITER","NULL_P","QUOTE","ESCAPE","ENCODING"].any (kind p) do errorAt eof "unknown legacy COPY option"
  let _ ← takeKind "AS"
  return (p.token.lexeme.toLower,.scalar (.text (← literal eof)))

def parse (source : String) (readBody : String → Except ParseError CopySubject)
    (readExpr : String → Except ParseError Expr) : Except ParseError CopyCommand := parseWith source fun ps eof => do
  let parser : Parser CopyCommand := do
    expectKind "COPY" eof
    let binary ← takeKind "BINARY"
    let subj ← if ← takeKind "'('" then do
      let sql ← enclosedSql eof
      match readBody sql with
      | .ok stmt => pure stmt
      | .error err =>
        let some (dest,stripped) := SelectIntoParser.detach sql | errorAt eof err.message
        let .ok (.statement (.query q)) := readBody stripped | errorAt eof err.message
        pure (.selectInto dest.persistence dest.relation q)
    else do
      let t ← qualified eof
      let cols ← if ← takeKind "'('" then do
        let ns ← separated (name false eof)
        expectKind "')'" eof
        pure ns
      else pure []
      pure (.relation t cols)
    let input ← takeKind "FROM"
    unless input do expectKind "TO" eof
    let program ← takeKind "PROGRAM"
    let out ← if ← takeKind "STDIN" then pure CopyEndpoint.stdin else if ← takeKind "STDOUT" then pure .stdout else do
      let f ← literal eof
      pure (if program then .program f else .file f)
    if program && (out == .stdin || out == .stdout) then errorAt eof "COPY PROGRAM requires a command string"
    let mut opts : Array (Name × CopyValue) := if binary then #[("format",.scalar (.text "binary"))] else #[]
    let _ ← takeKind "USING"
    if ← takeKind "DELIMITERS" then opts := opts.push ("delimiter",.scalar (.text (← literal eof)))
    let _ ← takeKind "WITH"
    if ← takeKind "'('" then
      let xs ← separated (do pure (← name true eof, ← optValue eof))
      expectKind "')'" eof
      opts := opts ++ xs.toArray
    else
      for _ in [:(← get).length] do
        if (← get).isEmpty || (← get).head?.any (kind · "WHERE") then break
        opts := opts.push (← legacy eof)
    let pred ← if ← takeKind "WHERE" then do
      unless input do errorAt eof "WHERE is only accepted by COPY FROM"
      let rest ← get
      set ([] : List SourcePiece)
      match readExpr (String.join (rest.map fun p => p.trivia ++ p.token.lexeme)) with
      | .ok e => pure (some e) | .error reason => errorAt eof reason.message
    else pure none
    unless (← get).isEmpty do errorAt eof "unexpected trailing COPY input"
    return ⟨subj,input,out,opts.toList,pred⟩
  parser.run' ps

end SQLean.Advanced.CopyParser
