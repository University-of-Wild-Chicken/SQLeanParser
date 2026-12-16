import SQLean.SequenceSyntax
import SQLean.PostgresGrammar.TypedTokens

namespace SQLean.Advanced.SequenceParser
open PostgresGrammar PostgresGrammar.TypedTokens
private abbrev Parser := StateT (List SourcePiece) (Except LexError)
private def failAt (eof : Nat) (msg : String) : Parser α := do
  throw ⟨((← get).head?.map (·.token.startOffset)).getD eof,msg⟩
private def pop (eof : Nat) : Parser SourcePiece := do
  let p::rest := ← get | failAt eof "incomplete sequence statement"
  set rest
  return p
private def eat (sym : String) : Parser Bool := do
  if let p::rest := ← get then
    if kind p sym then set rest; return true
  return false
private def expect (eof : Nat) (sym : String) : Parser Unit := do
  unless ← eat sym do failAt eof s!"expected {sym}"
private def name (eof : Nat) : Parser Name := do liftM (colId (← pop eof))
private def parts (eof : Nat) : Parser (List Name) := do
  let mut ids := [← name eof]
  for _ in [:(← get).length] do
    if !(← eat "'.'") then break
    let p ← pop eof
    let n ← if kind p "IDENT" then liftM (colId p)
      else if let some kw := Generated.keyword p.token.lexeme.toLower then pure kw.spelling
      else failAt eof "expected a name after the dot"
    ids := ids ++ [n]
  return ids
private def number (eof : Nat) (key : SequenceNumberKind) : Parser SequenceOption := do
  let neg ← eat "'-'"
  unless neg do let _ ← eat "'+'"; pure ()
  let p ← pop eof
  if kind p "ICONST" || kind p "FCONST" then
    if let .ok (normalized,_) := normalizedNumericPrefix p.token.lexeme.toList then
      if let some n := normalized.toNat? then
        let v := if neg then -(n : Int) else n
        return match key with
          | .increment => .increment v | .min => .minimum (some v) | .max => .maximum (some v)
          | .start => .start v | .restart => .restart (some v) | .cache => .cache v
      return .numericLiteral key ((if neg then "-" else "") ++ normalized)
  failAt eof "expected a signed decimal integer"
private def option (eof : Nat) : Parser SequenceOption := do
  let p ← pop eof
  if kind p "AS" then
    let before ← get
    let t ← pop eof
    if kind t "INTERVAL" then
      unless ← eat "'('" do return .asInterval none
      let p ← pop eof
      unless kind p "ICONST" do failAt eof "expected interval precision"
      let some (n,_) := (normalizedNumericPrefix p.token.lexeme.toList).toOption | failAt eof "invalid interval precision"
      expect eof "')'"
      return .asInterval n.toNat?
    if kind t "SMALLINT" then return .asType .smallint
    if kind t "INTEGER" || kind t "INT_P" then return .asType .integer
    if kind t "BIGINT" then return .asType .bigint
    set before
    let ns ← parts eof
    match ns with
    | ["pg_catalog","int2"] => return .asType .smallint
    | ["pg_catalog","int4"] => return .asType .integer
    | ["pg_catalog","int8"] => return .asType .bigint
    | _ => return .asNamed ns
  if kind p "NO" then
    let k ← pop eof
    if kind k "MINVALUE" then return .minimum none
    if kind k "MAXVALUE" then return .maximum none
    if kind k "CYCLE" then return .cycle false
    failAt eof "expected MINVALUE, MAXVALUE or CYCLE"
  if kind p "INCREMENT" then let _ ← eat "BY"; return ← number eof .increment
  if kind p "START" then let _ ← eat "WITH"; return ← number eof .start
  if kind p "RESTART" then
    if ← eat "WITH" then return ← number eof .restart
    if (← get).head?.any (fun k => ["ICONST","FCONST","'+'","'-'"].any (kind k)) then
      return ← number eof .restart
    return .restart none
  if kind p "MINVALUE" then return ← number eof .min
  if kind p "MAXVALUE" then return ← number eof .max
  if kind p "CACHE" then return ← number eof .cache
  if kind p "CYCLE" then return .cycle true
  if kind p "LOGGED" then return .logged true
  if kind p "UNLOGGED" then return .logged false
  if kind p "SEQUENCE" then
    expect eof "NAME_P"
    return .sequenceName (← parts eof)
  if kind p "OWNED" then
    expect eof "BY"
    match ← parts eof with
    | ["none"] => return .owned none
    | [tab,col] => return .owned (some ⟨⟨none,tab⟩,col⟩)
    | [ns,tab,col] => return .owned (some ⟨⟨some ns,tab⟩,col⟩)
    | ns => return .ownedName ns
  failAt eof "unsupported sequence option"

def parse (source : String) (create : Bool) (rest : List SourcePiece) (persistence : TablePersistence := .permanent) : Except ParseError SequenceDDL := do
  let eof := source.utf8ByteSize
  let pieces := if rest.getLast?.any (kind · "';'") then rest.dropLast else rest
  let p : Parser SequenceDDL := do
    let conditional ← eat "IF_P"
    if conditional then
      if create then expect eof "NOT"
      expect eof "EXISTS"
    let target ← match ← parts eof with
      | [n] => pure (SequenceName.mk none n)
      | [ns,n] => pure ⟨some ns,n⟩
      | _ => failAt eof "expected a sequence name"
    let mut opts := #[]
    for _ in [:(← get).length] do
      if (← get).isEmpty then break
      opts := opts.push (← option eof)
    if !create && opts.isEmpty then failAt eof "ALTER SEQUENCE requires at least one option"
    return ⟨create,conditional,target,opts.toList,persistence⟩
  (p.run' pieces).mapError (sourceError source)
end SQLean.Advanced.SequenceParser
