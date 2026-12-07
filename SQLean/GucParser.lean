import SQLean.GucSyntax
import SQLean.SystemConfigParser
import SQLean.TransactionParser
import SQLean.PostgresGrammar

namespace SQLean.Advanced.GucParser
open PostgresGrammar PostgresGrammar.TypedTokens

private def atHead (xs : List SourcePiece) (k : String) := xs.head?.any (kind · k)
private def starts (xs : List SourcePiece) (ks : List String) := ks.length ≤ xs.length &&
  (ks.zip xs).all (fun (k,p) => kind p k)

private def oneText (xs : List SourcePiece) (eof : Nat) (onlyString := false) : Except LexError String := do
  let [p] := xs | throw ⟨eof,"expected one PostgreSQL setting value"⟩
  if kind p "SCONST" then
    if let some s := p.value? then return s
  unless onlyString do
    if let .ok (.text s) := SystemConfigParser.value eof xs then return s
  throw ⟨p.token.startOffset,"expected a setting name or string"⟩

private def field (p : SourcePiece) : Except LexError ZoneIntervalField := do
  for (k,f) in [("YEAR_P",ZoneIntervalField.year),("MONTH_P",.month),("DAY_P",.day),
                 ("HOUR_P",.hour),("MINUTE_P",.minute),("SECOND_P",.second)] do
    if kind p k then return f
  throw ⟨p.token.startOffset,"expected an interval field"⟩

private def precision (xs : List SourcePiece) (eof : Nat) : Except LexError Nat := do
  let [a,n,b] := xs | throw ⟨eof,"expected (precision)"⟩
  unless kind a "'('" && kind b "')'" do throw ⟨eof,"expected a parenthesized precision"⟩
  let some i := tokenInteger? n.token | throw ⟨n.token.startOffset,"expected an integer precision"⟩
  return i

private def zone (xs : List SourcePiece) (eof : Nat) : Except LexError GucZone := do
  if atHead xs "DEFAULT" then return .defaultZone
  if atHead xs "LOCAL" then return .localZone
  unless atHead xs "INTERVAL" do return .value (← SystemConfigParser.value eof xs)
  let args := xs.drop 1
  let (before,rest) := args.span (fun p => !kind p "SCONST")
  let text :: suffix := rest | throw ⟨eof,"expected a time-zone interval literal"⟩
  let lead ← if before.isEmpty then pure none else some <$> precision before eof
  let (fields,prec) := suffix.span (fun p => !kind p "'('")
  let limits ← match fields with
    | [] => pure none
    | [a] => pure (some (← field a,none))
    | [a,_,b] => pure (some (← field a,some (← field b)))
    | _ => throw ⟨eof,"expected an interval field range"⟩
  let second ← if prec.isEmpty then pure none else some <$> precision prec eof
  return .interval (← oneText [text] eof true) lead limits second

private def readCommand (xs : List SourcePiece) (eof : Nat) (showValue : Bool) : Except LexError GucCommand := do
  if atHead xs "ALL" then return if showValue then .showAll else .resetAll
  let names ← if starts xs ["TIME","ZONE"] then pure ["timezone"]
    else if starts xs ["TRANSACTION","ISOLATION","LEVEL"] then pure ["transaction_isolation"]
    else if starts xs ["SESSION","AUTHORIZATION"] then pure ["session_authorization"]
    else SystemConfigParser.path eof xs
  if let [n] := names then return if showValue then .show n else .reset n
  return .readPath showValue names

private def assignment (xs : List SourcePiece) (eof : Nat) (scope : GucScope) : Except LexError GucCommand := do
  let (ns,suffix) := xs.span (fun p => !kind p "TO" && !kind p "'='" && !kind p "FROM")
  let op :: values := suffix | throw ⟨eof,"expected TO, = or FROM CURRENT"⟩
  let path ← SystemConfigParser.path eof ns
  if kind op "FROM" then
    unless values.length == 1 && atHead values "CURRENT_P" do throw ⟨eof,"expected FROM CURRENT"⟩
    return .assign scope path .fromCurrent
  let input ← if values.length == 1 && atHead values "DEFAULT" then pure GucAssignment.defaultValue
              else .values <$> SystemConfigParser.values eof values
  if let [name] := path then
    if ["enable_seqscan","enable_hashjoin","enable_indexscan"].contains name.toLower then
      match input with
      | .defaultValue => return .set scope name none
      | .values [.text s] => return .set scope name (some s)
      | .values [.integer n] => return .set scope name (some (toString n))
      | _ => pure ()
  return .assign scope path input

private def setCommand (xs : List SourcePiece) (eof : Nat) (scope : GucScope) : Except LexError GucCommand := do
  -- ROLE TO x, SESSION_AUTHORIZATION = x and other generic assignments must
  -- retain their ordinary variable syntax. FROM CURRENT is generic too.
  if xs.any (fun p => kind p "'='" || kind p "FROM") ||
      (xs.findIdx? (kind · "TO")).any (fun i => (SystemConfigParser.path eof (xs.take i)).isOk) then
    return ← assignment xs eof scope
  let rest := xs.drop 1
  let special ← if starts xs ["TIME","ZONE"] then GucSpecial.timeZone <$> zone (xs.drop 2) eof
    else if atHead xs "CATALOG_P" then GucSpecial.catalog <$> oneText rest eof true
    else if atHead xs "SCHEMA" then GucSpecial.schema <$> oneText rest eof true
    else if atHead xs "NAMES" then do
      let val ← if rest.isEmpty || atHead rest "DEFAULT" then pure none else some <$> oneText rest eof true
      pure (.names val)
    else if atHead xs "ROLE" then GucSpecial.role <$> oneText rest eof
    else if starts xs ["SESSION","AUTHORIZATION"] then do
      let args := xs.drop 2
      let val ← if atHead args "DEFAULT" then pure none else some <$> oneText args eof
      pure (.authorization val)
    else if starts xs ["XML_P","OPTION"] then pure (.xmlOption (atHead (xs.drop 2) "DOCUMENT_P"))
    else if starts xs ["TRANSACTION","SNAPSHOT"] then GucSpecial.snapshot <$> oneText (xs.drop 2) eof true
    else if atHead xs "TRANSACTION" then GucSpecial.transaction false <$> TransactionParser.parseModes rest eof
    else if starts xs ["SESSION","CHARACTERISTICS","AS","TRANSACTION"] then
      GucSpecial.transaction true <$> TransactionParser.parseModes (xs.drop 4) eof
    else return ← assignment xs eof scope
  return .special scope special

def command (pieces : List SourcePiece) (eof : Nat) : Except LexError GucCommand := do
  if pieces.any (kind · "';'") then throw ⟨eof,"expected one setting command"⟩
  let head :: rest := pieces | throw ⟨eof,"expected SET, RESET or SHOW"⟩
  if kind head "RESET" || kind head "SHOW" then return ← readCommand rest eof (kind head "SHOW")
  unless kind head "SET" do throw ⟨head.token.startOffset,"expected SET"⟩
  let generic := ["TO","'='","FROM","'.'"].any (atHead (rest.drop 1))
  if atHead rest "LOCAL" && !generic then return ← setCommand (rest.drop 1) eof .localScope
  if atHead rest "SESSION" && !starts rest ["SESSION","AUTHORIZATION"] &&
      !starts rest ["SESSION","CHARACTERISTICS"] && !generic then
    return ← setCommand (rest.drop 1) eof .session
  setCommand rest eof .implicit

def parse (source : String) : Except ParseError GucCommand := do
  unless (PostgresGrammar.parse source).isOk do throw ⟨{}, "expected a PostgreSQL SET, RESET or SHOW statement"⟩
  parseWith source command

end SQLean.Advanced.GucParser
