import SQLean.AdvancedSyntax
import SQLean.MembershipParser
import SQLean.ExtensionParser
import SQLean.TablespaceParser
import SQLean.CommentParser
import SQLean.DefaultPrivilegeParser
import SQLean.RoutinePropertyParser
import SQLean.AlterObjectParser
import SQLean.EventTriggerParser
import SQLean.ReplicationParser
import SQLean.ForeignParser
import SQLean.MaintenanceParser
import SQLean.RuleParser
import SQLean.RelationSettingsParser
import SQLean.TriggerParser
import SQLean.HandlerParser
import SQLean.TextSearchParser
import SQLean.CopyParser
import SQLean.ObjectPrivilegeParser
import SQLean.SequenceParser
import SQLean.DatabaseParser
import SQLean.SystemConfigParser
import SQLean.RoleParser
import SQLean.EnumParser
import SQLean.PostgresGrammar.RoutineBody
import SQLean.TransactionControlParser
import SQLean.CursorParser
import SQLean.CreateSchemaParser
import SQLean.GucParser
import SQLean.TruncateParser
import SQLean.UtilityParser
import SQLean.TransactionParser

/-! A total, source-positioned recursive descent parser for the extended syntax.
The fuel bound grows with source length; decimal literals remain exact strings. -/
namespace SQLean.Advanced

private inductive Lexeme where
  | word (value : String) | quoted (value : String) | number (value : String)
  | text (value : String) | symbol (value : String) | parameter (value : Parameter) | eof
  deriving Repr, BEq, Inhabited

/-- Keyword recognition is case-insensitive in both dialects. SQLite keeps the
original spelling for identifiers; PostgreSQL folds unquoted identifiers. -/
private def Lexeme.keyword : Lexeme → Lexeme
  | .word value => .word value.toLower
  | other => other

private structure LexToken where
  kind : Lexeme
  position : SourcePos
  deriving Repr, Inhabited

private def advance (p : SourcePos) (c : Char) : SourcePos :=
  if c == '\n' then { offset := p.offset + 1, line := p.line + 1, column := 1 }
  else { p with offset := p.offset + 1, column := p.column + 1 }
private def digit (c : Char) : Bool := c >= '0' && c <= '9'
private def wordStart (c : Char) : Bool :=
  (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_' || c.toNat ≥ 128
private def wordChar (c : Char) : Bool := wordStart c || digit c || c == '$'
private def readWhile (pred : Char → Bool) : List Char → SourcePos → List Char → String × List Char × SourcePos
  | [], p, acc => (String.ofList acc.reverse, [], p)
  | c :: cs, p, acc => if pred c then readWhile pred cs (advance p c) (c :: acc)
    else (String.ofList acc.reverse, c :: cs, p)
private def quoted (delimiter : Char) (opening : SourcePos) :
    List Char → SourcePos → List Char → Except ParseError (String × List Char × SourcePos)
  | [], _, _ => .error { position := opening, message := "unterminated quoted value" }
  | c :: cs, p, acc =>
    if c == delimiter then
      match cs with
      | d :: ds => if d == delimiter then quoted delimiter opening ds (advance (advance p c) d) (c :: acc)
        else .ok (String.ofList acc.reverse, cs, advance p c)
      | [] => .ok (String.ofList acc.reverse, [], advance p c)
    else quoted delimiter opening cs (advance p c) (c :: acc)
/-- PostgreSQL scan.l ends a line comment at either CR or LF. SQLite
continues across a bare CR. Do not normalize line breaks in literal data. -/
private def skipLine (newline : Char → Bool) : List Char → SourcePos → List Char × SourcePos
  | [], p => ([], p)
  | c :: cs, p =>
    if newline c then (cs, advance p c) else skipLine newline cs (advance p c)
private def skipBlock (nested : Bool) :
    Nat → Nat → List Char → SourcePos → Except ParseError (List Char × SourcePos)
  | 0, _, _, p => .error { position := p, message := "unterminated block comment" }
  | _ + 1, _, [], p => .error { position := p, message := "unterminated block comment" }
  | fuel + 1, depth, c :: cs, p =>
    match cs with
    | d :: ds =>
      if nested && c == '/' && d == '*' then skipBlock nested fuel (depth + 1) ds (advance (advance p c) d)
      else if c == '*' && d == '/' then
        if depth == 1 then .ok (ds, advance (advance p c) d)
        else skipBlock nested fuel (depth - 1) ds (advance (advance p c) d)
      else skipBlock nested fuel depth cs (advance p c)
    | [] => skipBlock nested fuel depth cs (advance p c)

private def readNumeric (input : List Char) (p : SourcePos) :
    Except ParseError (String × List Char × SourcePos) := do
  let (whole, rest, p') := readWhile digit input p []
  let (mantissa, rest, p') := match rest with
    | '.' :: '.' :: _ => (whole, rest, p')
    | '.' :: tail =>
      let (fraction, tail, p'') := readWhile digit tail (advance p' '.') []
      (whole ++ "." ++ fraction, tail, p'')
    | _ => (whole, rest, p')
  let (raw, rest, p') ← match rest with
    | e :: tail =>
      if e == 'e' || e == 'E' then do
        let (sign, tail, p'') := match tail with
          | s :: ss => if s == '+' || s == '-' then (String.singleton s, ss, advance (advance p' e) s)
            else ("", tail, advance p' e)
          | [] => ("", [], advance p' e)
        let (exponent, tail, p''') := readWhile digit tail p'' []
        if exponent.isEmpty then throw { position := p, message := "numeric exponent requires digits" }
        pure (mantissa ++ String.singleton e ++ sign ++ exponent, tail, p''')
      else pure (mantissa, rest, p')
    | [] => pure (mantissa, rest, p')
  match rest with
  | '.' :: '.' :: _ => pure ()
  | c :: _ => if wordChar c || c == '.' then
      throw { position := p', message := "invalid numeric literal suffix" }
  | [] => pure ()
  pure (raw, rest, p')

/-- PostgreSQL scans maximal operator runs, including question marks. Runs
containing a question mark are resolved by parser role: native infix operators
versus the separately documented anonymous-template compatibility extension. -/
private def pgOperatorChar (c : Char) : Bool := "~!@#^&|`?+-*/%<>=".contains c

private def pgOperatorPrefix : List Char → List Char
  | [] => []
  | c :: cs =>
    if (c == '/' && cs.head? == some '*') || (c == '-' && cs.head? == some '-') then []
    else if pgOperatorChar c then c :: pgOperatorPrefix cs
    else []

private def supportedPgOperators : List String :=
  ["->>", "#>>", "!~*", "<<", ">>", "=>", "<=", ">=", "<>", "!=", "||", "&&", "~*", "!~",
   "->", "#>", "@>", "<@", "?|", "?&", "+", "-", "*", "/", "=", "<", ">", "~", "?", "%", "#", "^", "@", "|/", "||/"]

private def readPgOperator (allowCustom : Bool) (input : List Char) (p : SourcePos) :
    Except ParseError (String × List Char × SourcePos) := do
  let raw := pgOperatorPrefix input
  -- scan.l strips trailing +/− only from SQL-style operator runs. The
  -- nonstandard characters in `||-`, `~-`, `!=+`, etc. prevent stripping.
  let stripped := if raw.any (fun c => "~!@#^&|`?%".contains c) then raw
    else (raw.reverse.dropWhile (fun c => c == '+' || c == '-')).reverse
  let chars := if stripped.isEmpty then raw.take 1 else stripped
  let operator := String.ofList chars
  if operator.utf8ByteSize ≥ 64 && !operator.contains '?' then throw {position := p, message := "PostgreSQL operator exceeds 63 bytes"}
  if !allowCustom && !supportedPgOperators.contains operator && !operator.contains '?' then
    throw {position := p, message := s!"unsupported PostgreSQL operator '{operator}'"}
  pure (operator, input.drop chars.length, chars.foldl advance p)

private def lexLoop (sqlite allowCustom : Bool) : Nat → List Char → SourcePos → List LexToken → Except ParseError (List LexToken)
  | 0, _, p, _ => .error { position := p, message := "lexer input bound exceeded" }
  | fuel + 1, input, p, acc => do
    match input with
    | [] => pure (({kind := .eof, position := p} :: acc).reverse)
    | c :: cs =>
      if PostgresGrammar.isSqlSpace c && (!sqlite || c != '\u000c') then
        lexLoop sqlite allowCustom fuel cs (advance p c) acc
      else if !sqlite && (c == '\'' || (c.toLower == 'e' && cs.head? == some '\'') ||
          (c == '$' && !cs.head?.any digit) || (c.toLower == 'u' && cs.take 2 == ['&','\''])) then
        let (value, size) ← (PostgresGrammar.scanTextLiteral input).mapError (fun msg => ⟨p, msg⟩)
        let next := (input.take size).foldl advance p
        lexLoop sqlite allowCustom fuel (input.drop size) next ({kind := .text value, position := p} :: acc)
      else if !sqlite && c.toLower == 'u' && cs.take 2 == ['&','"'] then
        let (value,size) ← (PostgresGrammar.scanUnicodeIdentifier input).mapError (⟨p,·⟩)
        lexLoop sqlite allowCustom fuel (input.drop size) ((input.take size).foldl advance p)
          ({kind := .quoted value, position := p} :: acc)
      else if wordStart c then
        let (name, rest, next) := readWhile wordChar cs (advance p c) [c]
        let spelling := if sqlite then name else name.toLower
        lexLoop sqlite allowCustom fuel rest next ({kind := .word spelling, position := p} :: acc)
      else if digit c || (c == '.' && cs.head?.any digit) then
        let (raw, rest, next) ← if sqlite then readNumeric input p else do
          let (value,n) ← (PostgresGrammar.normalizedNumericPrefix input).mapError (fun msg => (⟨p,msg⟩ : ParseError))
          pure (value,input.drop n,{p with offset := p.offset + n, column := p.column + n})
        lexLoop sqlite allowCustom fuel rest next ({kind := .number raw, position := p} :: acc)
      else if c == '\'' || c == '"' then
        let (value, rest, next) ← quoted c p cs (advance p c) []
        if c == '"' && value.isEmpty then throw {position := p, message := "empty identifier"}
        let kind := if c == '\'' then Lexeme.text value else .quoted value
        lexLoop sqlite allowCustom fuel rest next ({kind, position := p} :: acc)
      else if c == '?' then
        if !sqlite then
          let (operator, rest, next) ← readPgOperator allowCustom input p
          lexLoop sqlite allowCustom fuel rest next
            ({kind := .symbol operator, position := p} :: acc)
        else if cs.head?.any digit then
          let (raw, rest, next) := readWhile digit cs (advance p c) []
          let some index := raw.toNat? | throw {position := p, message := "expected positive parameter index"}
          if index == 0 then throw {position := p, message := "parameter indexes begin at one"}
          if rest.head?.any wordChar then throw {position := next, message := "invalid parameter suffix"}
          lexLoop sqlite allowCustom fuel rest next
            ({kind := .parameter (.numbered index), position := p} :: acc)
        else if cs.head? == some '|' || cs.head? == some '&' then
          let operator := String.ofList (c :: cs.take 1)
          lexLoop sqlite allowCustom fuel (cs.drop 1) ((cs.take 1).foldl advance (advance p c))
            ({kind := .symbol operator, position := p} :: acc)
        else
          lexLoop sqlite allowCustom fuel cs (advance p c)
            ({kind := .symbol "?", position := p} :: acc)
      else if c == '$' then
        if sqlite then throw {position := p, message := "SQLite named $ parameters are outside this profile; use ?NNN"}
        let (raw, rest, next) := readWhile digit cs (advance p c) []
        -- PostgreSQL accepts $0 as a ParamRef. SQL binding rejects it, while
        -- a PL/pgSQL namespace can provide a variable with exactly that name.
        let some index := raw.toNat? | throw {position := p, message := "expected a parameter index"}
        if rest.head?.any wordChar then throw {position := next, message := "invalid parameter suffix"}
        lexLoop sqlite allowCustom fuel rest next ({kind := .parameter (.numbered index), position := p} :: acc)
      else
        match cs with
        | d :: ds =>
          if c == '-' && d == '-' then
            let newline := if sqlite then (· == '\n') else PostgresGrammar.isSqlNewline
            let (rest, next) := skipLine newline ds (advance (advance p c) d)
            lexLoop sqlite allowCustom fuel rest next acc
          else if c == '/' && d == '*' then
            let (rest, next) ← skipBlock (!sqlite) (input.length + 1) 1 ds (advance (advance p c) d)
            lexLoop sqlite allowCustom fuel rest next acc
          else if !sqlite && pgOperatorChar c then
            let (operator, rest, next) ← readPgOperator allowCustom input p
            lexLoop sqlite allowCustom fuel rest next
              ({kind := .symbol operator, position := p} :: acc)
          else if c == '!' && d == '~' then
            match ds with
            | '*' :: rest =>
              lexLoop sqlite allowCustom fuel rest (advance (advance (advance p c) d) '*')
                ({kind := .symbol "!~*", position := p} :: acc)
            | _ =>
              lexLoop sqlite allowCustom fuel ds (advance (advance p c) d)
                ({kind := .symbol "!~", position := p} :: acc)
          else if (!sqlite && c == '.' && d == '.') || (c == '<' && (d == '>' || d == '=')) || (c == '>' && d == '=') ||
              (c == '!' && d == '=') || (c == ':' && (d == ':' || d == '=')) || (c == '|' && d == '|') ||
              (c == '~' && d == '*') then
            lexLoop sqlite allowCustom fuel ds (advance (advance p c) d)
              ({kind := .symbol (String.ofList [c,d]), position := p} :: acc)
          else if "(),;*./%+-=<>[]:~".contains c then
            lexLoop sqlite allowCustom fuel cs (advance p c) ({kind := .symbol (String.singleton c), position := p} :: acc)
          else throw {position := p, message := s!"unsupported character '{c}'"}
        | [] =>
          if "(),;*./%+-=<>[]:~".contains c then
            lexLoop sqlite allowCustom fuel cs (advance p c) ({kind := .symbol (String.singleton c), position := p} :: acc)
          else throw {position := p, message := s!"unsupported character '{c}'"}

/-- The entire state is restored by parser alternatives. Only a consumed
primary parameter changes the binding counters; infix question operators and
metadata nullability suffixes never consume a slot. -/
private structure ParseState where
  tokens : List LexToken
  source : String := ""
  anonymousCount : Nat := 0
  /-- Set on return from query. Parentheses can move an outer ORDER BY
  ahead of the inner LIMIT and OFFSET when the clauses are rendered. -/
  paginationHasSlot : Bool := false
  numberedSeen : Bool := false
  preserveOperatorRuns : Bool := false
  catalogMetadata : Bool := false

private abbrev Parser := ReaderT Bool (StateT ParseState (Except ParseError))
private def peek : Parser LexToken := do pure ((← get).tokens.headD {kind := .eof, position := {}})
private def pop : Parser LexToken := do
  let token ← peek
  modify fun state => {state with tokens := state.tokens.tail}
  pure token
private def fail {α : Type} (message : String) : Parser α := do
  throw { position := (← peek).position, message }
/-- Splitting is confined to the explicit anonymous-template extension.
Native infix runs such as ?-, ?!, ?|| and ||- remain maximal and unsupported.
In primary position ?+? / ?||? denote bindings; in infix position 1=? and id+?
keep their established interpretation. Positions advance by the exact prefix. -/
private def splitSymbol (piece : String) : Parser Unit := do
  let token ← peek
  match token.kind with
  | .symbol raw =>
      let rest := String.ofList (raw.toList.drop piece.length)
      unless rest.isEmpty do
        modify fun state => {state with tokens :=
          {token with kind := .symbol piece} ::
          {kind := .symbol rest, position := piece.toList.foldl advance token.position} ::
          state.tokens.tail}
  | _ => pure ()

private def preparePrimaryOperator : Parser Unit := do
  if (← read) || (← get).preserveOperatorRuns then return
  match (← peek).kind with
  | .symbol raw =>
      if raw.startsWith "?" &&
          (!raw.startsWith "?|" || raw.startsWith "?||") &&
          (!raw.startsWith "?&" || raw.startsWith "?&&") then
        splitSymbol "?"
      else if raw.contains '?' && (raw.startsWith "+" || raw.startsWith "-") then
        splitSymbol (String.ofList (raw.toList.take 1))
  | _ => pure ()

private def prepareInfixOperator : Parser Unit := do
  if (← read) || (← get).preserveOperatorRuns then return
  match (← peek).kind with
  | .symbol raw =>
      if raw.contains '?' && !supportedPgOperators.contains raw then
        match supportedPgOperators.find? (fun op => raw.startsWith (op ++ "?")) with
        | some piece => splitSymbol piece
        | none => fail s!"unsupported PostgreSQL operator '{raw}'"
  | _ => pure ()

private def consumeParameter (parameter : Parameter) : Parser Parameter := do
  let state ← get
  match parameter with
  | .anonymous _ =>
      if state.numberedSeen then fail "cannot mix anonymous and numbered parameter styles"
      let ordinal := state.anonymousCount + 1
      modify fun state => {state with anonymousCount := ordinal}
      pure (.anonymous ordinal)
  | .numbered _ =>
      if state.anonymousCount > 0 then fail "cannot mix anonymous and numbered parameter styles"
      modify fun state => {state with numberedSeen := true}
      pure parameter

private def isAt (value : String) : Parser Bool := do
  pure (match (← peek).kind.keyword with | .word s | .symbol s => s == value | _ => false)
private def eat (value : String) : Parser Bool := do
  if ← isAt value then let _ ← pop; pure true else pure false
private def expect (value : String) : Parser Unit := do
  unless ← eat value do fail s!"expected {value}"
private def reserved : List String :=
  ["select", "from", "where", "group", "by", "having", "order", "limit", "offset", "asc", "desc",
   "nulls", "distinct", "on", "as", "join", "inner", "left", "right", "full", "outer", "cross", "natural",
   "using", "lateral", "union", "intersect", "except", "with", "recursive", "all", "and", "or", "not",
   "is", "null", "true", "false", "in", "exists", "between", "like", "ilike", "filter", "cast",
   "case", "when", "then", "else", "end", "coalesce", "nullif", "greatest", "least", "array", "any", "some",
   "current_date", "current_time", "current_timestamp", "localtime", "localtimestamp",
   "current_user", "session_user", "system_user", "current_role", "current_catalog", "current_schema", "user",
   "isnull", "notnull", "collate", "only", "for",
   "insert", "into", "values", "default", "update", "set", "delete", "returning", "conflict", "do",
   "nothing", "constraint", "create", "alter", "drop", "table", "if", "primary", "key", "unique",
   "column", "add", "rename", "to", "type", "references", "check", "foreign", "cascade", "restrict"]
private def identifier : Parser Name := do
  match (← pop).kind with
  | .quoted s => pure s
  | .word s =>
      -- The legacy clause-boundary list also contains ordinary PostgreSQL
      -- identifiers such as KEY, ADD and TYPE. Use the pinned grammar category
      -- for these words; SQLite retains its existing identifier boundary.
      let unreserved := !(← read) && (SQLean.PostgresGrammar.Generated.keyword s.toLower).any
        (fun keyword => keyword.category == "UNRESERVED_KEYWORD")
      if reserved.contains s.toLower && !unreserved then fail s!"reserved identifier {s}" else pure s
  | _ => fail "expected identifier"

/-- PostgreSQL's `attr_name = ColLabel` permits keywords after a dot.
Each decoded component remains separate from its punctuation. -/
private def attributeName : Parser Name := do
  match (← pop).kind with
  | .quoted name | .word name => pure name
  | _ => fail "expected name component after dot"

private def invalidQualifiedHead (token : LexToken) : Bool :=
  match token.kind with
  | .word name => (SQLean.PostgresGrammar.Generated.keyword name.toLower).any fun keyword =>
      keyword.category == "RESERVED_KEYWORD" || keyword.category == "TYPE_FUNC_NAME_KEYWORD"
  | _ => false

/-- Column-alias lists use ColId rather than the clause-boundary keyword
heuristic. For example KEY is an ordinary unreserved PostgreSQL identifier. -/
private def columnIdentifier : Parser Name := do
  if ← read then return ← identifier
  let token ← pop
  match token.kind with
  | .quoted name => pure name
  | .word name =>
      if invalidQualifiedHead token then fail s!"reserved column identifier {name}"
      else pure name
  | _ => fail "expected column identifier"

/-- Keep schema and relation identifiers separate, including embedded dots in quoted names. -/
private def relationName : Parser (Option Name × Name) := do
  let first ← columnIdentifier
  if ← eat "." then return (some first, ← attributeName)
  return (none, first)

/-- PostgreSQL param_name is type_function_name, not ColId or ColLabel. -/
private def argumentName : Parser Name := do
  match (← pop).kind with
  | .quoted name => pure name
  | .word name =>
      let category := (SQLean.PostgresGrammar.Generated.keyword name.toLower).map (·.category)
      if category == some "RESERVED_KEYWORD" || category == some "COL_NAME_KEYWORD" then
        fail "invalid named-argument identifier"
      else pure name
  | _ => fail "expected named-argument identifier"

private def nameTail : Nat → Parser (List Name)
  | 0 => fail "qualified name input bound exceeded"
  | fuel + 1 => do
      if !(← eat ".") then return []
      let name ← attributeName
      pure (name :: (← nameTail fuel))

/-- `extract_arg` is IDENT, Sconst, or six specifically listed keywords.
Other PostgreSQL keywords cannot be treated as identifiers in this position.
Decoded fields always serialize as strings; identifier truncation is excluded. -/
private def extractField : Parser String := do
  match (← pop).kind with
  | .text value => pure value
  | .quoted value =>
      if value.isEmpty || value.utf8ByteSize > 63 then
        fail "EXTRACT identifier fields require 1 to 63 UTF-8 bytes"
      else pure value
  | .word value =>
      if value.utf8ByteSize > 63 then
        fail "EXTRACT identifier fields cannot exceed 63 UTF-8 bytes"
      else if (["year", "month", "day", "hour", "minute", "second"] : List String).contains value ||
          (SQLean.PostgresGrammar.Generated.keyword value).isNone then
        pure value
      else fail "PostgreSQL keyword is not an EXTRACT field"
  | _ => fail "expected EXTRACT field identifier or string"
private def alias? (columnLabel : Bool := false) : Parser (Option Name) := do
  if ← eat "as" then
    return some (← if columnLabel && !(← read) then attributeName else identifier)
  match (← peek).kind with
  | .quoted _ => return some (← identifier)
  | .word s =>
      if columnLabel && !(← read) then
        if (SQLean.PostgresGrammar.Generated.keyword s.toLower).any (fun keyword => !keyword.bareLabel) then
          return none
        return some (← attributeName)
      if !(← read) && ["fetch","window"].contains s.toLower then return none
      if !reserved.contains s.toLower then return some (← identifier) else pure none
  | _ => pure none
private def natural : Parser Nat := do
  match (← pop).kind with
  | .number s => match s.toNat? with | some n => pure n | none => fail "expected nonnegative integer"
  | _ => fail "expected nonnegative integer"
private def separated {α : Type} (item : Parser α) : Nat → Parser (List α)
  | 0 => fail "list input bound exceeded"
  | fuel + 1 => do
    let first ← item
    if ← eat "," then return first :: (← separated item fuel) else pure [first]
private def names (fuel : Nat) : Parser (List Name) := do
  expect "("
  let values ← separated columnIdentifier fuel
  expect ")"
  pure values
private def optionalNames (fuel : Nat) : Parser (List Name) := do
  if ← isAt "(" then names fuel else pure []

private def intervalFieldsStart : Parser Bool := do
  pure (match (← peek).kind.keyword with
    | .word name => (["year", "month", "day", "hour", "minute", "second"] : List String).contains name
    | _ => false)

/-- Only the thirteen `opt_interval` alternatives are represented. The optional
precision follows SECOND and is never a leading-field width. -/
private def intervalQualifier : Parser (Option (IntervalFields × List Nat)) := do
  unless ← intervalFieldsStart do return none
  let first ← pop
  let fields ← match first.kind.keyword with
    | .word "year" =>
        if ← eat "to" then do expect "month"; pure IntervalFields.yearToMonth else pure .year
    | .word "month" => pure .month
    | .word "day" =>
        if ← eat "to" then
          match (← pop).kind.keyword with
          | .word "hour" => pure .dayToHour
          | .word "minute" => pure .dayToMinute
          | .word "second" => pure .dayToSecond
          | _ => fail "DAY interval range must end in HOUR, MINUTE or SECOND"
        else pure .day
    | .word "hour" =>
        if ← eat "to" then
          match (← pop).kind.keyword with
          | .word "minute" => pure .hourToMinute
          | .word "second" => pure .hourToSecond
          | _ => fail "HOUR interval range must end in MINUTE or SECOND"
        else pure .hour
    | .word "minute" =>
        if ← eat "to" then do expect "second"; pure .minuteToSecond else pure .minute
    | .word "second" => pure .second
    | _ => fail "expected interval field"
  let modifiers ← if fields.allowsPrecision && (← eat "(") then do
    let precision ← natural
    expect ")"
    pure [precision]
    else pure []
  return some (fields, modifiers)

private def arraySuffixes (fuel : Nat) (element : TypeName) : Parser TypeName := do
  if ← read then
    if ← isAt "[" then fail "array types are not supported by the SQLite profile"
    return element
  let keyword ← eat "array"
  let mut bounds := #[]
  for _ in [:fuel] do
    unless ← eat "[" do break
    let bound ← if !keyword && (← isAt "]") then pure none else some <$> natural
    -- Both array-bound productions require Iconst, even when a later
    -- catalog lookup erases the bound and retains only the array OID.
    if bound.any (· > 2147483647) then fail "array bound exceeds a PostgreSQL integer"
    expect "]"
    bounds := bounds.push bound
    if keyword then break
  if keyword || bounds.any Option.isSome then return .declaredArray element keyword bounds.toList
  return bounds.foldl (fun inner _ => TypeName.array inner) element

private def namedType (token : LexToken) : Parser TypeName := do
  if ← read then fail "unsupported SQLite type"
  let name ← match token.kind with
    | .quoted id => pure id
    | .word id => do
      let category := (PostgresGrammar.Generated.keyword id.toLower).map (·.category)
      if category == some "RESERVED_KEYWORD" || category == some "COL_NAME_KEYWORD" then fail "expected PostgreSQL type name"
      pure id
    | _ => fail "expected PostgreSQL type name"
  if ← eat "." then return .named (some name) (← attributeName)
  return .named none name

private def simpleTypeHead : Parser TypeName := do
  let token ← pop
  if ← isAt "." then return ← namedType token
  if !(← read) && !(← get).catalogMetadata then
    if let .word spelling := token.kind then
      if (TypeName.catalogAlias? spelling).isSome then return .named none spelling
  match token.kind.keyword with
    | .word "bit" => do if ← eat "varying" then pure .varbit else pure .bit
    | .word "varbit" => pure .varbit
    | .word "smallint" | .word "int2" => pure TypeName.smallInt
    | .word "int" | .word "integer" | .word "int4" => pure TypeName.int
    | .word "bigint" | .word "int8" => pure .bigInt
    | .word "text" => pure .text
    | .word "name" => pure .name
    | .word "varchar" => pure .varchar
    | .word "national" | .word "nchar" => do
      if ← read then fail "national character types require PostgreSQL"
      if token.kind.keyword == .word "national" then
        unless (← eat "character") || (← eat "char") do fail "expected CHARACTER or CHAR"
      if ← eat "varying" then pure .varchar else pure .char
    | .word "character" | .word "char" =>
        do if ← eat "varying" then pure .varchar else pure .char
    | .word "bool" | .word "boolean" => pure .bool
    | .word "real" | .word "float4" => pure .real
    | .word "double" => do expect "precision"; pure .doublePrecision
    | .word "float" => do
      if ← read then fail "FLOAT requires the PostgreSQL profile"
      if ← eat "(" then
        let precision ← natural
        expect ")"
        unless precision ≥ 1 && precision ≤ 53 do fail "FLOAT precision must be between 1 and 53"
        pure (if precision ≤ 24 then .real else .doublePrecision)
      else pure .doublePrecision
    | .word "float8" => pure .doublePrecision
    | .word "numeric" | .word "decimal" | .word "dec" => pure .numeric
    | .word "date" => pure .date
    | .word "time" => pure .time
    | .word "timetz" => pure .timeTZ
    | .word "timestamp" => pure .timestamp
    | .word "timestamptz" => pure .timestampTZ
    | .word "interval" => pure .interval
    | .word "uuid" => pure .uuid
    | .word "json" => pure .json
    | .word "jsonb" => pure .jsonb
    | .word "bytea" => pure .bytea
    | _ => namedType token

/-- Retain bounds for static checks in PL/pgSQL declarations, CYCLE
constants and routine property identities. In a routine identity even
excess time precision is legal and does not change the input type OID. -/
private def simpleType (fuel : Nat) (deferModifiers := false) (retainTimePrecision := false) : Parser DataType := do
  let typeName ← simpleTypeHead
  let hasArguments ← eat "("
  if hasArguments && typeName == .numeric then
    let precision ← natural
    if ← eat "," then
      let negative ← eat "-"
      unless negative do let _ ← eat "+"; pure ()
      let scale ← natural
      expect ")"
      if negative && scale > 0 then return ⟨.negativeScaleNumeric precision scale,[]⟩
      if !deferModifiers && (precision == 0 || precision > 1000 || scale > 1000) then fail "unsupported NUMERIC precision/scale"
      return ⟨.numeric,[precision,scale]⟩
    expect ")"
    if !deferModifiers && (precision == 0 || precision > 1000) then fail "unsupported NUMERIC precision"
    return ⟨.numeric,[precision]⟩
  let modifiers ← if hasArguments then do
    let values ← separated natural fuel
    expect ")"
    pure values
    else pure []
  let (typeName, modifiers) ← if typeName == .interval && modifiers.isEmpty then do
    match ← intervalQualifier with
    | some (fields, precision) => pure (TypeName.intervalRange fields, precision)
    | none => pure (typeName, modifiers)
    else pure (typeName, modifiers)
  let typeName ← if typeName == .time || typeName == .timestamp then do
    if ← eat "with" then
      expect "time"
      expect "zone"
      pure (if typeName == .time then .timeTZ else .timestampTZ)
    else if ← eat "without" then
      expect "time"
      expect "zone"
      pure typeName
    else pure typeName
    else pure typeName
  match typeName, modifiers with
  | _, [] => pure ()
  | .bit, [n] | .varbit, [n] =>
      if !deferModifiers && (n == 0 || n > 83886080) then fail "bit length must be between 1 and 83886080"
  | .varchar, [n] => if !deferModifiers && (n == 0) then fail "VARCHAR length must be positive"
  | .char, [n] =>
      if !deferModifiers && (n == 0 || n > 10485760) then fail "character length must be between 1 and 10485760"
  | .numeric, [p] => if p == 0 || p > 1000 then fail "NUMERIC precision must be between 1 and 1000"
  | .numeric, [p,s] => if p == 0 || p > 1000 || s > 1000 then fail "unsupported NUMERIC precision/scale"
  | .time, [p] | .timeTZ, [p] | .timestamp, [p] | .timestampTZ, [p] | .interval, [p] =>
      if !retainTimePrecision && p > 6 then fail "fractional-second precision must be between 0 and 6"
  | .intervalRange fields, [_] =>
      if !fields.allowsPrecision then fail "invalid interval field precision"
  | .named .., _ => pure ()
  | _, _ => fail "invalid type modifiers"
  pure {name := typeName, modifiers}

private def dataTypeWith (propertyIdentity : Bool) (fuel : Nat) : Parser DataType := do
  let base ← simpleType fuel (deferModifiers := propertyIdentity) (retainTimePrecision := propertyIdentity)
  return {base with name := ← arraySuffixes fuel base.name}

private def dataType := dataTypeWith false

private def objectTypeBounds (fuel : Nat) (setOf : Bool) (base : DataType) : Parser ObjectTypeName := do
  let arrayKeyword ← eat "array"
  let mut bounds := #[]
  for _ in [:fuel] do
    unless ← eat "[" do break
    let length ← if ← isAt "]" then pure none else some <$> natural
    expect "]"
    bounds := bounds.push length
    if arrayKeyword then break
  return ⟨base,setOf,arrayKeyword,bounds.toList⟩

private def objectTypeName (fuel : Nat) : Parser ObjectTypeName := do
  let setOf ← eat "setof"
  objectTypeBounds fuel setOf (← simpleType fuel)

private def operatorToken (s : String) : Bool :=
  !s.isEmpty && s.utf8ByteSize < 64 && s != "=>" && s.toList.all pgOperatorChar

private def genericOperator (s : String) : Bool :=
  operatorToken s && !["+", "-", "*", "/", "%", "^", "<", ">", "=", "<=", ">=", "<>", "!="].contains s

private def wrappedOperator : Parser Bool := do
  return (← isAt "operator") && (← get).tokens[1]?.any (·.kind == .symbol "(")

private def exprOperator (fuel : Nat) : Parser ExpressionOperator := do
  let wrapped ← wrappedOperator
  let mut names := #[]
  if wrapped then
    expect "operator"; expect "("
    for _ in [:fuel] do
      if (← peek).kind matches .symbol _ then break
      names := names.push (← columnIdentifier)
      expect "."
  let .symbol op := (← pop).kind | fail "expected a PostgreSQL operator name"
  unless operatorToken op do fail "expected a PostgreSQL operator symbol"
  if wrapped then expect ")"
  return ⟨names.toList,op,wrapped⟩

private def binInfo (token : Lexeme) : Option (BinOp × Nat) := match token.keyword with
  | .word "or" => some (.or, 1) | .word "and" => some (.and, 2)
  | .symbol "=" => some (.eq, 4) | .symbol "<>" | .symbol "!=" => some (.ne, 4)
  | .symbol "<" => some (.lt, 4) | .symbol "<=" => some (.le, 4)
  | .symbol ">" => some (.gt, 4) | .symbol ">=" => some (.ge, 4)
  | .symbol "+" => some (.add, 6) | .symbol "-" => some (.sub, 6)
  | .symbol "*" => some (.mul, 7) | .symbol "/" => some (.div, 7) | .symbol "%" => some (.mod, 7)
  | _ => none
private def aggregateFn : String → Option AggregateFn
  | "count" => some .count | "sum" => some .sum | "avg" => some .avg
  | "min" => some .min | "max" => some .max | _ => none
/-- Try complete alternatives from the same token position. A parenthesized
SELECT prefix is ambiguous with a scalar expression or a derived-first join;
only consuming the complete enclosing production can disambiguate it. -/
private def alternative (first second : Parser α) : Parser α := fun sqlite tokens =>
  match first sqlite tokens with
  | .ok result => .ok result
  | .error firstError =>
    match second sqlite tokens with
    | .ok result => .ok result
    | .error secondError =>
      .error (if firstError.position.offset ≥ secondError.position.offset then firstError else secondError)

/-- PostgreSQL's generic, numeric and bit type productions accept expr_list.
Character and datetime types use a single Iconst instead. -/
private def expressionTypeModifiers (fuel : Nat) (arg : Parser Expr) : Parser (ObjectTypeName × List Expr) := do
  if ← read then fail "PostgreSQL type modifiers require the PostgreSQL parser"
  let t ← simpleTypeHead
  expect "("
  let args ← match t with
    | .varchar | .char | .time | .timestamp | .interval => do
      let n ← natural
      if n > 2147483647 then fail "expected PostgreSQL integer constant"
      pure [Expr.literal (.int n)]
    | .numeric | .bit | .varbit | .named .. | .date | .text | .uuid | .name | .json | .jsonb | .bytea =>
      separated arg fuel
    | _ => fail "type has no modifier production"
  expect ")"
  let mut head := t
  if t == .time || t == .timestamp then
    if ← eat "with" then
      expect "time"; expect "zone"
      head := if t == .time then .timeTZ else .timestampTZ
    else if ← eat "without" then
      expect "time"; expect "zone"
  return (← objectTypeBounds fuel false ⟨head,[]⟩,args)

/-- Typename admits SETOF and array suffixes. SimpleTypename, used by
XMLSERIALIZE, admits neither. Keep expression-valued modifiers in source order. -/
private def writtenObjectType (fuel : Nat) (operand : Parser Expr) (simple := false) :
    Parser (ObjectTypeName × List Expr) := do
  let setOf ← if simple || (← read) then pure false else eat "setof"
  alternative (do
    let t ← simpleType fuel
    if simple then return (⟨t,false,false,[]⟩,[])
    return (← objectTypeBounds fuel setOf t,[])) (do
      let (t,args) ← expressionTypeModifiers fuel operand
      if simple && (t.arrayKeyword || !t.bounds.isEmpty) then fail "expected a simple type"
      return ({t with setOf},args))

private def castTarget (fuel : Nat) (value : Expr) (arg : Parser Expr) : Parser Expr := do
  -- SQLite has no PostgreSQL Typename fallback for arrays or expression modifiers.
  if ← read then return .cast value (← dataType fuel)
  alternative (.cast value <$> dataType fuel) (do
    let (t,args) ← writtenObjectType fuel arg
    return .pgScalar (.modifiedCast t args.length) (value :: args))

/-- Type modifiers in a string constant are expression lists, including user-defined
typmods. Distinguish these from ordinary function calls before parsing arguments. -/
private def modifiedStringAhead : Parser Bool := do
  let mut depth := 0
  let mut entered := false
  let mut after := false
  for t in (← get).tokens do
    if after then return t.kind matches .text _
    match t.kind with
    | .symbol "(" => depth := depth + 1; entered := true
    | .symbol ")" => if depth == 0 then return false else depth := depth - 1; after := depth == 0
    | .word _ | .quoted _ | .symbol "." => pure ()
    | _ => if !entered then return false
  return false

private def namedStringAhead : Parser Bool := do
  let tokens := (← get).tokens
  return tokens[1]?.any (fun t => t.kind matches .text _) ||
    (tokens[1]?.any (·.kind == .symbol ".") && tokens[3]?.any (fun t => t.kind matches .text _))

private def typeWord (word : String) : Bool :=
  ["smallint", "int2", "int", "integer", "int4", "bigint", "int8", "text", "varchar",
   "character", "char", "bool", "boolean", "real", "float4", "double", "float8",
   "numeric", "decimal", "date", "time", "timetz", "timestamp", "timestamptz",
   "bit", "varbit", "interval", "uuid", "xml", "tid", "json", "jsonb", "bytea", "name"].contains word

/-- PostgreSQL typed string constants are represented by the same cast tree as
CAST(string AS type). Bare CHAR and BIT constants use the unmodified catalog
type, preserving the value at its original length. -/
private def typedString (fuel : Nat) (deferModifiers := false) : Parser Expr := do
  if ← eat "interval" then
    let prefixPrecision ← if ← eat "(" then do
      let precision ← natural
      expect ")"
      if precision > 6 then fail "fractional-second precision must be between 0 and 6"
      pure (some precision)
      else pure none
    let value ← match (← pop).kind with
      | .text value => pure value
      | _ => fail "INTERVAL requires a string before its field qualifier"
    let type ← match prefixPrecision with
      | some precision =>
          if ← intervalFieldsStart then fail "INTERVAL prefix precision cannot combine with a field qualifier"
          pure (⟨.interval, [precision]⟩ : DataType)
      | none =>
          match ← intervalQualifier with
          | some (fields, precision) => pure ⟨.intervalRange fields, precision⟩
          | none => pure ⟨.interval, []⟩
    return .cast (.literal (.text value)) type
  let type ← if deferModifiers then simpleType fuel true else dataType fuel
  if type.name.isArray then
    fail "array typed-string constants require CAST or ::"
  let value ← match (← pop).kind with
    | .text value => pure value
    | _ => fail "expected string after SQL type"
  let type := if type.modifiers.isEmpty && type.name == .bit then ⟨.named (some "pg_catalog") "bit",[]⟩
    else if type.modifiers.isEmpty && type.name == .char then ⟨.named (some "pg_catalog") "bpchar",[]⟩ else type
  pure (.cast (.literal (.text value)) type)

/-- This is a lookahead hint, not proof that the entire group is a query. -/
private def queryStart : Parser Bool := do
  let tokens := (← get).tokens.dropWhile (fun t => t.kind == .symbol "(")
  pure (match tokens.head? with
    | some token => [.word "select", .word "with", .word "values", .word "table"].contains token.kind.keyword
    | none => false)

private def parseJoinKind : Parser (Option JoinKind) := do
  if ← eat "left" then
    let _ ← eat "outer"
    expect "join"
    return some JoinKind.left
  if ← eat "right" then
    let _ ← eat "outer"
    expect "join"
    return some JoinKind.right
  if ← eat "full" then
    let _ ← eat "outer"
    expect "join"
    return some JoinKind.full
  if ← eat "inner" then
    expect "join"
    return some JoinKind.inner
  if ← eat "cross" then
    expect "join"
    return some JoinKind.cross
  if ← eat "join" then return some JoinKind.inner
  return none


/-- Only a top-level FORMAT JSON or RETURNING following the child SELECT ends a
JSON_ARRAY query. Lexical parentheses inside the child query protect its own clauses. -/
private def jsonQueryLength : List LexToken → Nat → Nat
  | [],_ => 0
  | x :: xs,depth =>
    if depth == 0 && (x.kind == .symbol ")" || x.kind.keyword == .word "returning" ||
        (x.kind.keyword == .word "format" && xs.head?.any (·.kind.keyword == .word "json"))) then 0
    else if x.kind == .eof then 0 else 1 + jsonQueryLength xs
      (if x.kind == .symbol "(" then depth+1 else if x.kind == .symbol ")" then depth-1 else depth)

private def sqlFunctionHead (tokens : List LexToken) : Bool :=
  match tokens with
  | first :: rest => match first.kind with
    | .word n =>
      ["current_date","current_time","current_timestamp","localtime","localtimestamp",
       "current_catalog","current_role","current_schema","current_user","session_user","system_user","user"].contains n ||
      (["cast","coalesce","nullif","greatest","least","position","overlay","normalize","substring","treat",
        "trim","extract","json_arrayagg","json_objectagg","xmlconcat","xmlelement","xmlexists","xmlforest","xmlparse","xmlpi","xmlroot",
        "xmlserialize","json_object","json_array"].contains n && rest.head?.any (·.kind == .symbol "(")) ||
      (n == "collation" && rest.head?.any (·.kind == .word "for"))
    | _ => false
  | [] => false

private def jsonFormatClause : Parser JsonFormat := do
  if !(← eat "format") then return .omitted
  expect "json"
  if ← eat "encoding" then return .json (some (← columnIdentifier))
  return .json none

private def jsonReturningClause (fuel : Nat) (operand : Parser Expr) :
    Parser (Option JsonReturning × List Expr) := do
  unless ← eat "returning" do return (none,[])
  let (target, written, args) ← alternative
    (do return (← dataType fuel, none, [])) (do
      let (t,ms) ← writtenObjectType fuel operand
      return (t.lookupType, some (t,ms.length), ms))
  return (some ⟨target,← jsonFormatClause,written⟩,args)

private def jsonNullClause : Parser (Option Bool) := do
  if !(← isAt "null") && !(← isAt "absent") then return none
  let absent ← eat "absent"
  unless absent do expect "null"
  expect "on"; expect "null"
  return some absent

private def jsonKeysClause : Parser JsonKeyClause := do
  let starts : Bool := match (← get).tokens with
    | a :: b :: _ => (a.kind.keyword == .word "with" || a.kind.keyword == .word "without") &&
        b.kind.keyword == .word "unique"
    | _ => false
  unless starts do return .omitted
  let unique ← eat "with"
  unless unique do expect "without"
  expect "unique"
  return .explicit unique (← eat "keys")

private def temporalValue? : Parser (Option ContextValue) := do
  if ← read then return none
  if ← eat "current_date" then return some .currentDate
  let form ← match (← peek).kind.keyword with
    | .word "current_time" => pure ContextValue.currentTime
    | .word "current_timestamp" => pure ContextValue.currentTimestamp
    | .word "localtime" => pure ContextValue.localTime
    | .word "localtimestamp" => pure ContextValue.localTimestamp
    | _ => return none
  let _ ← pop
  let precision ← if ← eat "(" then do
    let n ← natural
    unless n ≤ 2147483647 do fail "expected a PostgreSQL integer precision"
    expect ")"
    pure (some n)
    else pure none
  return some (form precision)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
mutual
  -- PostgreSQL's BETWEEN lower bound is b_expr: an unparenthesized
  -- COLLATE is excluded, while function arguments and grouped expressions
  -- re-enter ordinary a_expr. Keep that distinction independent of precedence.
  private def expression (fuel minPrec : Nat) (collateAllowed : Bool := true) : Parser Expr :=
    match fuel with
    | 0 => fail "expression nesting bound exceeded"
    | fuel + 1 => do
      let left ← atom fuel collateAllowed
      tailExpr fuel minPrec left 0 collateAllowed

  private def atom (fuel : Nat) (collateAllowed : Bool := true) : Parser Expr :=
    match fuel with
    | 0 => fail "expression nesting bound exceeded"
    | fuel + 1 => do
      preparePrimaryOperator
      if collateAllowed && (← eat "not") then
        return .unary .not (← expression fuel (if ← read then 3 else 2) collateAllowed)
      if ← eat "+" then return .unary .pos (← expression fuel 11 collateAllowed)
      if ← eat "-" then return .unary .neg (← expression fuel 11 collateAllowed)
      let prefixForm := match (← peek).kind with
        | .symbol "~" => some PgScalarForm.complement | .symbol "@" => some .absolute
        | .symbol "|/" => some .squareRoot | .symbol "||/" => some .cubeRoot | _ => none
      if let some form := prefixForm then
        if ← read then fail "This prefix operator requires PostgreSQL"
        let _ ← pop
        return .pgScalar form [← expression fuel 6 collateAllowed]
      if !(← read) && ((← wrappedOperator) || (match (← peek).kind with
          | .symbol s => s != "?" && genericOperator s | _ => false)) then
        let op ← exprOperator fuel
        return .pgScalar (.operatorCall op true) [← expression fuel 6 collateAllowed]
      if collateAllowed && !(← read) && (← eat "default") then return .setToDefault
      if ← eat "null" then return .null
      if !(← read) then
        if let first :: second :: _ := (← get).tokens then
          if let .word prefixName := first.kind then
            if (prefixName == "b" || prefixName == "x") && second.position.offset == first.position.offset+1 then
              if let .text digits := second.kind then
                let _ ← pop; let _ ← pop
                return .pgScalar (.bitLiteral (prefixName == "x") digits) []
      if !(← read) && ((← peek).kind matches .word _ | .quoted _) && (← modifiedStringAhead) then
        let value ← alternative (some <$> typedString fuel) <| alternative (do
          let head ← if (← isAt "bit") || (← isAt "numeric") || (← isAt "decimal") || (← isAt "dec") then simpleTypeHead
            else do
              let start ← peek
              if let .word word := start.kind then
                if (PostgresGrammar.Generated.keyword word.toLower).any (fun k =>
                    ["RESERVED_KEYWORD","COL_NAME_KEYWORD"].contains k.category) then
                  fail "this type has its own constant-modifier grammar"
              let path ← qualifiedName fuel
              match path with
              | [name] => pure (.named none name)
              | [schema,name] => pure (.named (some schema) name)
              | _ => fail "generic type literal needs its qualified type name"
          expect "("
          let mods ← separated (expression fuel 0) fuel
          expect ")"
          let .text literal := (← pop).kind | fail "expected a type string constant"
          pure (some (Expr.pgScalar (.modifiedTypeLiteral head mods.length literal) mods))) (pure none)
        if let some expr := value then return expr
      if ← eat "true" then return .literal (.bool true)
      if ← eat "false" then return .literal (.bool false)
      -- SQL value functions are distinct from ordinary quoted/qualified calls.
      -- CURRENT_SCHEMA is also a type/function keyword and may head a call.
      if let some form ← temporalValue? then return .contextValue form
      if ← eat "current_schema" then
        if ← eat "(" then
          return ← callBody fuel ["current_schema"]
        return .contextValue .currentSchema
      if ← eat "current_catalog" then return .contextValue .currentCatalog
      if ← eat "current_user" then return .contextValue .currentUser
      if ← eat "user" then return .contextValue .user
      if ← eat "current_role" then return .contextValue .currentRole
      if ← eat "session_user" then return .contextValue .sessionUser
      if ← eat "system_user" then return .contextValue .systemUser
      if ← eat "array" then
        if ← read then fail "array constructors are not supported by the SQLite profile"
        if ← eat "(" then
          let child ← query fuel
          expect ")"
          return .arrayQuery child
        return ← arrayBracket fuel
      if (← isAt "row") && ((← get).tokens.drop 1).head?.any (fun t => t.kind == .symbol "(") then
        let _ ← pop
        if ← read then fail "ROW constructors require tuple syntax in the SQLite profile"
        expect "("
        let fields ← if ← eat ")" then pure [] else do
          let fields ← separated (expression fuel 0) fuel
          expect ")"
          pure fields
        return ← periodTail fuel fields collateAllowed
      if !(← read) && (← isAt "trim") && ((← get).tokens.drop 1).head?.any (·.kind == .symbol "(") then
        expect "trim"
        expect "("
        let fn ← if ← eat "leading" then pure "ltrim" else if ← eat "trailing" then pure "rtrim" else do
          let _ ← eat "both"
          pure "btrim"
        let args ← if ← eat "from" then separated (expression fuel 0) fuel else do
          let before := (← get).anonymousCount
          let first ← expression fuel 0
          let afterFirst := (← get).anonymousCount
          if ← eat "from" then
            let targets ← separated (expression fuel 0) fuel
            if before != afterFirst && afterFirst != (← get).anonymousCount then
              fail "use numbered parameters on both sides of TRIM FROM"
            pure (targets ++ [first])
          else if ← eat "," then pure (first :: (← separated (expression fuel 0) fuel))
          else pure [first]
        expect ")"
        return .call ["pg_catalog",fn] args
      if !(← read) then
        match (← get).tokens with
        | first :: next :: _ =>
          match first.kind, next.kind with
          | .word "position", .symbol "(" =>
            expect "position"; expect "("
            let needle ← expression fuel 2 false
            expect "in"
            let haystack ← expression fuel 2 false
            expect ")"
            return .pgScalar .position [needle,haystack]
          | .word "overlay", .symbol "(" =>
            expect "overlay"; expect "("
            return ← alternative (do
              let subject ← expression fuel 0
              expect "placing"
              let replacement ← expression fuel 0
              expect "from"
              let start ← expression fuel 0
              let count ← if ← eat "for" then some <$> expression fuel 0 else pure none
              expect ")"
              pure (.pgScalar (.overlay count.isSome) ([subject,replacement,start] ++ count.toList)))
              (callBody fuel ["overlay"])
          | .word "normalize", .symbol "(" =>
            expect "normalize"; expect "("
            let arg ← expression fuel 0
            let form ← if ← eat "," then do
              let .word n := (← pop).kind | fail "expected a Unicode normalization form"
              let some f := NormalForm.ofKeyword? n | fail "unknown Unicode normalization form"
              pure (some f)
              else pure none
            expect ")"
            return .pgScalar (.normalize form) [arg]
          | .word "collation", .word "for" =>
            expect "collation"; expect "for"; expect "("
            let arg ← expression fuel 0
            expect ")"
            return .pgScalar .collationFor [arg]
          | _,_ => pure ()
        | _ => pure ()
      if (← isAt "extract") && ((← get).tokens.drop 1).head?.any (fun t => t.kind == .symbol "(") then
        let _ ← pop
        if ← read then fail "EXTRACT is not supported by the SQLite profile"
        expect "("
        let field ← extractField
        expect "from"
        let arg ← expression fuel 0
        expect ")"
        return .extract field arg
      if (← isAt "substring") && ((← get).tokens.drop 1).head?.any (fun t => t.kind == .symbol "(") then
        let _ ← pop
        expect "("
        return ← alternative (callBody fuel ["substring"]) (substringBody fuel)
      if !(← read) && (← isAt "grouping") && (← get).tokens[1]?.any (·.kind == .symbol "(") then
        expect "grouping"; expect "("
        let xs ← separated (expression fuel 0) fuel
        expect ")"
        return .pgScalar (.groupingValue xs.length) xs
      if !(← read) && ((← isAt "json_arrayagg") || (← isAt "json_objectagg")) &&
          ((← get).tokens.drop 1).head?.any (fun t => t.kind == Lexeme.symbol "(") then
        let object ← eat "json_objectagg"
        unless object do expect "json_arrayagg"
        expect "("
        let value ← jsonAggregateBody fuel object
        return ← callSuffix fuel [] value false
      let jsonCtor : Option Bool := match (← get).tokens with
        | first :: next :: _ => if next.kind == Lexeme.symbol "(" then (match first.kind.keyword with
          | .word "json_object" => some true | .word "json_array" => some false | _ => none) else none
        | _ => none
      if let some object := jsonCtor then
        let _ ← pop
        expect "("
        if ← read then return ← callBody fuel [if object then "json_object" else "json_array"]
        if object then return ← alternative (jsonBody fuel true) (callBody fuel ["pg_catalog","json_object"])
        return ← jsonBody fuel false
      let xmlName := match (← get).tokens with
        | first :: next :: _ => match first.kind.keyword with
          | .word name => if next.kind == .symbol "(" &&
                ["xmlexists","xmlparse","xmlserialize","xmlconcat","xmlforest","xmlelement","xmlpi","xmlroot"].contains name
              then some name else none
          | _ => none
        | _ => none
      if let some name := xmlName then
        let _ ← pop
        expect "("
        if ← read then return ← callBody fuel [name]
        return ← xmlBody fuel name
      if ← eat "case" then
        let operand ← if ← isAt "when" then pure none else do pure (some (← expression fuel 0))
        let branches ← caseBranches fuel
        let otherwise ← if ← eat "else" then do pure (some (← expression fuel 0)) else pure none
        expect "end"
        return .caseExpr operand branches otherwise
      -- These COL_NAME_KEYWORDs also introduce special SQL forms.
      -- PostgreSQL only selects the special form before an opening parenthesis.
      if (← read) || (← get).tokens[1]?.any (·.kind == .symbol "(") then
        if ← eat "coalesce" then
          expect "("
          let args ← separated (expression fuel 0) fuel
          expect ")"
          return .coalesce args
        if ← eat "greatest" then
          expect "("
          let args ← separated (expression fuel 0) fuel
          expect ")"
          return .greatest args
        if ← eat "least" then
          expect "("
          let args ← separated (expression fuel 0) fuel
          expect ")"
          return .least args
        if ← eat "nullif" then
          expect "("
          let left ← expression fuel 0
          expect ","
          let right ← expression fuel 0
          expect ")"
          return .nullIf left right
        if ← eat "exists" then
          expect "("
          let q ← query fuel
          expect ")"
          return .exists q
        if !(← read) && (← eat "treat") then
          expect "("
          let value ← expression fuel 0
          expect "as"
          let (target,ms) ← writtenObjectType fuel (expression fuel 0)
          expect ")"
          unless ms.isEmpty do return .pgScalar (.modifiedTreat target ms.length) (value :: ms)
          return .pgScalar (.treat target) [value]
      if ← eat "cast" then
        expect "("
        let value ← expression fuel 0
        expect "as"
        let cast ← castTarget fuel value (expression fuel 0)
        expect ")"
        return cast
      if ← eat "(" then
        let grouped : Parser (Expr × Bool) := do
          let value ← expression fuel 0
          if ← eat "," then
            let fields ← separated (expression fuel 0) fuel
            expect ")"
            return (← periodTail fuel (value :: fields) collateAllowed, false)
          expect ")"
          pure (value, true)
        if ← queryStart then
          let (value, indirect) ← alternative (do
            let q ← query fuel
            expect ")"
            pure (.scalarQuery q, true)) grouped
          return ← if indirect then subscriptTail fuel value else pure value
        let (value, indirect) ← grouped
        return ← if indirect then subscriptTail fuel value else pure value
      match (← peek).kind with
      | .number raw =>
        let _ ← pop
        match raw.toNat? with
        | some n => return .literal (.int n)
        | none => return .decimal raw
      | .text value => let _ ← pop; return .literal (.text value)
      | .symbol "?" =>
          let _ ← pop
          if !(← read) then
            if let .number _ := (← peek).kind then
              -- A numeric literal cannot implicitly alias a SQL parameter.
              -- Trivia between this prefix operator and its operand has
              -- no effect. SQLite numbering is handled by its lexer.
              -- Decorate the canonical form to keep it distinct from an anonymous slot.
              return .pgScalar (.operatorCall ⟨[],"?",true⟩ true) [← expression fuel 6 collateAllowed]
          let value ← consumeParameter (.anonymous 0)
          return ← subscriptTail fuel (.parameter value)
      | .parameter value =>
          let _ ← pop
          let value ← consumeParameter value
          return ← subscriptTail fuel (.parameter value)
      | .word word =>
        if typeWord word.toLower || (← namedStringAhead) then
          return ← alternative (typedString fuel) (namedAtom fuel)
        match aggregateFn word.toLower with
        | some fn =>
          let original ← get
          let _ ← pop
          if ← eat "(" then
            -- Ordinary func_application also admits named notation for names
            -- that otherwise take the aggregate path. Binding remains separate.
            let named ← alternative (do
              let value ← callBody fuel [word]
              match value with
              | .namedCall .. | .pgScalar (.orderedCall ..) _ => pure (some value)
              | .pgScalar (.quantifiedCall style _ labels orders) _ =>
                if style == .star && fn == .count then fail "ordinary COUNT(*)"
                if style == .distinct && labels.length == 1 && orders.isEmpty then fail "ordinary DISTINCT aggregate"
                pure (some value)
              | .call _ args => if args.length == 1 then fail "ordinary aggregate call" else pure (some value)
              | _ => fail "ordinary aggregate call") (pure none)
            if let some value := named then return ← callSuffix fuel [word.toLower] value true
            let distinct ← eat "distinct"
            let value ← if fn == .count && (← eat "*") then
              if distinct then fail "COUNT(DISTINCT *) is unsupported" else pure Expr.countAll
              else do pure (.aggregate fn (← expression fuel 0) distinct)
            expect ")"
            return ← callSuffix fuel [word.toLower] value true
          set original
          return ← namedAtom fuel
        | none =>
          namedAtom fuel
      | .quoted _ =>
        if ← namedStringAhead then return ← alternative (typedString fuel) (namedAtom fuel)
        namedAtom fuel
      | _ => fail "expected expression"

  private def arrayBracket : Nat → Parser Expr
    | 0 => fail "array constructor nesting bound exceeded"
    | fuel + 1 => do
      expect "["
      if ← eat "]" then return .array []
      -- PostgreSQL's raw nested bracket list is a separate production from
      -- its expression list. Bare brackets are never general expressions.
      let elements ← if ← isAt "[" then separated (arrayBracket fuel) fuel
        else separated (expression fuel 0) fuel
      expect "]"
      pure (.array elements)

  /-- Only columns, parameters and parenthesized expressions call this parser.
  It preserves each contiguous bracket run and any subsequent composite fields. -/
  private def subscriptTail : Nat → Expr → Parser Expr
    | 0, _ => fail "array subscript nesting bound exceeded"
    | fuel + 1, base => do
      if ← eat "." then
        if ← read then fail "composite field selection is PostgreSQL-specific"
        if ← eat "*" then return .pgScalar .expressionStar [base]
        let fieldName ← attributeName
        return ← subscriptTail fuel (.fieldSelect base fieldName)
      unless ← isAt "[" do return base
      if ← read then fail "array subscripts are not supported by the SQLite profile"
      subscriptTail fuel (.subscript base (← subscriptGroups fuel))

  private def subscriptGroups : Nat → Parser (List Subscript)
    | 0 => fail "array subscript input bound exceeded"
    | fuel + 1 => do
      expect "["
      let bound ← if ← eat ":" then do
        let upper ← if ← isAt "]" then pure none else do pure (some (← expression fuel 0))
        pure (Subscript.slice none upper)
        else do
          let lower ← expression fuel 0
          if ← eat ":" then
            let upper ← if ← isAt "]" then pure none else do pure (some (← expression fuel 0))
            pure (.slice (some lower) upper)
          else pure (.index lower)
      expect "]"
      let rest ← if ← isAt "[" then subscriptGroups fuel else pure []
      pure (bound :: rest)

  private def callArgument : Nat → Parser CallArgument
    | 0 => fail "function argument input bound exceeded"
    | fuel + 1 => alternative (do
        let name ← argumentName
        prepareInfixOperator
        let spelling ← if ← eat "=>" then pure NamedArgumentNotation.arrow
          else do expect ":="; pure .assignment
        if ← read then fail "named function arguments are outside the SQLite profile"
        pure (.named name (← expression fuel 0) spelling))
      (do pure (.positional (← expression fuel 0)))

  private def callBody : Nat → List Name → Parser Expr
    | 0, _ => fail "function argument input bound exceeded"
    | fuel + 1, name => do
        if ← eat ")" then return .call name []
        let pg := !(← read)
        let distinct ← if pg then eat "distinct" else pure false
        let allArgs ← if pg && !distinct then eat "all" else pure false
        let star ← if pg && !distinct && !allArgs then eat "*" else pure false
        if star then
          expect ")"
          return .pgScalar (.quantifiedCall .star name [] []) []
        let marked ← separated (do
          let variadic ← if pg && !distinct && !allArgs then eat "variadic" else pure false
          let arg ← callArgument fuel
          return (variadic,arg)) fuel
        let args := marked.map Prod.snd
        let variadic := marked.getLast?.any Prod.fst
        if marked.dropLast.any Prod.fst then fail "VARIADIC must be the final function argument"
        if distinct || allArgs || variadic then
          let sorts ← if ← eat "order" then do expect "by"; separated (orderItem fuel) fuel else pure []
          expect ")"
          let style := if distinct then AggregateCallStyle.distinct else if allArgs then .all else .variadic
          let labels := args.map fun a => match a with
            | .positional _ => none | .named n _ spelling => some (n,spelling)
          return .pgScalar (.quantifiedCall style name labels (sorts.map fun s => ⟨s.direction,s.nullsFirst⟩))
            (args.map CallArgument.expression ++ sorts.map OrderBy.expr)
        if pg && (← isAt "order") then
          expect "order"
          expect "by"
          let sorts ← separated (orderItem fuel) fuel
          expect ")"
          let written := args.map fun a => match a with
            | .positional _ => none
            | .named label _ spelling => some (label,spelling)
          return .pgScalar (.orderedCall name written (sorts.map (fun s => ⟨s.direction,s.nullsFirst⟩)))
            (args.map CallArgument.expression ++ sorts.map OrderBy.expr)
        expect ")"
        if args.any (fun arg => arg.name?.isSome) then return .namedCall name args
        return .call name (args.map CallArgument.expression)

  private def callSuffix (fuel : Nat) (names : List Name) (value : Expr) (allowWithin : Bool) : Parser Expr := do
    let pg := !(← read)
    let within ← if pg && allowWithin then eat "within" else pure false
    let value ← if within then do
      match value with
      | .pgScalar (.orderedCall ..) _ | .pgScalar (.quantifiedCall .distinct ..) _ |
        .pgScalar (.quantifiedCall .variadic ..) _ | .aggregate _ _ true => fail "incompatible WITHIN GROUP argument decoration"
      | .pgScalar (.quantifiedCall _ _ _ (_::_)) _ => fail "multiple aggregate ORDER BY clauses"
      | _ => pure ()
      expect "group"; expect "("; expect "order"; expect "by"
      let sorts ← separated (orderItem fuel) fuel
      expect ")"
      pure (.pgScalar (.withinGroup (sorts.map fun s => ⟨s.direction,s.nullsFirst⟩)) (value :: sorts.map OrderBy.expr))
    else pure value
    let value ← if ← eat "filter" then do
      expect "("; expect "where"
      let predicate ← expression fuel 0
      expect ")"
      pure (.filteredAggregate value predicate)
    else pure value
    if pg && (← isAt "over") then return ← alternative (windowBody fuel names value) (appliedWindow fuel value)
    return value

  private def periodTail : Nat → List Expr → Bool → Parser Expr
    | 0, _, _ => fail "OVERLAPS depth exceeded"
    | fuel + 1, left, allowed => do
      if (← read) || !allowed || !(← isAt "overlaps") then return .row left
      expect "overlaps"
      unless left.length == 2 do fail "OVERLAPS requires two left endpoints"
      let _ ← eat "row"
      expect "("
      let right ← separated (expression fuel 0) fuel
      expect ")"
      unless right.length == 2 do fail "OVERLAPS requires two right endpoints"
      return .pgScalar .periodOverlaps (left ++ right)

  private def jsonValue (fuel : Nat) : Parser (Expr × JsonFormat) := do
    let value ← expression fuel 0
    return (value,← jsonFormatClause)

  private def jsonEntry (fuel : Nat) : Parser ((JsonPairNotation × JsonFormat) × (Expr × Expr)) := do
    let key ← expression fuel 0
    let separator ← if ← eat ":" then pure JsonPairNotation.colon else do expect "value"; pure .value
    let (value,format) ← jsonValue fuel
    return ((separator,format),(key,value))

  private def jsonAggregateBody (fuel : Nat) (object : Bool) : Parser Expr := do
    if object then
      let ((sep,format),(key,v)) ← jsonEntry fuel
      let nulls ← jsonNullClause
      let keys ← jsonKeysClause
      let (out,modifiers) ← jsonReturningClause fuel (expression fuel 0)
      expect ")"
      return .pgScalar (.jsonAggregate (.object sep format nulls keys out)) ([key,v] ++ modifiers)
    let (v,format) ← jsonValue fuel
    let sorts ← if ← eat "order" then do expect "by"; separated (orderItem fuel) fuel else pure []
    let nulls ← jsonNullClause
    let (out,modifiers) ← jsonReturningClause fuel (expression fuel 0)
    expect ")"
    return .pgScalar (.jsonAggregate (.array format (sorts.map fun s => ⟨s.direction,s.nullsFirst⟩) nulls out))
      (v :: sorts.map OrderBy.expr ++ modifiers)

  private def jsonBody : Nat → Bool → Parser Expr
    | 0,_ => fail "SQL/JSON constructor depth exceeded"
    | fuel + 1,object => do
      if !object && (← queryStart) then
        let st ← get
        let length := jsonQueryLength st.tokens 0
        let afterQuery := st.tokens.drop length
        let some stop := afterQuery.head? | fail "expected a JSON_ARRAY query terminator"
        set {st with tokens := st.tokens.take length ++ [{stop with kind := .eof}]}
        let child ← query fuel
        unless (← peek).kind == .eof do fail "unexpected tokens in JSON_ARRAY query"
        modify fun state => {state with tokens := afterQuery}
        let format ← jsonFormatClause
        let (output,modifiers) ← jsonReturningClause fuel (expression fuel 0)
        expect ")"
        return .pgScalar (.jsonArrayQuery format output) (.scalarQuery child :: modifiers)
      if (← isAt ")") || (← isAt "returning") then
        let (output,modifiers) ← jsonReturningClause fuel (expression fuel 0)
        expect ")"
        let form := if object then JsonConstructor.object [] none .omitted output else .array [] none output
        return .pgScalar (.jsonConstruct form) modifiers
      if object then
        let entries ← separated (jsonEntry fuel) fuel
        let nulls ← jsonNullClause
        let keys ← jsonKeysClause
        let (output,modifiers) ← jsonReturningClause fuel (expression fuel 0)
        expect ")"
        return .pgScalar (.jsonConstruct (.object (entries.map Prod.fst) nulls keys output))
          (entries.flatMap (fun (_,(key,value)) => [key,value]) ++ modifiers)
      let entries ← separated (jsonValue fuel) fuel
      let nulls ← jsonNullClause
      let (output,modifiers) ← jsonReturningClause fuel (expression fuel 0)
      expect ")"
      return .pgScalar (.jsonConstruct (.array (entries.map Prod.snd) nulls output)) (entries.map Prod.fst ++ modifiers)

  private def xmlField (fuel : Nat) : Parser (Expr × Option Name) := do
    let value ← expression fuel 0
    let name ← if ← eat "as" then some <$> attributeName else pure none
    return (value,name)

  private def xmlBody : Nat → String → Parser Expr
    | 0,_ => fail "XML expression depth exceeded"
    | fuel + 1,name => do
      let (form,args) ← match name with
        | "xmlexists" => do
          let path ← xmlTableCExpr fuel
          expect "passing"
          let before ← xmlPassing
          let doc ← xmlTableCExpr fuel
          let afterDoc ← xmlPassing
          pure (XmlForm.existsPath before afterDoc,[path,doc])
        | "xmlparse" | "xmlserialize" => do
          let document ← eat "document"
          unless document do expect "content"
          let value ← expression fuel 0
          if name == "xmlparse" then
            let space ← if (← isAt "preserve") || (← isAt "strip") then do
                let keep ← eat "preserve"
                unless keep do expect "strip"
                expect "whitespace"
                pure (some keep)
              else pure none
            pure (XmlForm.parse document space,[value])
          else
            expect "as"
            let (target,ms) ← writtenObjectType fuel (expression fuel 0) true
            let indent ← if ← eat "no" then do
                expect "indent"
                pure (some false)
              else do
                let enabled ← eat "indent"
                pure (if enabled then some true else none)
            if ms.isEmpty then pure (.serialize document target.base indent,[value])
            else pure (.modifiedSerialize document target ms.length indent,value :: ms)
        | "xmlconcat" => do
          let values ← separated (expression fuel 0) fuel
          pure (.concat values.length,values)
        | "xmlforest" => do
          let fields ← separated (xmlField fuel) fuel
          pure (.forest (fields.map Prod.snd),fields.map Prod.fst)
        | "xmlelement" => do
          expect "name"
          let tag ← attributeName
          if !(← eat ",") then pure (.element tag [] 0,[]) else
            if ← eat "xmlattributes" then do
              expect "("
              let attrs ← separated (xmlField fuel) fuel
              expect ")"
              let rest ← if ← eat "," then separated (expression fuel 0) fuel else pure []
              pure (.element tag (attrs.map Prod.snd) rest.length,attrs.map Prod.fst ++ rest)
            else do
              let values ← separated (expression fuel 0) fuel
              pure (.element tag [] values.length,values)
        | "xmlpi" => do
          expect "name"
          let tag ← attributeName
          let arg ← if ← eat "," then some <$> expression fuel 0 else pure none
          pure (.pi tag arg.isSome,arg.toList)
        | _ => do
          let value ← expression fuel 0
          expect ","; expect "version"
          let version ← if ← eat "no" then do expect "value"; pure none
            else some <$> expression fuel 0
          let standalone ← if ← eat "," then do
              expect "standalone"
              if ← eat "yes" then pure XmlStandalone.yes else
                expect "no"
                if ← eat "value" then pure .noValue else pure .no
            else pure .omitted
          pure (.root version.isSome standalone,value :: version.toList)
      expect ")"
      return .pgScalar (.xml form) args

  private def substringBody : Nat → Parser Expr
    | 0 => fail "SUBSTRING input bound exceeded"
    | fuel + 1 => do
      let subject ← alternative (expression fuel 0) (expression fuel 5)
      if ← read then fail "SQL-standard SUBSTRING syntax is not supported by the SQLite profile"
      let (form, args) ← if ← eat "from" then do
        let start ← expression fuel 0
        if ← eat "for" then
          pure (SubstringForm.fromFor, [subject, start, ← expression fuel 0])
        else pure (.from, [subject, start])
        else if ← eat "for" then do
          let count ← expression fuel 0
          if ← eat "from" then
            pure (.forFrom, [subject, count, ← expression fuel 0])
          else pure (.forOnly, [subject, count])
        else do
          expect "similar"
          let pattern ← expression fuel 0
          expect "escape"
          pure (.similar, [subject, pattern, ← expression fuel 0])
      expect ")"
      return .substring form args

  private def windowBound (fuel : Nat) : Parser (FrameBound × List Expr) := do
    let unbounded : Bool := match (← get).tokens with
      | a :: b :: _ => a.kind.keyword == .word "unbounded" && (b.kind.keyword == .word "preceding" || b.kind.keyword == .word "following")
      | _ => false
    if unbounded then
      expect "unbounded"
      if ← eat "preceding" then return (.unboundedPreceding,[])
      expect "following"
      return (.unboundedFollowing,[])
    let currentRow : Bool := match (← get).tokens with
      | a :: b :: _ => a.kind.keyword == .word "current" && b.kind.keyword == .word "row"
      | _ => false
    if currentRow then
      expect "current"
      expect "row"
      return (.currentRow,[])
    let offset ← expression fuel 0
    if ← eat "preceding" then return (.preceding,[offset])
    expect "following"
    return (.following,[offset])

  private def windowFrame (fuel : Nat) : Parser (Option WindowFrame × List Expr) := do
    let mode ← match (← peek).kind.keyword with
      | .word "rows" => pure WindowMode.rows | .word "range" => pure .range
      | .word "groups" => pure .groups | _ => return (none,[])
    let _ ← pop
    let between ← eat "between"
    let (start,first) ← windowBound fuel
    let (last,second) ← if between then do
        expect "and"
        let (b,args) ← windowBound fuel
        pure (some b,args)
      else pure (none,[])
    let exclusion ← if ← eat "exclude" then
        match (← pop).kind.keyword with
        | .word "current" => do expect "row"; pure (some WindowExclusion.currentRow)
        | .word "group" => pure (some .group) | .word "ties" => pure (some .ties)
        | .word "no" => do expect "others"; pure (some .noOthers)
        | _ => fail "expected a window frame exclusion"
      else pure none
    let frame : WindowFrame := ⟨mode,start,last,exclusion⟩
    unless frame.legal do fail "illegal window frame endpoints"
    return (some frame,first ++ second)

  private def windowSpecification (fuel : Nat) : Parser (WindowSpecification × List Expr) := do
    expect "("
    let inherited ← if (← isAt ")") || (← isAt "partition") || (← isAt "order") ||
        (← isAt "range") || (← isAt "rows") || (← isAt "groups") then pure none else some <$> columnIdentifier
    let parts ← if ← eat "partition" then do expect "by"; separated (expression fuel 0) fuel else pure []
    let orders ← if ← eat "order" then do expect "by"; separated (orderItem fuel) fuel else pure []
    let (frame, bounds) ← windowFrame fuel
    expect ")"
    return (⟨inherited,parts.length,orders.map (fun o => ⟨o.direction,o.nullsFirst⟩),frame⟩,
      parts ++ orders.map (·.expr) ++ bounds)

  private def appliedWindow (fuel : Nat) (call : Expr) : Parser Expr := do
    expect "over"
    if ← isAt "(" then
      let (spec,args) ← windowSpecification fuel
      return .pgScalar (.appliedWindow (.inline spec)) (call :: args)
    return .pgScalar (.appliedWindow (.reference (← columnIdentifier))) [call]

  private def windowBody : Nat → List Name → Expr → Parser Expr
    | 0,_,_ => fail "window nesting bound exceeded"
    | fuel + 1,names,call => do
      expect "over"
      expect "("
      let column : Parser WindowColumn := do
        match ← qualifiedName fuel with
        | [name] => pure ⟨name, none, none⟩
        | [qualifier, name] => pure ⟨name, some qualifier, none⟩
        | [schema, qualifier, name] => pure ⟨name, some qualifier, some schema⟩
        | _ => fail "expected a window column reference"
      let partitionBy ← if ← eat "partition" then do
        expect "by"
        separated column fuel
        else pure []
      let orderBy ← if ← eat "order" then do
        expect "by"
        separated (do
          let key ← column
          let descending ← eat "desc"
          unless descending do let _ ← eat "asc"; pure ()
          let nullsFirst ← if ← eat "nulls" then do
            if ← eat "first" then pure (some true) else do expect "last"; pure (some false)
            else pure none
          pure (WindowSort.mk key descending nullsFirst)) fuel
        else pure []
      let (frame,offsets) ← windowFrame fuel
      expect ")"
      let qualified := names.length == 2 && names.head? == some "pg_catalog"
      unless names.length == 1 || qualified do fail "window function requires a registered namespace"
      let (underlying,filter) := match call with
        | .filteredAggregate aggregate predicate => (aggregate,[predicate])
        | _ => (call,[])
      let (fn,values) ← match underlying with
        | .aggregate f a d => pure (WindowFn.aggregate f d,[a])
        | .countAll => pure (.countStar,[])
        | .call _ args =>
          let n := names.getLastD ""
          if qualified && args.length == 1 then
            if let some f := aggregateFn n then pure (.aggregate f false,args) else fail "unknown window function"
          else
            unless args.isEmpty do fail "ranking functions require no arguments"
            match n with
            | "row_number" => pure (.rowNumber,[]) | "rank" => pure (.rank,[]) | "dense_rank" => pure (.denseRank,[])
            | "percent_rank" => pure (.percentRank,[]) | "cume_dist" => pure (.cumeDist,[]) | _ => fail "unknown window function"
        | _ => fail "expected a window function"
      let w := RowNumberWindow.mk partitionBy orderBy qualified
      if fn == .rowNumber && frame.isNone && filter.isEmpty then return .rowNumber w
      return .pgScalar (.windowed ⟨fn,!filter.isEmpty,w,frame⟩) (values ++ filter ++ offsets)

  private def namedAtom : Nat → Parser Expr
    | 0 => fail "qualified expression input bound exceeded"
    | fuel + 1 => do
      if !(← read) then
        let wholeRow := do
          let mut path := #[← columnIdentifier]
          for _ in [:fuel] do
            expect "."
            if ← eat "*" then return Expr.pgScalar (.recordStar path.toList) []
            path := path.push (← attributeName)
          fail "expected qualified star"
        if let some e ← alternative (some <$> wholeRow) (pure none) then return e
      let names ← qualifiedName fuel
      if ← eat "(" then
        let call ← callBody fuel names
        return ← callSuffix fuel names call true
      if !(← read) then
        if let .text v := (← peek).kind then
          if let [ns,n] := names then
            let _ ← pop
            return .cast (.literal (.text v)) ⟨.named (some ns) n,[]⟩
      namedColumn fuel names

  private def namedColumn : Nat → List Name → Parser Expr
    | 0, _ => fail "column reference input bound exceeded"
    | fuel + 1, names => do
      match names with
      | [name] => subscriptTail fuel (.column none name)
      | [qualifier, name] => subscriptTail fuel (.column (some qualifier) name)
      | [schema, qualifier, name] =>
          subscriptTail fuel (.column (some qualifier) name (some schema))
      | _ => fail "column references support at most schema, relation and column components"

  private def qualifiedName : Nat → Parser (List Name)
    | 0 => fail "qualified name input bound exceeded"
    | fuel + 1 => do
      let first ← peek
      -- PostgreSQL type_function_name admits TYPE_FUNC_NAME_KEYWORD as an
      -- unqualified function head. The same token is not a ColId and cannot
      -- become a bare column or the first component of a qualified path.
      let functionKeyword := !(← read) && match first.kind with
        | .word name => (SQLean.PostgresGrammar.Generated.keyword name.toLower).any
            (fun keyword => keyword.category == "TYPE_FUNC_NAME_KEYWORD")
        | _ => false
      -- Ordinary PostgreSQL name expressions accept ColId, or a type/function
      -- keyword heading a call. Reserved SQL forms have their own productions.
      if !(← read) && invalidQualifiedHead first && !functionKeyword then
        fail "reserved keyword cannot head a PostgreSQL name expression"
      let name ← if functionKeyword then attributeName else columnIdentifier
      let tail ← nameTail fuel
      if functionKeyword && (!tail.isEmpty || !(← isAt "(")) then
        fail "type/function keyword requires an unqualified function call"
      if !(← read) && !tail.isEmpty && invalidQualifiedHead first then
        fail "the first qualified-name component must be a column identifier"
      pure (name :: tail)

  private def caseBranches : Nat → Parser (List (Expr × Expr))
    | 0 => fail "CASE input bound exceeded"
    | fuel + 1 => do
      expect "when"
      let condition ← expression fuel 0
      expect "then"
      let value ← expression fuel 0
      if ← isAt "when" then return (condition, value) :: (← caseBranches fuel)
      pure [(condition, value)]

  private def quantifiedOpRight (fuel : Nat) (op : ExpressionOperator) (left : Expr) : Parser Expr := do
    let quant ← if ← eat "any" then pure ArrayQuantifier.any
      else if ← eat "some" then pure ArrayQuantifier.some
      else do expect "all"; pure ArrayQuantifier.all
    expect "("
    let scalar := do
      let e ← expression fuel 0
      expect ")"
      pure e
    let rhs ← if ← queryStart then
        alternative (do let q ← query fuel; expect ")"; pure (Expr.scalarQuery q)) scalar
      else scalar
    return .pgScalar (.quantifiedOperator op quant (rhs matches .scalarQuery _)) [left,rhs]

  /-- The final argument records a preceding non-associative comparison level.
  PostgreSQL IS predicates bind below ordinary comparisons; postfix null tests
  may repeat and restart comparison parsing. SQLite DISTINCT is left-associative
  at the shared equality/predicate precedence, as are its postfix null aliases. -/
  private def tailExpr (fuel minPrec : Nat) (left : Expr) (compared : Nat)
      (collateAllowed : Bool := true) : Parser Expr :=
    match fuel with
    | 0 => fail "expression input bound exceeded"
    | fuel + 1 => do
      prepareInfixOperator
      let sqlite ← read
      if minPrec <= 12 && (← eat "::") then
        let cast ← castTarget fuel left (expression fuel 0)
        return ← tailExpr (collateAllowed := collateAllowed) fuel minPrec cast compared
      let collatePrec := if sqlite then 9 else 10
      if minPrec <= collatePrec && (← isAt "collate") then
        -- A restricted b_expr ends before COLLATE. The enclosing grammar
        -- decides whether a collation clause can follow the expression.
        unless collateAllowed do return left
        expect "collate"
        let first ← columnIdentifier
        let rest ← nameTail fuel
        return ← tailExpr fuel minPrec (.collate left (first :: rest)) compared collateAllowed
      let atTimeZone := match (← get).tokens with
        | a :: t :: z :: _ => a.kind.keyword == .word "at" && t.kind.keyword == .word "time" && z.kind.keyword == .word "zone"
        | _ => false
      if !sqlite && minPrec ≤ 9 && atTimeZone then
        unless collateAllowed do fail "parenthesize AT TIME ZONE in a BETWEEN lower bound"
        expect "at"; expect "time"; expect "zone"
        let zone ← expression fuel 10 collateAllowed
        return ← tailExpr fuel minPrec (.pgScalar .atTimeZone [left,zone]) 0 collateAllowed
      -- Bind the left operand before reading ANY/SOME/ALL. A bare
      -- arithmetic symbol keeps its infix precedence, while OPERATOR(...)
      -- binds at the general operator level even when it wraps arithmetic.
      let quantPrec := match (← peek).kind with
        | .symbol "^" => 8
        | token => ((binInfo token).map Prod.snd).getD 5
      if !sqlite && collateAllowed && minPrec ≤ quantPrec then
        let state ← get
        -- The six bare comparison operators retain their existing typed
        -- quantified constructors. Other operators use the general rule.
        let quantOp ← alternative (do
          let wrapped ← wrappedOperator
          if !wrapped then
            let .symbol raw := (← peek).kind | fail "expected an operator"
            unless operatorToken raw && !["=", "<>", "!=", "<", ">", "<=", ">="].contains raw do
              fail "expected a general quantified operator"
          let op ← exprOperator fuel
          unless (← isAt "any") || (← isAt "some") || (← isAt "all") do fail "expected ANY, SOME or ALL"
          return some op) (pure none)
        if let some op := quantOp then
          let value ← quantifiedOpRight fuel op left
          return ← tailExpr fuel minPrec value 0 collateAllowed
        set state
      if !sqlite && minPrec ≤ 8 && (← isAt "^") then
        expect "^"
        let right ← expression fuel 9 collateAllowed
        return ← tailExpr fuel minPrec (.pgScalar .exponent [left,right]) 0 collateAllowed
      let isPredicate ← isAt "is"
      let postfixNull := (← isAt "isnull") || (← isAt "notnull")
      let nullPrec := if sqlite then 4 else 2
      let restrictedIs := !sqlite && !collateAllowed && (match (← get).tokens with
        | first :: second :: rest => first.kind.keyword == .word "is" &&
          ([.word "document",.word "distinct"].contains second.kind.keyword || (second.kind.keyword == .word "not" &&
            rest.head?.any (fun token => [.word "document",.word "distinct"].contains token.kind.keyword)))
        | _ => false)
      if minPrec <= nullPrec && ((collateAllowed && (isPredicate || postfixNull)) || restrictedIs) then
        if !sqlite && compared == 3 then fail "parenthesize chained IS comparisons"
        if postfixNull then
          let negated ← eat "notnull"
          unless negated do expect "isnull"
          return ← tailExpr (collateAllowed := collateAllowed) fuel minPrec (.isNull left negated) 0
        expect "is"
        let negated ← eat "not"
        if ← eat "distinct" then
          expect "from"
          let right ← expression fuel (nullPrec + 1) collateAllowed
          return ← tailExpr (collateAllowed := collateAllowed) fuel minPrec (.distinctFrom left right negated) (if sqlite then 0 else 3)
        if sqlite then
          -- SQLite IS is an equality-precedence binary operator. A higher
          -- precedence tail belongs to its right operand, even after NULL.
          -- Its documented DISTINCT aliases also preserve TRUE/FALSE handling.
          let right ← expression fuel 5 collateAllowed
          let result := match right with
            | .null => .isNull left negated
            | _ => .distinctFrom left right (!negated)
          return ← tailExpr (collateAllowed := collateAllowed) fuel minPrec result 0
        if ← eat "document" then
          return ← tailExpr fuel minPrec (.pgScalar (.document negated) [left]) 0 collateAllowed
        let normalForm := match (← peek).kind.keyword with
          | .word word => NormalForm.ofKeyword? word
          | _ => none
        if normalForm.isSome || (← isAt "normalized") then
          if normalForm.isSome then let _ ← pop
          expect "normalized"
          return ← tailExpr fuel minPrec (.pgScalar (.normalized normalForm negated) [left]) 0 collateAllowed
        if ← eat "json" then
          let kind : JsonTestKind := match (← peek).kind.keyword with
            | .word "value" => .value | .word "array" => .array
            | .word "object" => .object | .word "scalar" => .scalar | _ => .omitted
          if kind != .omitted then let _ ← pop
          let keys ← jsonKeysClause
          return ← tailExpr fuel minPrec (.pgScalar (.jsonTest kind keys negated) [left]) 0 collateAllowed
        if (← isAt "true") || (← isAt "false") || (← isAt "unknown") then
          let value := match (← pop).kind.keyword with
            | .word "true" => some true | .word "false" => some false | _ => none
          return ← tailExpr fuel minPrec (.pgScalar (.booleanTest value negated) [left]) 0 collateAllowed
        expect "null"
        return ← tailExpr (collateAllowed := collateAllowed) fuel minPrec (.isNull left negated) 0
      let notPredicate := match (← get).tokens with
        | first :: next :: _ =>
          first.kind.keyword == .word "not" &&
            match next.kind.keyword with
            | .word "in" | .word "between" | .word "like" | .word "ilike" | .word "similar" => true
            | _ => false
        | _ => false
      let similarTo := match (← get).tokens with
        | first :: second :: _ => first.kind.keyword == .word "similar" && second.kind.keyword == .word "to"
        | _ => false
      let predStart := (← isAt "in") || (← isAt "between") ||
        (← isAt "like") || (← isAt "ilike") || (!sqlite && similarTo) || notPredicate
      if collateAllowed && minPrec <= 4 && predStart then
        if !sqlite && compared == 5 then fail "parenthesize chained predicates"
        let negated ← eat "not"
        let enclosedPredicate ← isAt "in"
        let result ← if ← eat "in" then do
            expect "("
            let valueList : Parser Expr := do
              let values ← separated (expression fuel 0) fuel
              expect ")"
              pure (.inList left values)
            let result ← if ← queryStart then
              alternative (do
                let q ← query fuel
                expect ")"
                pure (.inQuery left q)) valueList
              else valueList
            pure (if negated then .unary .not result else result)
          else if ← eat "between" then do
            let symmetric ← if sqlite then pure false else eat "symmetric"
            unless symmetric || sqlite do let _ ← eat "asymmetric"; pure ()
            let lower ← expression fuel (if sqlite then 5 else 2) sqlite
            expect "and"
            let upper ← expression fuel 5 collateAllowed
            if symmetric then pure (.pgScalar (.symmetricBetween negated) [left,lower,upper])
            else pure (Expr.between left lower upper negated)
          else if !sqlite && (← eat "similar") then do
            expect "to"
            let pattern ← expression fuel 5 collateAllowed
            if ← eat "escape" then
              pure (.pgScalar (.similar true negated) [left,pattern,← expression fuel 5 collateAllowed])
            else pure (.pgScalar (.similar false negated) [left,pattern])
          else do
            let insensitive ← eat "ilike"
            unless insensitive do expect "like"
            if !sqlite && ((← isAt "any") || (← isAt "some") || (← isAt "all")) then
              let op := (if negated then "!" else "") ++ (if insensitive then "~~*" else "~~")
              quantifiedOpRight fuel ⟨[],op,false⟩ left
            else
              let pattern ← expression fuel 5 collateAllowed
              if !sqlite && (← isAt "escape") then
                expect "escape"
                pure (.pgScalar (.escapedLike insensitive negated) [left,pattern,← expression fuel 5 collateAllowed])
              else
                let result := Expr.pattern left pattern insensitive
                pure (if negated then .unary .not result else result)
        let enclosed := enclosedPredicate || (result matches .pgScalar (.quantifiedOperator ..) _)
        tailExpr (collateAllowed := collateAllowed) fuel minPrec result (if enclosed then 0 else 5)
      else
        let existenceOperator := match (← peek).kind with
          | .symbol "?" => some JsonExistenceOp.key
          | .symbol "?|" => some JsonExistenceOp.any
          | .symbol "?&" => some JsonExistenceOp.all
          | _ => none
        if let some op := existenceOperator then
          if minPrec > 5 then return left
          let _ ← pop
          let right ← expression fuel 6 collateAllowed
          return ← tailExpr (collateAllowed := collateAllowed) fuel minPrec (.jsonExistence op left right) 0
        if ← isAt "&&" then
          if minPrec > 5 then return left
          if ← read then fail "PostgreSQL overlap is not supported by the SQLite profile"
          let _ ← pop
          let right ← expression fuel 6 collateAllowed
          return ← tailExpr (collateAllowed := collateAllowed) fuel minPrec (.overlap left right) 0
        if (← isAt "@>") || (← isAt "<@") then
          if minPrec > 5 then return left
          if ← read then fail "PostgreSQL containment is not supported by the SQLite profile"
          let containedBy ← isAt "<@"
          let _ ← pop
          let right ← expression fuel 6 collateAllowed
          return ← tailExpr (collateAllowed := collateAllowed) fuel minPrec (.containment left right containedBy) 0
        let jsonOperator := match (← peek).kind with
          | .symbol "->" => some JsonAccessOp.field
          | .symbol "->>" => some JsonAccessOp.fieldText
          | .symbol "#>" => some JsonAccessOp.path
          | .symbol "#>>" => some JsonAccessOp.pathText
          | _ => none
        if let some op := jsonOperator then
          if minPrec > 5 then return left
          if ← read then fail "PostgreSQL JSON extraction is not supported by the SQLite profile"
          let _ ← pop
          let right ← expression fuel 6 collateAllowed
          return ← tailExpr (collateAllowed := collateAllowed) fuel minPrec (.jsonAccess op left right) 0
        let regexFlags := match (← peek).kind with
          | .symbol "~" => some (false, false)
          | .symbol "~*" => some (true, false)
          | .symbol "!~" => some (false, true)
          | .symbol "!~*" => some (true, true)
          | _ => none
        if let some (insensitive, negated) := regexFlags then
          if minPrec > 5 then return left
          if ← read then fail "PostgreSQL regular-expression operators are not supported by the SQLite profile"
          let _ ← pop
          let right ← expression fuel 6 collateAllowed
          return ← tailExpr (collateAllowed := collateAllowed) fuel minPrec (.regex left right insensitive negated) 0
        if ← isAt "||" then
          -- PostgreSQL places general operators below arithmetic, whereas
          -- SQLite concatenation binds more tightly than multiplication.
          let prec := if ← read then 8 else 5
          if prec < minPrec then return left
          let _ ← pop
          let right ← expression fuel (prec + 1) collateAllowed
          return ← tailExpr (collateAllowed := collateAllowed) fuel minPrec (.concat left right) 0
        match binInfo (← peek).kind with
        | some (op, ordinaryPrec) =>
          -- Native SQLite inequalities bind above equality/IS/DISTINCT;
          -- its equality, LIKE, BETWEEN and IN family shares one level.
          -- PostgreSQL keeps all six comparisons at the same level.
          let prec := if sqlite then (if [.lt, .le, .gt, .ge].contains op then 5 else ordinaryPrec)
            else if ordinaryPrec ≤ 4 then ordinaryPrec - 1 else ordinaryPrec
          if prec < minPrec then return left
          if !sqlite && ordinaryPrec == 4 && compared == 4 then fail "parenthesize chained comparisons"
          let _ ← pop
          if collateAllowed && ordinaryPrec == 4 && ((← isAt "any") || (← isAt "some") || (← isAt "all")) then
            if ← read then fail "quantified array comparisons are not supported by the SQLite profile"
            let comparison ← match op with
              | .eq => pure ComparisonOp.eq | .ne => pure ComparisonOp.ne
              | .lt => pure ComparisonOp.lt | .le => pure ComparisonOp.le
              | .gt => pure ComparisonOp.gt | .ge => pure ComparisonOp.ge
              | _ => fail "expected comparison operator"
            let quantifier ← if ← eat "any" then pure ArrayQuantifier.any
              else if ← eat "some" then pure ArrayQuantifier.some
              else do expect "all"; pure ArrayQuantifier.all
            expect "("
            let arrayExpression : Parser Expr := do
              let right ← expression fuel 0
              expect ")"
              -- Extra parentheses around a bare SELECT retain SubLink syntax;
              -- an explicit cast or other expression wrapper selects the array form.
              pure (match right with
                | .scalarQuery child => .quantifiedQuery comparison quantifier left child
                | _ => .quantifiedComparison comparison quantifier left right)
            let result ← if ← queryStart then
              alternative (do
                let child ← query fuel
                expect ")"
                pure (.quantifiedQuery comparison quantifier left child)) arrayExpression
              else arrayExpression
            return ← tailExpr (collateAllowed := collateAllowed) fuel minPrec result 0
          let right ← expression fuel (prec + 1) collateAllowed
          tailExpr (collateAllowed := collateAllowed) fuel minPrec (.binary op left right) (if ordinaryPrec == 4 then 4 else 0)
        | none =>
          if sqlite || minPrec > 5 then return left
          unless (← wrappedOperator) || (match (← peek).kind with
            | .symbol s => genericOperator s | _ => false) do return left
          let op ← exprOperator fuel
          let right ← expression fuel 6 collateAllowed
          tailExpr (collateAllowed := collateAllowed) fuel minPrec (.pgScalar (.operatorCall op false) [left,right]) 0

  private def selectItem : Nat → Parser SelectItem
    | 0 => fail "projection nesting bound exceeded"
    | fuel + 1 => do
      if ← eat "*" then return .all none
      alternative (do
        let head ← peek
        let first ← identifier
        expect "."
        if !(← read) && invalidQualifiedHead head then
          fail "the first qualified-name component must be a column identifier"
        let item ← if ← eat "*" then pure (SelectItem.all (some first)) else do
          let second ← attributeName
          expect "."; expect "*"
          pure (.all (some second) (some first))
        let boundary := match (← peek).kind.keyword with
          | .eof => true
          | .symbol s => [",",")",";"].contains s
          | .word w => ["into","from","where","group","having","window","union","except","intersect",
              "order","limit","offset","fetch","for","on","returning"].contains w
          | _ => false
        unless boundary do fail "expression continues after qualified star"
        pure item) (do
        let value ← expression fuel 0
        let alias ← alias? true
        return .expression value alias)

  private def xmlTableCExpr (fuel : Nat) : Parser Expr := do
    let token := (← peek).kind.keyword
    if token == .word "not" || ["+", "-", "@", "~", "|/", "||/"].any (fun s => token == .symbol s) then
      fail "Parenthesize an operator expression in XMLTABLE PASSING"
    atom fuel false

  private def xmlTableOptions : Nat → Parser (List XmlColumnOption × List Expr)
    | 0 => fail "XMLTABLE option nesting bound exceeded"
    | fuel + 1 => do
      let (opt,values) ← match (← peek).kind.keyword with
        | .word "path" | .quoted "path" => do
          let _ ← pop
          pure (XmlColumnOption.path,[← expression fuel 2 false])
        | .word "default" | .quoted "default" => do
          let _ ← pop
          pure (.defaultValue,[← expression fuel 2 false])
        | .word "not" => do
          expect "not"
          expect "null"
          pure (.notNull,[])
        | .word "null" => do
          expect "null"
          pure (.nullAllowed,[])
        | _ => return ([],[])
      let (options,args) ← xmlTableOptions fuel
      if options.contains opt || ((opt == .nullAllowed || opt == .notNull) &&
          (options.contains .nullAllowed || options.contains .notNull)) then fail "Redundant XMLTABLE column option"
      return (opt :: options,values ++ args)

  private def xmlTableColumn (fuel : Nat) : Parser (XmlTableColumn × List Expr) := do
    let name ← columnIdentifier
    if ← eat "for" then
      expect "ordinality"
      return (.ordinality name,[])
    let (column,modifiers) ← alternative (do
      let t ← dataType fuel
      return (XmlTableColumn.value name t,[])) (do
        let (t,ms) ← writtenObjectType fuel (expression fuel 0)
        return (XmlTableColumn.modified name t ms.length, ms))
    let (opts,values) ← xmlTableOptions fuel
    return (column opts,modifiers ++ values)

  private def xmlTableNamespace (fuel : Nat) : Parser (Option Name × Expr) := do
    if ← eat "default" then return (none, ← expression fuel 2 false)
    let value ← expression fuel 2 false
    expect "as"
    return (some (← attributeName),value)

  private def xmlPassing : Parser (Option XmlPassing) := do
    unless ← eat "by" do return none
    if ← eat "ref" then return some .byRef
    expect "value"
    return some .byValue

  private def xmlTableBody (fuel : Nat) (lateral : Bool) : Parser From := do
    expect "("
    let namespaces ← if ← eat "xmlnamespaces" then do
        expect "("
        let ns ← separated (xmlTableNamespace fuel) fuel
        expect ")"
        expect ","
        pure ns
      else pure []
    let xpath ← xmlTableCExpr fuel
    expect "passing"
    let beforeDoc ← xmlPassing
    let doc ← xmlTableCExpr fuel
    let afterDoc ← xmlPassing
    expect "columns"
    let columns ← separated (xmlTableColumn fuel) fuel
    expect ")"
    let alias ← alias?
    let aliases ← if alias.isSome then optionalNames fuel else pure []
    return .xmlTable ⟨namespaces.map Prod.fst,beforeDoc,afterDoc,columns.map Prod.fst⟩
      (namespaces.map Prod.snd ++ [xpath,doc] ++ columns.flatMap Prod.snd) alias aliases lateral

  private def resultColumn (fuel : Nat) : Parser (FunctionResultColumn × List Expr) := do
    let n ← columnIdentifier
    let (t,ms) ← writtenObjectType fuel (expression fuel 0)
    let collation ← if ← eat "collate" then some <$> qualifiedName fuel else pure none
    return (⟨n,t,collation,ms.length⟩,ms)

  private def functionTail (fuel : Nat) (lateral rowsFrom : Bool) (calls : List Expr)
      (descriptors : List (List FunctionResultColumn)) : Parser From := do
    -- Leave WITH [NO] DATA to the enclosing CTAS or materialized view.
    let ordinality ← if (← get).tokens[0]?.any (·.kind.keyword == .word "with") &&
        (← get).tokens[1]?.any (·.kind.keyword == .word "ordinality") then do
      expect "with"; expect "ordinality"; pure true
      else pure false
    let noAlias := (← get).tokens[0]?.any (·.kind.keyword == .word "as") &&
      (← get).tokens[1]?.any (·.kind == .symbol "(")
    let alias ← if noAlias then do expect "as"; pure none else alias?
    let (names,columns) ← if (noAlias || alias.isSome) && (← eat "(") then
      alternative (do let cs ← separated (resultColumn fuel) fuel; expect ")"; pure ([],cs))
        (do if noAlias then fail "AS without an alias requires result column types"
            let ns ← separated columnIdentifier fuel; expect ")"; pure (ns,[]))
      else pure ([],[])
    if !rowsFrom && columns.isEmpty then
      let [call] := calls | fail "expected one function"
      return .rangeFunction call alias names lateral ordinality
    return .functionTable ⟨rowsFrom,lateral,ordinality,alias,names,descriptors,columns.map Prod.fst⟩
      (calls ++ columns.flatMap Prod.snd)

  private def fromAtom : Nat → Parser From
    | 0 => fail "FROM nesting bound exceeded"
    | fuel + 1 => do
      let lateral ← eat "lateral"
      let only ← if ← read then pure false else eat "only"
      if !(← read) && (match (← get).tokens with
          | a :: b :: _ => a.kind.keyword == .word "rows" && b.kind.keyword == .word "from"
          | _ => false) then
        expect "rows"; expect "from"; expect "("
        let members ← separated (do
          let call ← if sqlFunctionHead (← get).tokens then atom fuel else do
            let path ← qualifiedName fuel
            expect "("
            callBody fuel path
          let cols ← if ← eat "as" then do
            expect "("; let cs ← separated (resultColumn fuel) fuel; expect ")"; pure cs
            else pure []
          return (call :: cols.flatMap Prod.snd,cols.map Prod.fst)) fuel
        expect ")"
        return ← functionTail fuel lateral true (members.flatMap Prod.fst) (members.map Prod.snd)
      if !(← read) && (match (← get).tokens with
          | a :: b :: _ => a.kind.keyword == .word "xmltable" && b.kind == .symbol "("
          | _ => false) then
        expect "xmltable"
        return ← xmlTableBody fuel lateral
      let groupedSource ← if only then pure false else eat "("
      if groupedSource then
        let grouped : Parser From := do
          if lateral then fail "LATERAL requires a subquery"
          let source ← if ← read then fromExpr fuel else do
            let joined ← joinTail fuel (← fromAtom fuel)
            unless joined matches .join .. | .decorated (.join ..) (.usingAlias _) [] do fail "parenthesized FROM source requires a joined table"
            pure joined
          expect ")"
          if let some alias ← alias? then return .decorated source (.alias alias (← optionalNames fuel)) []
          pure source
        if ← queryStart then
          return ← alternative (do
            let q ← query fuel
            expect ")"
            match ← alias? with
            | none => pure (.derivedAnonymous q lateral)
            | some alias =>
              let columns ← optionalNames fuel
              pure (.derived q alias columns lateral)) grouped
        return ← grouped
      let enclosedOnly ← if only then eat "(" else pure false
      if !(← read) && !only && sqlFunctionHead (← get).tokens then
        let value ← atom fuel
        return ← functionTail fuel lateral false [value] [[]]
      let parts ← alternative (qualifiedName fuel) (do pure ((← columnIdentifier) :: (← nameTail fuel)))
      if enclosedOnly then expect ")"
      if ← eat "(" then
        if ← read then fail "table functions require the PostgreSQL parser"
        let call ← callBody fuel parts
        return ← functionTail fuel lateral false [call] [[]]
      if lateral then fail "LATERAL requires a derived table or function"
      let (name, schema, database) ← match parts with
        | [name] => pure (name, none, none)
        | [schema, name] => pure (name, some schema, none)
        | [db, schema, name] => do
          if ← read then fail "SQLite table names have at most two components"
          pure (name, some schema, some db)
        | _ => fail "relations support at most database, schema and relation components"
      let star ← if ← read then pure false else eat "*"
      let alias ← if ← isAt "tablesample" then pure none else alias?
      let columns ← if alias.isSome then optionalNames fuel else pure []
      let root := From.table name (if only || star then none else alias) (if only || star then [] else columns) schema
      let root := (database.map fun db => From.decorated root (.database db) []).getD root
      let rel := if only || star then From.decorated root (.inheritance only) [] else root
      let rel := if only || star then (alias.map fun n => From.decorated rel (.alias n columns) []).getD rel else rel
      if ← eat "tablesample" then
        let method ← (do pure ((← columnIdentifier) :: (← nameTail fuel)))
        expect "("; let args ← separated (expression fuel 0) fuel; expect ")"
        let rep ← eat "repeatable"
        let args ← if rep then do expect "("; let e ← expression fuel 0; expect ")"; pure (args ++ [e]) else pure args
        return .decorated rel (.sample method rep) args
      pure rel

  private def fromExpr : Nat → Parser From
    | 0 => fail "FROM nesting bound exceeded"
    | fuel + 1 => do
      let first ← fromAtom fuel
      if ← read then sqliteSourceTail fuel first
      else
        let first ← joinTail fuel first
        commaTail fuel first

  /-- SQLite evaluates comma joins and explicit JOINs at the same precedence,
  from left to right. Parenthesized sources still preserve explicit grouping. -/
  private def sqliteSourceTail : Nat → From → Parser From
    | 0, _ => fail "FROM input bound exceeded"
    | fuel + 1, left => do
      if ← eat "," then
        let right ← fromAtom fuel
        return ← sqliteSourceTail fuel (.join .cross left right .none)
      let naturalJoin ← eat "natural"
      let kind ← parseJoinKind
      match kind with
      | none => if naturalJoin then fail "expected JOIN after NATURAL" else pure left
      | some kind =>
        if naturalJoin && kind == .cross then fail "NATURAL CROSS JOIN is invalid"
        let right ← fromAtom fuel
        let condition ← if naturalJoin then pure JoinCondition.natural else if kind == .cross then pure .none else do
          if ← eat "on" then pure (.on (← expression fuel 0))
          else if ← eat "using" then pure (.using (← names fuel))
          else fail "JOIN requires ON or USING"
        sqliteSourceTail fuel (.join kind left right condition)

  private def commaTail : Nat → From → Parser From
    | 0, _ => fail "FROM input bound exceeded"
    | fuel + 1, left => do
      if ← eat "," then
        let right ← fromAtom fuel
        let right ← joinTail fuel right
        commaTail fuel (.join .cross left right .comma)
      else pure left

  private def joinTail : Nat → From → Parser From
    | 0, _ => fail "JOIN input bound exceeded"
    | fuel + 1, left => do
      let naturalJoin ← eat "natural"
      let kind ← parseJoinKind
      match kind with
      | none => if naturalJoin then fail "expected JOIN after NATURAL" else pure left
      | some kind =>
        if naturalJoin && kind == .cross then fail "NATURAL CROSS JOIN is invalid"
        let right ← fromAtom fuel
        let right ← if naturalJoin || kind == .cross then pure right else joinTail fuel right
        let condition ← if naturalJoin then pure JoinCondition.natural else if kind == .cross then pure .none else do
          if ← eat "on" then pure (.on (← expression fuel 0))
          else if ← eat "using" then pure (.using (← names fuel))
          else fail "JOIN requires ON or USING"
        let joined := From.join kind left right condition
        let source ← if condition matches .using _ then do
          if ← eat "as" then pure (From.decorated joined (.usingAlias (← columnIdentifier)) []) else pure joined
          else pure joined
        joinTail fuel source

  private def groupingOperand (fuel : Nat) : Parser Expr := do
    let tuple := do
      expect "("
      let xs ← separated (expression fuel 0) fuel
      expect ")"
      unless xs.length > 1 do fail "expected grouped expression list"
      let boundary := match (← peek).kind.keyword with
        | .eof => true
        | .symbol s => [",",")",";"].contains s
        | .word k => ["having","window","order","limit","offset","fetch","for","union","except","intersect"].contains k
        | _ => false
      unless boundary do fail "ordinary grouped expression"
      return Expr.pgScalar (.grouping .tuple xs.length) xs
    alternative tuple (expression fuel 0)

  private def groupingItem : Nat → Parser Expr
    | 0 => fail "grouping-set input bound exceeded"
    | fuel+1 => do
      let pair := ((← get).tokens.take 2).map (·.kind.keyword)
      if pair == [.symbol "(",.symbol ")"] then
        expect "("; expect ")"
        return .pgScalar (.grouping .empty 0) []
      if pair == [.word "grouping",.word "sets"] then
        expect "grouping"; expect "sets"; expect "("
        let xs ← separated (groupingItem fuel) fuel
        expect ")"
        return .pgScalar (.grouping .sets xs.length) xs
      if pair == [.word "cube",.symbol "("] || pair == [.word "rollup",.symbol "("] then
        let cube ← eat "cube"
        unless cube do expect "rollup"
        expect "("
        let xs ← separated (groupingOperand fuel) fuel
        expect ")"
        return .pgScalar (.grouping (if cube then .cube else .rollup) xs.length) xs
      groupingOperand fuel

  private def selectCore : Nat → Parser Query
    | 0 => fail "SELECT nesting bound exceeded"
    | fuel + 1 => do
      expect "select"
      let distinct ← eat "distinct"
      let distinctOn ← if distinct then do
        if ← eat "on" then do
          expect "("
          let keys ← separated (expression fuel 0) fuel
          expect ")"
          pure keys
        else pure []
        else pure []
      unless distinct do let _ ← eat "all"; pure ()
      let isConflictBoundary := match (← get).tokens with
        | a :: b :: _ => a.kind.keyword == .word "on" && b.kind.keyword == .word "conflict"
        | _ => false
      let items ← if !(← read) && !distinct && isConflictBoundary then pure [] else if distinct || (← read) then separated (selectItem fuel) fuel
        else alternative (separated (selectItem fuel) fuel) (pure [])
      let source ← if ← eat "from" then pure (some (← fromExpr fuel)) else pure none
      let whereClause ← if ← eat "where" then pure (some (← expression fuel 0)) else pure none
      let groupBy ← if ← eat "group" then do
        expect "by"
        if ← read then separated (expression fuel 0) fuel else
          let style ← if ← eat "all" then pure (some GroupingForm.all) else if ← eat "distinct" then pure (some .distinct) else pure none
          let xs ← separated (groupingItem fuel) fuel
          pure ((style.map (fun k => [Expr.pgScalar (.grouping k xs.length) xs])).getD xs)
        else pure []
      let having ← if ← eat "having" then pure (some (← expression fuel 0)) else pure none
      let select : Select := {
        items := items, source := source, whereClause := whereClause,
        groupBy := groupBy, having := having, distinct := (distinct && distinctOn.isEmpty),
        distinctOn := distinctOn}
      if !(← read) && (← eat "window") then
        let defs ← separated (do
          let name ← columnIdentifier
          expect "as"
          let (spec,args) ← windowSpecification fuel
          return (NamedWindow.mk name spec,args)) fuel
        return {body := .namedWindows select (defs.map Prod.fst) (defs.flatMap Prod.snd)}
      pure {body := .select select}

  private def queryAtom : Nat → Parser Query
    | 0 => fail "query nesting bound exceeded"
    | fuel + 1 => do
      if ← eat "(" then
        let q ← query fuel
        expect ")"
        pure q
      else if ← eat "values" then
        let row := do
          expect "("
          let cells ← separated (expression fuel 0) fuel
          expect ")"
          pure cells
        let rows ← separated row fuel
        pure {body := .values rows}
      else if ← eat "table" then
        if ← read then fail "SQLite does not support TABLE query primaries"
        let only ← eat "only"
        let parens ← if only then eat "(" else pure false
        let (schema, name) ← relationName
        let table ← if ← eat "." then do
          let some db := schema | fail "missing schema in three-part relation name"
          let n ← attributeName
          pure (From.decorated (.table n none [] (some name)) (.database db) [])
        else pure (From.table name none [] schema)
        if parens then expect ")"
        -- TABLE and TABLE t * include descendants. ONLY suppresses inheritance.
        unless only do discard (eat "*")
        let source := if only then From.decorated table (.inheritance true) [] else table
        pure {body := .select {items := [.all none], source := some source}}
      else selectCore fuel

  private def intersectTail : Nat → Query → Parser Query
    | 0, _ => fail "set operation input bound exceeded"
    | fuel + 1, left => do
      if ← eat "intersect" then
        let all ← eat "all"
        unless all do let _ ← eat "distinct"; pure ()
        let right ← queryAtom fuel
        intersectTail fuel {body := .set .intersect all left right}
      else pure left

  private def unionTail : Nat → Query → Parser Query
    | 0, _ => fail "set operation input bound exceeded"
    | fuel + 1, left => do
      let op ← if ← eat "union" then pure (some SetOp.union)
        else if ← eat "except" then pure (some .except) else pure none
      match op with
      | none => pure left
      | some op =>
        let all ← eat "all"
        unless all do let _ ← eat "distinct"; pure ()
        let right ← queryAtom fuel
        let right ← intersectTail fuel right
        unionTail fuel {body := .set op all left right}

  /-- SQLite compound operators have equal precedence and associate leftward. -/
  private def sqliteSetTail : Nat → Query → Parser Query
    | 0, _ => fail "set operation input bound exceeded"
    | fuel + 1, left => do
      let op ← if ← eat "union" then pure (some SetOp.union)
        else if ← eat "intersect" then pure (some .intersect)
        else if ← eat "except" then pure (some .except) else pure none
      match op with
      | none => pure left
      | some op =>
        let all ← eat "all"
        if all && op != .union then fail "SQLite supports ALL only with UNION"
        let right ← selectCore fuel
        sqliteSetTail fuel {body := .set op all left right}

  private def orderItem : Nat → Parser OrderBy
    | 0 => fail "ORDER BY nesting bound exceeded"
    | fuel + 1 => do
      let expr ← expression fuel 0
      let direction ← if !(← read) && (← eat "using") then
          SortDirection.usingOperator <$> exprOperator fuel
        else do
          let descending ← eat "desc"
          unless descending do let _ ← eat "asc"; pure ()
          pure (.basic descending)
      let nullsFirst ← if ← eat "nulls" then do
        if ← eat "first" then pure (some true) else do expect "last"; pure (some false)
        else pure none
      pure {expr, direction, nullsFirst}

  private def cycleConstant (fuel : Nat) : Parser CycleConstant := do
    let tok ← peek
    if tok.kind == .symbol "(" || tok.kind.keyword == .word "cast" then fail "expected a CYCLE constant"
    -- A bad typmod is an input error. Keep it inside the CYCLE AST so
    -- first-error ordering can be checked against the other constant.
    let constant ← match tok.kind with
      | .word w =>
        if ["char","character","varchar","nchar","bit","varbit","numeric","decimal"].contains w.toLower
        then typedString fuel true else atom fuel
      | _ => atom fuel
    match constant with
    | .literal v => return .literal v
    | .null => return .null
    | .decimal lexeme => return .decimal lexeme
    | .pgScalar (.bitLiteral hex digits) [] => return .bitString hex digits
    | .cast (.literal (.text v)) t => return .typed t v
    | _ => fail "expected a CYCLE constant"

  private def cte : Nat → Parser CTE
    | 0 => fail "CTE nesting bound exceeded"
    | fuel + 1 => do
      let name ← identifier
      let columns ← optionalNames fuel
      expect "as"
      let materialized ← if ← eat "not" then do expect "materialized"; pure (some false)
        else do if ← eat "materialized" then pure (some true) else pure none
      expect "("
      let q ← query fuel
      expect ")"
      let search ← if ← eat "search" then do
        let depth ← eat "depth"
        unless depth do expect "breadth"
        expect "first"; expect "by"
        let keys ← separated columnIdentifier fuel
        expect "set"; pure (some (CTESearch.mk depth keys (← columnIdentifier)))
        else pure none
      let cycle ← if ← eat "cycle" then do
        let keys ← separated columnIdentifier fuel
        expect "set"; let mark ← columnIdentifier
        let values ← if ← eat "to" then do
          let a ← cycleConstant fuel; expect "default"; pure (some (a,← cycleConstant fuel))
          else pure none
        expect "using"; pure (some (CTECycle.mk keys mark values (← columnIdentifier)))
        else pure none
      if (← read) && (search.isSome || cycle.isSome) then fail "SEARCH and CYCLE require PostgreSQL"
      pure {name, columns, query := q, options := ⟨materialized,search,cycle⟩}

  private def lockingClauses (allowReadOnly := true) : Nat → Parser (List LockingClause)
    | 0 => fail "locking clause bound exceeded"
    | fuel + 1 => do
      if !(← eat "for") then return []
      if ← read then fail "SQLite does not support row-locking clauses"
      if allowReadOnly && (← eat "read") then
        expect "only"
        return []
      let strength ←
        if ← eat "update" then pure LockStrength.update
        else if ← eat "no" then do expect "key"; expect "update"; pure .noKeyUpdate
        else if ← eat "share" then pure .share
        else do expect "key"; expect "share"; pure .keyShare
      let targets ← if ← eat "of" then separated identifier fuel else pure []
      let waitPolicy ←
        if ← eat "nowait" then pure LockWaitPolicy.nowait
        else if ← eat "skip" then do expect "locked"; pure .skipLocked
        else pure .block
      let rest ← lockingClauses (allowReadOnly := false) fuel
      pure (⟨strength, targets, waitPolicy⟩ :: rest)

  private def fetchCount (fuel : Nat) : Parser Expr := do
    let kind := (← peek).kind
    if kind == .symbol "+" || kind == .symbol "-" then
      unless (← get).tokens[1]?.any (fun t => t.kind matches .number _) do fail "an unparenthesized sign requires a numeric literal"
    if kind == .word "not" then fail "parenthesize the row count expression"
    atom fuel

  private def fetchValue (fuel : Nat) : Parser (Expr × Bool) := do
    unless ← eat "first" do expect "next"
    let count ← if (← isAt "row") || (← isAt "rows") then pure (.literal (.int 1)) else fetchCount fuel
    unless ← eat "row" do expect "rows"
    if ← eat "only" then return (count,false)
    expect "with"; expect "ties"
    return (count,true)

  private def offsetValue (fuel : Nat) : Parser Expr := do
    let start ← get
    let e ← expression fuel 0
    if !(← read) && ((← isAt "row") || (← isAt "rows")) then
      set start
      let count ← fetchCount fuel
      unless ← eat "row" do expect "rows"
      return count
    return e

  private def pagination (fuel : Nat) : Parser (Option Expr × Option Expr × Bool × Bool) := do
    let sqlite ← read
    -- PostgreSQL's select_limit_value lowers ALL to a present NULL constant.
    let limitValue : Parser Expr := do
      if !sqlite && (← isAt "all") then
        let _ ← pop
        return .null
      expression fuel 0
    if ← eat "limit" then
      let first ← limitValue
      let (limit, commaOffset) ← if sqlite && (← eat ",") then
        -- Comma LIMIT remains literal-only so rendering never reorders bindings.
        match first with
        | .literal (.int _) => pure (some (.literal (.int (← natural))), some first)
        | _ => fail "SQLite comma LIMIT requires natural-number literals; use LIMIT expression OFFSET expression"
        else pure (some first, none)
      let offset ← if ← eat "offset" then do
        if commaOffset.isSome then fail "OFFSET cannot follow comma LIMIT"
        pure (some (← offsetValue fuel))
        else pure commaOffset
      return (limit, offset, false, false)
    else if ← eat "offset" then
      if sqlite then fail "SQLite OFFSET requires LIMIT first"
      let offset ← offsetValue fuel
      if ← eat "fetch" then
        let (count,ties) ← fetchValue fuel
        return (some count,some offset,true,ties)
      let limit ← if ← eat "limit" then pure (some (← limitValue)) else pure none
      return (limit, some offset, limit.isSome, false)
    else if !sqlite && (← eat "fetch") then
      let (count,ties) ← fetchValue fuel
      let offset ← if ← eat "offset" then do
        pure (some (← offsetValue fuel))
        else pure none
      return (some count,offset,false,ties)
    else return (none, none, false, false)

  private def query : Nat → Parser Query
    | 0 => fail "query nesting bound exceeded"
    | fuel + 1 => do
      let withClause ← eat "with"
      let recursive ← if withClause then eat "recursive" else pure false
      let ctes ← if withClause then separated (cte fuel) fuel else pure []
      let q ← queryAtom fuel
      let sqlite ← read
      let q ← if sqlite then sqliteSetTail fuel q else do
        let q ← intersectTail fuel q
        unionTail fuel q
      let inheritedSlot := (q.limit.isSome || q.offset.isSome) && (← get).paginationHasSlot
      let beforeOrder := (← get).anonymousCount
      let orderBy ← if ← eat "order" then do expect "by"; separated (orderItem fuel) fuel else pure []
      let beforePagination := (← get).anonymousCount
      if inheritedSlot && beforeOrder != beforePagination then
        fail "use numbered parameters for ORDER BY outside a parameterized LIMIT or OFFSET"
      let hasLeadingLocks ← isAt "for"
      let leadingLocks ← lockingClauses true fuel
      let (limit, offset, offsetFirst, ties) ← pagination fuel
      modify fun st => {st with paginationHasSlot := inheritedSlot || st.anonymousCount != beforePagination}
      let trailingLocks ← if hasLeadingLocks then pure [] else lockingClauses true fuel
      let locking := leadingLocks ++ trailingLocks
      -- Parentheses keep the same SelectStmt. insertSelectOptions appends
      -- successive locking lists and admits at most one of each other clause.
      let outerModifiers := !orderBy.isEmpty || limit.isSome || offset.isSome || !locking.isEmpty
      let innerModifiers := !q.orderBy.isEmpty || q.limit.isSome || q.offset.isSome || !q.locking.isEmpty
      if sqlite && outerModifiers && innerModifiers then fail "nested query modifiers require a derived table"
      if !ctes.isEmpty && !q.ctes.isEmpty then fail "multiple WITH clauses"
      if !orderBy.isEmpty && !q.orderBy.isEmpty then fail "multiple ORDER BY clauses"
      if offset.isSome && q.offset.isSome then fail "multiple OFFSET clauses"
      if limit.isSome && q.limit.isSome then fail "multiple LIMIT clauses"
      if let .fetchWithTies _ := q.body then
        if !orderBy.isEmpty || offset.isSome || limit.isSome then fail "conflicting clauses after FETCH WITH TIES"
      let result := {q with
        ctes := ctes ++ q.ctes, recursive := recursive || q.recursive,
        orderBy := if orderBy.isEmpty then q.orderBy else orderBy,
        limit := limit.or q.limit, offset := offset.or q.offset,
        locking := q.locking ++ locking,
        offsetFirst := if limit.isSome then offsetFirst || q.offset.isSome else q.offsetFirst}
      if ties then
        if result.orderBy.isEmpty then fail "WITH TIES requires ORDER BY"
        if result.locking.any (·.waitPolicy == .skipLocked) then fail "WITH TIES cannot accompany SKIP LOCKED"
        return {body := .fetchWithTies result}
      return result
end

private def assignment (fuel : Nat) : Parser Assignment := do
  let column ← identifier
  expect "="
  let value ← expression fuel 0
  pure {column, value}
private def returningItems (fuel : Nat) : Parser (List SelectItem) := do
  if ← eat "returning" then separated (selectItem fuel) fuel else pure []
private def identityOverride : Parser (Option IdentityOverride) := do
  unless ← eat "overriding" do return none
  if ← read then fail "OVERRIDING requires PostgreSQL"
  let kind ← if ← eat "user" then pure IdentityOverride.user else do
    expect "system"
    pure IdentityOverride.system
  expect "value"
  return some kind

/-- transformInsertStmt treats a plain VALUES list as write slots. Adding
query clauses sends it through ordinary SELECT expression analysis. -/
private def insertQuerySource (q : Query) : InsertSource := Id.run do
  if let .values rows := q.body then
    if q.ctes.isEmpty && q.orderBy.isEmpty && q.limit.isNone && q.offset.isNone && q.locking.isEmpty then
      if rows.any (fun row => row.any (· matches .setToDefault)) then
        return .valuesWithDefaults (rows.map (List.map fun e => if e matches .setToDefault then none else some e))
      return .values rows
  return .query q

private def insertStatement (fuel : Nat) : Parser Statement := do
  expect "into"
  let (schema, table) ← relationName
  let alias ← if ← eat "as" then pure (some (← identifier)) else pure none
  let columns ← alternative (optionalNames fuel) (pure [])
  let overriding ← identityOverride
  let source ← if ← eat "default" then do
    if !columns.isEmpty || overriding.isSome then fail "DEFAULT VALUES follows the INSERT target directly"
    expect "values"
    pure .defaultValues
    else pure (insertQuerySource (← query fuel))
  let onConflict ← if ← eat "on" then do
    expect "conflict"
    let target ← if ← isAt "(" then pure (some (ConflictTarget.columns (← names fuel)))
      else if ← eat "on" then do expect "constraint"; pure (some (.constraint (← identifier)))
      else pure none
    let inferencePredicate ← if (target matches some (.columns _)) && (← eat "where") then
      some <$> expression fuel 0 else pure none
    expect "do"
    let action ← if ← eat "nothing" then pure ConflictAction.nothing else do
      if target.isNone then fail "ON CONFLICT DO UPDATE requires a conflict target"
      expect "update"
      expect "set"
      let assignments ← separated (assignment fuel) fuel
      let whereClause ← if ← eat "where" then pure (some (← expression fuel 0)) else pure none
      pure (.update assignments whereClause)
    pure (some {target, action, inferencePredicate})
    else pure none
  let returning ← returningItems fuel
  pure (.insert {table, schema, alias, columns, source, onConflict, returning, overriding})
private def updateAfterTarget (fuel : Nat) (schema : Option Name) (table : Name) : Parser Statement := do
  let alias ← alias?
  expect "set"
  let assignments ← separated (assignment fuel) fuel
  let fromSource ← if ← eat "from" then do
    if ← read then fail "Joined mutation sources require the PostgreSQL contract"
    pure (some (← fromExpr fuel))
    else pure none
  let whereClause ← if ← eat "where" then pure (some (← expression fuel 0)) else pure none
  let returning ← returningItems fuel
  pure (.update {table, schema, alias, assignments, whereClause, returning, fromSource})
private def updateStatement (fuel : Nat) : Parser Statement := do
  let (schema,table) ← relationName
  updateAfterTarget fuel schema table

private def deleteAfterTarget (fuel : Nat) (schema : Option Name) (table : Name) : Parser Statement := do
  let alias ← alias?
  let usingSource ← if ← eat "using" then do
    if ← read then fail "Joined mutation sources require the PostgreSQL contract"
    pure (some (← fromExpr fuel))
    else pure none
  let whereClause ← if ← eat "where" then pure (some (← expression fuel 0)) else pure none
  let returning ← returningItems fuel
  pure (.delete {table, schema, alias, whereClause, returning, usingSource})

private def deleteStatement (fuel : Nat) : Parser Statement := do
  expect "from"
  let (schema,table) ← relationName
  deleteAfterTarget fuel schema table

private def columnConstraints : Nat → Column → Parser Column
  | 0, _ => fail "column definition input bound exceeded"
  | fuel + 1, column => do
    if !(← read) then
      -- The compact column renderer emits nullability, default, primary key,
      -- then unique. Keep a later lower-ranked constraint in the written tail.
      let higher := column.primaryKey || column.unique
      let token := (← peek).kind.keyword
      -- PostgreSQL also preserves repetitions for parse analysis. A
      -- repeated clause must not replace the first compact occurrence.
      if (column.nullable.isSome || column.defaultValue.isSome || higher) &&
          (token == .word "null" || token == .word "not") then return column
      if (column.defaultValue.isSome || higher) && token == .word "default" then return column
      if higher && token == .word "primary" then return column
      if column.unique && token == .word "unique" then return column
    if ← eat "null" then
      if column.nullable.isSome then fail "duplicate column nullability"
      columnConstraints fuel {column with nullable := some true}
    else if !(← read) && (← isAt "not") && (← get).tokens[1]?.any (·.kind.keyword == .word "deferrable") then return column
    else if ← eat "not" then
      expect "null"
      if column.nullable.isSome then fail "duplicate column nullability"
      columnConstraints fuel {column with nullable := some false}
    else if !(← read) && (← isAt "primary") && (← get).tokens[2]?.any (fun t =>
        t.kind.keyword == .word "with" || t.kind.keyword == .word "using") then return column
    else if !(← read) && (← isAt "unique") && (← get).tokens[1]?.any (fun t =>
        t.kind.keyword == .word "with" || t.kind.keyword == .word "using" || t.kind.keyword == .word "nulls") then return column
    else if ← eat "primary" then
      expect "key"
      if column.primaryKey then fail "duplicate PRIMARY KEY"
      columnConstraints fuel {column with primaryKey := true}
    else if ← eat "unique" then
      if column.unique then fail "duplicate UNIQUE"
      columnConstraints fuel {column with unique := true}
    else if ← eat "default" then
      if column.defaultValue.isSome then fail "duplicate DEFAULT"
      let value ← expression fuel 0
      columnConstraints fuel {column with defaultValue := some value}
    else pure column
private def columnDefinition (fuel : Nat) : Parser Column := do
  let name ← columnIdentifier
  let type ← dataType fuel
  columnConstraints fuel {name, type}
private def assertionAttributes : Nat → Parser (List AssertionAttribute)
  | 0 => fail "constraint attribute input bound exceeded"
  | fuel + 1 => do
    if ← eat "deferrable" then return .deferrable true :: (← assertionAttributes fuel)
    if ← eat "initially" then
      let deferred ← if ← eat "deferred" then pure true else do expect "immediate"; pure false
      return .initiallyDeferred deferred :: (← assertionAttributes fuel)
    if (← isAt "not") && (← get).tokens[1]?.any (fun t => t.kind.keyword == .word "valid" || t.kind.keyword == .word "deferrable") then
      expect "not"
      if ← eat "valid" then return .notValid :: (← assertionAttributes fuel)
      expect "deferrable"
      return .deferrable false :: (← assertionAttributes fuel)
    if ← eat "no" then
      expect "inherit"
      return .noInherit :: (← assertionAttributes fuel)
    return []

private def indexQualified (fuel : Nat) : Parser (List Name) := do
  return (← columnIdentifier) :: (← nameTail fuel)

private def indexColumn (fuel : Nat) : Parser IndexColumn := do
  let name ← columnIdentifier
  let collation ← if ← eat "collate" then some <$> indexQualified fuel else pure none
  let opclass ← if (← isAt "asc") || (← isAt "desc") || (← isAt "nulls") || (← isAt ",") || (← isAt ")")
    then pure none else some <$> indexQualified fuel
  let descending ← if ← eat "desc" then pure (some true) else if ← eat "asc" then pure (some false) else pure none
  let nullsFirst ← if ← eat "nulls" then do
    if ← eat "first" then pure (some true) else do expect "last"; pure (some false)
    else pure none
  return ⟨name, collation, opclass, descending, nullsFirst⟩

private def indexDefinition (fuel : Nat) : Parser CreateIndex := do
  if ← read then fail "PostgreSQL index definitions require the PostgreSQL parser"
  let unique ← eat "unique"
  expect "index"
  let concurrently ← eat "concurrently"
  let conditional ← if ← eat "if" then do expect "not"; expect "exists"; pure true else pure false
  let name ← if !conditional && (← isAt "on") then pure none else some <$> columnIdentifier
  expect "on"
  let only ← eat "only"
  let (schema, table) ← relationName
  let method ← if ← eat "using" then some <$> columnIdentifier else pure none
  expect "("
  let keys ← separated (indexColumn fuel) fuel
  expect ")"
  let includes ← if ← eat "include" then do
    expect "("
    let cols ← separated columnIdentifier fuel
    expect ")"
    pure cols
    else pure []
  let nulls ← if ← eat "nulls" then do
    let notDistinct ← eat "not"
    expect "distinct"
    pure (some notDistinct)
    else pure none
  return ⟨unique, concurrently, conditional, name, schema, table, only, method, keys, includes, nulls⟩

private def tableRef : Parser TableDefinitionRef := do
  let (schema,name) ← relationName
  return ⟨schema,name⟩

private def createPersistence : Parser TablePersistence := do
  if ← read then return .permanent
  let hasScope ← if ← eat "global" then pure true else eat "local"
  if (← eat "temp") || (← eat "temporary") then return .temporary
  if hasScope then fail "LOCAL and GLOBAL require TEMPORARY"
  if ← eat "unlogged" then return .unlogged
  return .permanent

private def enclosedList {α : Type} (fuel : Nat) (item : Parser α) : Parser (List α) := do
  expect "("
  let xs ← separated item fuel
  expect ")"
  return xs

private def partitionBound (fuel : Nat) : Parser TablePartitionBound := do
  if ← eat "default" then return .fallback
  expect "for"; expect "values"
  if ← eat "in" then return .list (← enclosedList fuel (expression fuel 0))
  if ← eat "from" then
    let datum : Parser PartitionDatum := do
      if ← eat "minvalue" then return .minimum
      if ← eat "maxvalue" then return .maximum
      if ← eat "current_timestamp" then return .currentTimestamp
      return .value (← expression fuel 0)
    let start ← enclosedList fuel datum
    expect "to"
    return .range start (← enclosedList fuel datum)
  expect "with"
  let options ← enclosedList fuel do
    let name ← alternative argumentName columnIdentifier
    return (name,← natural)
  match options with
  | [("modulus",m),("remainder",r)] | [("remainder",r),("modulus",m)] => return .hash m r
  | _ => return .hashOptions options

private def likeFlags : Nat → Parser (List (Bool × Name))
  | 0 => fail "LIKE option depth exceeded"
  | n+1 => do
    let withOption ← if ← eat "including" then pure true else if ← eat "excluding" then pure false else return []
    let k ← attributeName
    unless ["all","comments","compression","constraints","defaults","generated","identity","indexes","statistics","storage"].contains k do fail "unknown LIKE option"
    return (withOption,k) :: (← likeFlags n)

private def relationOptions (fuel : Nat) : Parser (List RelationOption) := do
  enclosedList fuel do
    let path := (← attributeName) :: (← nameTail fuel)
    unless ← eat "=" do return ⟨path,none⟩
    let value ← match (← pop).kind with
      | .word n =>
        if n == "none" || (PostgresGrammar.Generated.keyword n).any (·.category == "RESERVED_KEYWORD") then
          pure (RelationOptionAtom.keyword n)
        else pure (.identifier n)
      | .quoted n => pure (.identifier n)
      | .text s => pure (.text s)
      | .number s => pure (.number s)
      | .symbol "-" => do
        let token ← pop
        match token.kind with
        | .number s => pure (.number ("-" ++ s))
        | _ => fail "expected signed option value"
      | _ => fail "expected relation option value"
    return ⟨path,some value⟩

private def constraintIndexOptions (fuel : Nat) (allowInclude : Bool) : Parser ConstraintIndexOptions := do
  let includes ← if allowInclude && (← isAt "include") then do expect "include"; names fuel else pure []
  let options ← if ← eat "with" then relationOptions fuel else pure []
  let tablespace ← if ← eat "using" then do expect "index"; expect "tablespace"; some <$> columnIdentifier else pure none
  return {includes,options,tablespace}

private def fkActions : Nat → Parser (List (Bool × ReferenceAction))
  | 0 => fail "referential action depth exceeded"
  | n+1 => do
    unless ← eat "on" do return []
    let deletion ← if ← eat "delete" then pure true else do expect "update"; pure false
    let action ← if ← eat "cascade" then pure ReferenceAction.cascade
      else if ← eat "restrict" then pure .restrict
      else if ← eat "no" then do expect "action"; pure .noAction
      else do
        expect "set"
        let nulls ← eat "null"
        unless nulls do expect "default"
        let cols ← optionalNames n
        if cols.isEmpty then pure (if nulls then .setNull else .setDefault)
        else pure (if nulls then .setNullColumns cols else .setDefaultColumns cols)
    return (deletion,action) :: (← fkActions n)

/-- NumericOnly accepts signed constants, including forms whose bigint input
will fail during sequence creation. Keep those spellings in the tree. -/
private def sequenceConstant : Parser (Int ⊕ String) := do
  let negative ← eat "-"
  unless negative do let _ ← eat "+"
  let .number num := (← pop).kind | fail "expected a sequence number"
  if let some n := num.toNat? then
    return .inl (if negative then -(n : Int) else n)
  return .inr ((if negative then "-" else "") ++ num)

private def identityOption (fuel : Nat) : Parser IdentityOption := do
  if ← eat "as" then return .asType (← simpleType fuel)
  if ← eat "cycle" then return .cycle true
  if ← eat "logged" then return .logged true
  if ← eat "unlogged" then return .logged false
  if ← eat "sequence" then do expect "name"; return .sequenceName (← qualifiedName fuel)
  if ← eat "owned" then do expect "by"; return .ownedBy (← qualifiedName fuel)
  if ← eat "no" then
    if ← eat "minvalue" then return .minimum none
    if ← eat "maxvalue" then return .maximum none
    expect "cycle"
    return .cycle false
  let restart ← eat "restart"
  if restart && !(← eat "with") then
    unless (← peek).kind matches .number _ | .symbol "+" | .symbol "-" do return .restart none
  let kind : SequenceNumberKind ← if restart then pure .restart
    else if ← eat "start" then do let _ ← eat "with"; pure .start
    else if ← eat "increment" then do let _ ← eat "by"; pure .increment
    else if ← eat "minvalue" then pure .min
    else if ← eat "maxvalue" then pure .max
    else do expect "cache"; pure .cache
  match ← sequenceConstant with
  | .inr text => return .numericLiteral kind text
  | .inl n => return match kind with
    | .start => .start n | .increment => .increment n | .cache => .cache n
    | .min => .minimum (some n) | .max => .maximum (some n) | .restart => .restart (some n)

private def identityOptions (fuel : Nat) : Parser (List IdentityOption) := do
  let mut options := #[]
  for _ in [:fuel] do
    options := options.push (← identityOption fuel)
    if ← eat ")" then return options.toList
  fail "identity option depth exceeded"

private def isRuleStart : Parser Bool := do
  return ["primary","unique","constraint","check","references","foreign","exclude","generated","compression","collate","storage",
    "using","deferrable","initially","no"].contains (match (← peek).kind.keyword with | .word n => n | _ => "")

private def keyMatch : Parser (Option ForeignKeyMatch) := do
  unless ← eat "match" do return none
  if ← eat "full" then return some .full
  if ← eat "partial" then return some .partialMatch
  expect "simple"; return some .simple

private def routineTypeName (fuel : Nat) : Parser RoutineTargetType := do
  let anchored := do
    let setOf ← eat "setof"
    let path := (← argumentName) :: (← nameTail fuel)
    expect "%"
    expect "type"
    return RoutineTargetType.columnType setOf path
  let modified := do
    let setOf ← eat "setof"
    let initial ← simpleTypeHead
    expect "("
    let modifiers ← separated (expression fuel 0) fuel
    expect ")"
    let mut typ := initial
    if initial == .time || initial == .timestamp then
      let withZone ← eat "with"
      if withZone || (← eat "without") then
        expect "time"
        expect "zone"
        if withZone then typ := if initial == .time then .timeTZ else .timestampTZ
    return RoutineTargetType.modified (← objectTypeBounds fuel setOf ⟨typ,[]⟩) modifiers
  let qualified := do
    let setOf ← eat "setof"
    let path := (← argumentName) :: (← nameTail fuel)
    let id :: ns :: leading := path.reverse | fail "expected a qualified type name"
    unless !leading.isEmpty do fail "expected a database-qualified type"
    let mods ← if ← eat "(" then do
      let xs ← separated (expression fuel 0) fuel
      expect ")"
      pure xs
      else pure []
    return RoutineTargetType.modified (← objectTypeBounds fuel setOf ⟨.named (some ns) id,[]⟩) mods leading.reverse
  alternative anchored (alternative qualified (alternative (RoutineTargetType.named <$> objectTypeName fuel) modified))

private def opSymbolRef : Parser OpMemberRef := do
  let schema ← if (← peek).kind matches .symbol _ then pure none else do
    let name ← columnIdentifier
    expect "."
    pure (some name)
  let .symbol op := (← pop).kind | fail "expected operator symbol"
  return ⟨schema,op⟩

/-- gram.y's any_operator permits a recursive sequence of ColId qualifiers.
The catalog lookup, not the grammar, limits the number of components. -/
private def anyOperatorName (fuel : Nat) : Parser (List Name) := do
  let mut parts := #[]
  for _ in [:fuel] do
    if let .symbol s := (← peek).kind then
      unless operatorToken s do fail "expected a PostgreSQL operator symbol"
      let _ ← pop
      return parts.toList ++ [if s == "!=" then "<>" else s]
    parts := parts.push (← columnIdentifier)
    expect "."
  fail "operator name nesting bound"

private def simpleDefinitionValue (fuel : Nat) : Parser DefinitionValue := do
  if ← eat "none" then return .noneKeyword
  if ← eat "operator" then
    expect "("
    let op ← anyOperatorName fuel
    expect ")"
    return .operator op
  let t ← pop
  match t.kind with
  | .number n => return .numeric n
  | .text s => return .string s
  | .symbol sign => do
    if ["-","+"].contains sign then
      if let .number n := (← peek).kind then
        let _ ← pop
        return .numeric (if sign == "-" then "-" ++ n else n)
    unless operatorToken sign do fail "expected a PostgreSQL operator symbol"
    return .operator [if sign == "!=" then "<>" else sign]
  | .word n | .quoted n => do
    let tail ← nameTail fuel
    if tail.isEmpty && (t.kind matches .word _) && (PostgresGrammar.Generated.keyword n).isSome then
      return .keyword n
    return .name (n :: tail)
  | _ => fail "expected a type definition argument"

private def definitionValue (fuel : Nat) : Parser DefinitionValue := do
  let simple := do
    let v ← simpleDefinitionValue fuel
    unless (← isAt ")") || (← isAt ",") do fail "compound type definition argument"
    return v
  alternative simple (.typed <$> routineTypeName fuel)

private def writtenKeyTerm (fuel : Nat) : Parser IndexKeyTerm := do
  if ← eat "(" then do
    let e ← expression fuel 0
    expect ")"
    pure (IndexKeyTerm.expression e)
  else
    let parseColumn := do
      if sqlFunctionHead (← get).tokens then fail "expected a function key"
      let n ← columnIdentifier
      if (← isAt ".") || (← isAt "(") then fail "expected a function key"
      return IndexKeyTerm.column n
    let parseFunction := do
      let start ← get
      let special := sqlFunctionHead start.tokens
      unless special do
        let first ← peek
        let names ← qualifiedName fuel
        if let .word n := first.kind then
          if names.length == 1 && (PostgresGrammar.Generated.keyword n.toLower).any
              (fun k => k.category == "COL_NAME_KEYWORD") then fail "expected a function name"
        expect "("
        set start
      let value ← atom fuel
      match value with
      | .rowNumber .. | .filteredAggregate .. | .pgScalar (.withinGroup ..) _ |
        .pgScalar (.windowed ..) _ | .pgScalar (.appliedWindow ..) _ =>
        fail "aggregate and window decorations require a parenthesized key"
      | .countAll | .call .. | .namedCall .. | .aggregate .. | .pgScalar (.orderedCall ..) _ |
        .pgScalar (.quantifiedCall ..) _ => return IndexKeyTerm.expression value
      | _ => if special then return IndexKeyTerm.expression value
             else fail "an expression key requires parentheses"
    alternative parseColumn parseFunction

private def indexParameters (fuel : Nat) : Parser (List IndexParameter) := do
  let one := do
    let head ← attributeName
    let (ns,n) ← if ← eat "." then pure (some head,← attributeName) else pure (none,head)
    let value ← if ← eat "=" then some <$> definitionValue fuel else pure none
    return IndexParameter.mk ns n value
  enclosedList fuel one

private def writtenIndexKey (fuel : Nat) (exclusion := false) : Parser WrittenIndexKey := do
  let term ← writtenKeyTerm fuel
  let coll ← if ← eat "collate" then some <$> indexQualified fuel else pure none
  let op ← if (exclusion && (← isAt "with")) || (← isAt "asc") || (← isAt "desc") || (← isAt "nulls") || (← isAt ",") || (← isAt ")")
    then pure none else some <$> indexQualified fuel
  let params ← if ← isAt "(" then indexParameters fuel else pure []
  let desc ← if ← eat "desc" then pure (some true) else if ← eat "asc" then pure (some false) else pure none
  let nulls ← if ← eat "nulls" then do
    if ← eat "first" then pure (some true) else do expect "last"; pure (some false)
    else pure none
  return ⟨term,coll,op,params,desc,nulls⟩

private def exclusionElement (fuel : Nat) : Parser (WrittenIndexKey × ExpressionOperator) := do
  let key ← writtenIndexKey fuel true
  expect "with"
  if (← wrappedOperator) || ((← peek).kind matches .symbol _) then return (key,← exprOperator fuel)
  let mut names := #[]
  for _ in [:fuel] do
    if (← peek).kind matches .symbol _ then break
    names := names.push (← columnIdentifier)
    expect "."
  let op ← exprOperator fuel
  return (key,{op with qualifiers:=names.toList})

private def createRule (fuel : Nat) (overrideColumn := false) : Parser TableRule := do
  let label ← if ← eat "constraint" then some <$> columnIdentifier else pure none
  let readClause : Parser TableClause := do
    if (← isAt "unique") || (← isAt "primary") then
      let primary ← eat "primary"
      if primary then expect "key" else expect "unique"
      let distinct ← if !primary && (← isAt "nulls") then do
        expect "nulls"
        let neg ← eat "not"; expect "distinct"; pure (some (!neg))
        else pure none
      if !overrideColumn && (← isAt "using") then do
        expect "using"; expect "index"; return .key primary distinct (.usingIndex (← columnIdentifier)) {}
      let target ← if overrideColumn then pure DomainKeyTarget.column else .columns <$> names fuel
      return .key primary distinct target (← constraintIndexOptions fuel (!overrideColumn))
    if ← eat "check" then
      expect "("
      let pred ← expression fuel 0
      expect ")"
      return .check pred
    if (← isAt "references") || (← isAt "foreign") then do
      let localCols ← if ← eat "foreign" then do expect "key"; names fuel else pure []
      expect "references"
      let target ← tableRef
      let keys ← optionalNames fuel
      let mode ← keyMatch
      return .references localCols target keys (← fkActions fuel) mode
    if ← eat "generated" then do
      let always ← if ← eat "always" then pure true else do expect "by"; expect "default"; pure false
      expect "as"
      if ← eat "identity" then
        let opts ← if ← eat "(" then identityOptions fuel else pure []
        return .identity always opts
      else
        expect "("; let e ← expression fuel 0; expect ")"; expect "stored"; return .generated e always
    if ← eat "exclude" then do
      let am ← if ← eat "using" then some <$> columnIdentifier else pure none
      let els ← enclosedList fuel (exclusionElement fuel)
      let index ← constraintIndexOptions fuel true
      let pred ← if ← eat "where" then do expect "("; let e ← expression fuel 0; expect ")"; pure (some e) else pure none
      return .exclude am els pred index
    if ← eat "compression" then return ← if ← eat "default" then pure .defaultCompression else .compression <$> columnIdentifier
    if ← eat "storage" then return ← if ← eat "default" then pure .defaultStorage else .storage <$> columnIdentifier
    if ← eat "collate" then return .collate (← indexQualified fuel)
    if ← eat "using" then do expect "index"; expect "tablespace"; return .indexTablespace (← columnIdentifier)
    if overrideColumn && (← isAt "not") then
      if (← get).tokens[1]?.any (·.kind.keyword == .word "deferrable") then return .keyAttributes
      expect "not"; expect "null"; return .nullable false
    if overrideColumn && (← eat "null") then return .nullable true
    if overrideColumn && (← eat "default") then return .defaultValue (← expression fuel 0)
    if (← isAt "deferrable") || (← isAt "initially") then return .keyAttributes
    fail "expected a table constraint or column option"
  let clause ← readClause
  let attrs ← assertionAttributes fuel
  return ⟨label,clause,attrs⟩

private def createColumnRules : Nat → Parser (List TableRule)
  | 0 => fail "column option depth exceeded"
  | n+1 => do
    if (← isRuleStart) || (← isAt "null") || (← isAt "not") || (← isAt "default") then
      return (← createRule n true) :: (← createColumnRules n)
    return []

private def createElement (fuel : Nat) (overrides := false) : Parser CreateTableElement := do
  if ← eat "like" then return .like (← tableRef) (← likeFlags fuel)
  if (← isAt "constraint") || (← isAt "check") || (← isAt "foreign") || (← isAt "exclude") ||
      (← isAt "primary") || (← isAt "unique") then
    let rule ← createRule fuel
    if let ⟨none,.key primary none (.columns cols) index,[]⟩ := rule then
      if index == {} then return .key (if primary then .primaryKey cols else .unique cols)
    return .rule rule
  if overrides then
    let col ← columnIdentifier
    let opts ← if ← eat "with" then do expect "options"; pure true else pure false
    return .overrideColumn col opts (← createColumnRules fuel)
  alternative (do
    let col ← columnDefinition fuel
    return .column col (← createColumnRules fuel)) (do
    let name ← identifier
    let (target,args) ← writtenObjectType fuel (expression fuel 0)
    let column ← columnConstraints fuel {name,type := target.lookupType}
    return .modifiedColumn column target args (← createColumnRules fuel))

private def partitionKey (fuel : Nat) : Parser WrittenPartitionKey := do
  let term ← writtenKeyTerm fuel
  let coll ← if ← eat "collate" then some <$> indexQualified fuel else pure none
  let op ← if (← isAt ",") || (← isAt ")") then pure none else some <$> indexQualified fuel
  return ⟨term,coll,op⟩

private def tableTail (fuel : Nat) (opts : CreateTableOptions) : Parser CreateTableOptions := do
  let inherits ← if ← eat "inherits" then enclosedList fuel tableRef else pure []
  let part ← if ← eat "partition" then do
    expect "by"
    let method ← columnIdentifier
    pure (some (method, ← enclosedList fuel (partitionKey fuel)))
    else pure none
  let usingName ← if ← eat "using" then some <$> columnIdentifier else pure none
  let optsSyntax ← if ← eat "with" then relationOptions fuel else pure []
  let plain := optsSyntax.mapM fun opt => do
    let [k] := opt.name | none
    match opt.value with
    | none => return (k,none)
    | some (.identifier v) => return (k,some v)
    | _ => none
  let (storage,writtenStorage) := match plain with | some xs => (xs,[]) | none => ([],optsSyntax)
  let without ← if ← eat "without" then do expect "oids"; pure true else pure false
  let commit ← if ← eat "on" then do
    expect "commit"
    if ← eat "drop" then pure (some TableOnCommit.drop)
    else if ← eat "delete" then do expect "rows"; pure (some .deleteRows)
    else do expect "preserve"; expect "rows"; pure (some .preserveRows)
    else pure none
  let tablespace ← if ← eat "tablespace" then some <$> columnIdentifier else pure none
  return {opts with inherits, partitionBy := part, accessMethod := usingName, storage, writtenStorage, withoutOids := without, onCommit := commit, tablespace}

private def viewRelOption : Parser ViewOption := do
  let first ← attributeName
  let (ns,name) ← if ← eat "." then pure (some first, ← attributeName) else pure (none, first)
  unless ← eat "=" do return ⟨ns,name,none⟩
  let tok ← pop
  let val ← match tok.kind with
    | .word n | .quoted n => pure (ViewOptionValue.identifier n)
    | .text t => pure (.string t)
    | .number n => pure (.numeric n)
    | .symbol s => do
      if (s == "-" || s == "+") then
        if let .number n := (← peek).kind then
          let _ ← pop
          pure (.numeric (s ++ n))
        else pure (.operator s)
      else pure (.operator s)
    | _ => fail "expected a view storage parameter value"
  return ⟨ns,name,some val⟩

private def viewDefinition (fuel : Nat) (replace recursive : Bool) (persistence : TablePersistence) : Parser Statement := do
  let (schema, name) ← relationName
  let aliases ← if recursive || (← isAt "(") then names fuel else pure []
  let options ← if ← eat "with" then enclosedList fuel viewRelOption else pure []
  expect "as"
  let q ← query fuel
  let checkOption ← if ← eat "with" then do
    let localCheck ← eat "local"
    unless localCheck do let _ ← eat "cascaded"; pure ()
    expect "check"
    expect "option"
    pure (some (if localCheck then ViewCheckOption.localCheck else .cascaded))
    else pure none
  if !replace && !recursive && persistence == .permanent && options.isEmpty && checkOption.isNone && schema != some "pg_temp" then
    return .view (.create schema name aliases q)
  return .view (.define ⟨schema,name,aliases,q,replace,recursive,persistence,options,checkOption,none⟩)

private def createStatement (fuel : Nat) : Parser Statement := do
  if (← isAt "index") || (← isAt "unique") then return .createIndex (← indexDefinition fuel)
  if ← eat "assertion" then
    if ← read then fail "ASSERTION requires the PostgreSQL grammar"
    let name ← columnIdentifier
    let remainingNames ← nameTail fuel
    expect "check"
    expect "("
    let condition ← expression fuel 0
    expect ")"
    return .createAssertion {name, remainingNames, condition, attributes := ← assertionAttributes fuel}
  let replace ← if !(← read) && (← eat "or") then do expect "replace"; pure true else pure false
  let persistence ← createPersistence
  let recursive ← if ← read then pure false else eat "recursive"
  if ← eat "view" then
    if ← read then fail "typed view statements require PostgreSQL"
    return ← viewDefinition fuel replace recursive persistence
  if replace || recursive then fail "expected VIEW"
  expect "table"
  let ifNotExists ← if ← eat "if" then do expect "not"; expect "exists"; pure true else pure false
  let (schema,name) ← if ← read then do pure (none,← identifier) else relationName
  let pg := !(← read)
  if pg && (← eat "of") then
    let t ← tableRef
    let decls ← if ← isAt "(" then enclosedList fuel (createElement fuel true) else pure []
    let options ← tableTail fuel {persistence,origin := .typed t,declarations := decls}
    return .createTable {name,ifNotExists,columns := [],schema,options}
  if pg && (← eat "partition") then
    expect "of"
    let r ← tableRef
    let decls ← if ← isAt "(" then enclosedList fuel (createElement fuel true) else pure []
    let bound ← partitionBound fuel
    let options ← tableTail fuel {persistence,origin := .partition r bound,declarations := decls}
    return .createTable {name,ifNotExists,columns := [],schema,options}
  expect "("
  if pg then
    let elems ← if ← isAt ")" then pure [] else separated (createElement fuel) fuel
    expect ")"
    let cols := elems.filterMap fun | .column c _ => some c | _ => none
    let keys := elems.filterMap fun | .key k => some k | _ => none
    let singleLike := match elems with | [.like r flags] => some (r,flags) | _ => none
    let simple := elems == (cols.map fun col => .column col []) ++ (keys.map CreateTableElement.key)
    let decls := if simple || singleLike.isSome then [] else elems
    let options ← tableTail fuel {persistence, likeTable := singleLike, declarations := decls}
    return .createTable {name,ifNotExists,columns := cols,constraints := keys,schema,options}
  let empty := pg && (← isAt ")")
  let entries ← if empty then pure [] else separated (do
    if ← eat "primary" then do
      expect "key"
      pure (Sum.inr (TableConstraint.primaryKey (← names fuel)))
    else if ← eat "unique" then pure (Sum.inr (TableConstraint.unique (← names fuel)))
    else pure (Sum.inl (← columnDefinition fuel))) fuel
  expect ")"
  let columns := entries.filterMap fun | .inl column => some column | _ => none
  let constraints := entries.filterMap fun | .inr constraint => some constraint | _ => none
  if !empty && columns.isEmpty then fail "expected a column definition"
  let options ← if pg then tableTail fuel {persistence} else pure {}
  pure (.createTable {name, ifNotExists, columns, constraints, schema, options})

private def dropMode : Parser Bool := do
  let cascade ← eat "cascade"
  unless cascade do let _ ← eat "restrict"; pure ()
  pure cascade
private def alterAction (fuel : Nat) : Parser AlterAction := do
  if ← eat "add" then
    let _ ← eat "column"
    let ifNotExists ← if ← eat "if" then do expect "not"; expect "exists"; pure true else pure false
    let initial ← columnDefinition fuel
    let tail ← createColumnRules fuel
    if tail.isEmpty then return .addColumn initial ifNotExists
    let mut column := initial
    let mut order := initial.constraintKinds
    for rule in tail do
      let some (next, kind) := rule.compactColumn? column | fail "expected a simple column constraint"
      column := next
      order := order ++ [kind]
    return .addColumn column ifNotExists order
  if ← eat "drop" then
    let _ ← eat "column"
    let ifExists ← if ← eat "if" then do expect "exists"; pure true else pure false
    let name ← columnIdentifier
    return .dropColumn name ifExists (← dropMode)
  if ← eat "rename" then
    if ← eat "to" then return .renameTable (← columnIdentifier)
    let _ ← eat "column"
    let name ← columnIdentifier
    expect "to"
    return .renameColumn name (← columnIdentifier)
  expect "alter"
  let _ ← eat "column"
  let name ← columnIdentifier
  if ← eat "type" then return .setType name (← dataType fuel)
  if ← eat "set" then
    if ← eat "default" then return .setDefault name (← expression fuel 0)
    if ← eat "data" then do expect "type"; return .setType name (← dataType fuel)
    expect "not"
    expect "null"
    return .setNotNull name
  expect "drop"
  if ← eat "default" then return .dropDefault name
  expect "not"
  expect "null"
  return .dropNotNull name
private def assignmentSteps (fuel : Nat) : Parser (List RoutineNameStep) := do
  let mut steps := #[]
  for _ in [:fuel] do
    if ← eat "." then
      if ← eat "*" then steps := steps.push .star
      else steps := steps.push (.field (← attributeName))
    else if ← isAt "[" then steps := steps.push (.subscripts (← subscriptGroups fuel))
    else break
  return steps.toList

private def mutationColumnTarget (fuel : Nat) : Parser MutationColumnTarget := do
  return ⟨← columnIdentifier,← assignmentSteps fuel⟩

private def mutationAssignment (fuel : Nat) : Parser MutationSet := do
  if ← isAt "(" then
    let ts ← enclosedList fuel (mutationColumnTarget fuel)
    expect "="
    return .multiple ts (← expression fuel 0)
  let t ← mutationColumnTarget fuel
  expect "="
  return .single t (← expression fuel 0)

private def mergeArrayTarget (t : MutationColumnTarget) : Option ArrayWriteTarget := do
  let groups ← t.steps.mapM fun step => match step with
    | .subscripts xs => some xs
    | _ => none
  return ⟨t.name,groups.flatten⟩

private def mergeWhen (fuel : Nat) : Parser MergeWhen := do
  expect "when"
  let matched := !(← eat "not")
  expect "matched"
  let condition ← if ← eat "and" then some <$> expression fuel 0 else pure none
  expect "then"
  let action ← if ← eat "do" then do
    expect "nothing"
    pure (.nothing matched)
  else if matched then do
    if ← eat "delete" then pure .delete else do
      expect "update"
      expect "set"
      let sets ← separated (mutationAssignment fuel) fuel
      let plain : Option (List (ArrayWriteTarget × Expr)) := sets.mapM fun (set : MutationSet) => do
        let .single t e := set | none
        return (← mergeArrayTarget t, e)
      match plain with
      | none => pure (.updateSets sets)
      | some writes =>
        if writes.any (fun (t,_) => !t.indices.isEmpty) then pure (.updateTargets writes)
        else pure (.update (writes.map fun (t,e) => ⟨t.column,e⟩))
  else do
    expect "insert"
    if ← eat "default" then do
      expect "values"
      pure .insertDefaults
    else
      let targets ← if ← eat "(" then do
        let ts ← separated (mutationColumnTarget fuel) fuel
        expect ")"
        pure ts
        else pure []
      let overriding ← identityOverride
      expect "values"
      expect "("
      let values ← separated (expression fuel 0) fuel
      expect ")"
      match targets.mapM mergeArrayTarget with
      | none => pure (.insertFields targets values overriding)
      | some writes =>
        if writes.any (fun t => !t.indices.isEmpty) then pure (.insertTargets writes values overriding)
        else pure (.insert (writes.map (·.column)) values overriding)
  pure {condition, action}

private def mergeClauses : Nat → Parser (List MergeWhen)
  | 0 => fail "MERGE clause bound exceeded"
  | fuel + 1 => do
    let clause ← mergeWhen fuel
    if ← isAt "when" then return clause :: (← mergeClauses fuel)
    return [clause]

private def mergeStatement (fuel : Nat) : Parser Statement := do
  if ← read then fail "MERGE requires PostgreSQL"
  expect "into"
  let (schema, table) ← relationName
  let alias ← alias?
  expect "using"
  -- The grammar admits a single joined table_ref, not a comma-separated list.
  let source ← fromAtom fuel
  let source ← joinTail fuel source
  expect "on"
  let on ← expression fuel 0
  return .merge {table, schema, alias, source, on, clauses := ← mergeClauses fuel}

private def explainOption : Parser ExplainOption := do
  let name ← match (← pop).kind with
    | .word "analyse" => pure "analyze"
    | .word name | .quoted name => pure name
    | _ => fail "expected an EXPLAIN option name"
  if (← isAt ")") || (← isAt ",") then return ExplainOption.fromSetting name .omitted
  let plus ← eat "+"
  let minus ← if plus then pure false else eat "-"
  let arg ← match (← pop).kind with
    | .number raw => pure (ExplainArgument.numeric (if minus then "-" ++ raw else raw))
    | .word raw | .quoted raw | .text raw => do
      if plus || minus then fail "expected a numeric EXPLAIN option"
      pure (.text raw)
    | _ => fail "expected an EXPLAIN option argument"
  return ExplainOption.fromSetting name arg

private def explainOptions (fuel : Nat) : Parser (List ExplainOption) := do
  if ← read then fail "EXPLAIN requires PostgreSQL"
  if ← queryStart then return []
  if ← eat "(" then do
    let opts ← separated explainOption fuel
    expect ")"
    pure opts
  else do
    let analyze ← if ← eat "analyze" then pure true else eat "analyse"
    let verbose ← eat "verbose"
    pure ((if analyze then [ExplainOption.fromSetting "analyze" .omitted] else []) ++
      (if verbose then [ExplainOption.fromSetting "verbose" .omitted] else []))

private def explainStatement (fuel : Nat) : Parser Statement := do
  return .explain (← explainOptions fuel) (← query fuel)

private def withBody (fuel : Nat) : Parser WithBody := do
  if ← eat "insert" then
    let .insert i ← insertStatement fuel | fail "expected INSERT"
    return .insert i
  if ← eat "update" then
    let .update u ← updateStatement fuel | fail "expected UPDATE"
    return .update u
  if ← eat "delete" then
    let .delete d ← deleteStatement fuel | fail "expected DELETE"
    return .delete d
  return .query (← query fuel)

private def withBinding (fuel : Nat) : Parser WithBinding := do
  let name ← columnIdentifier
  let columns ← if ← eat "(" then do
    let names ← separated columnIdentifier fuel
    expect ")"
    pure names
    else pure []
  expect "as"
  let materialized ← if ← eat "not" then do
    expect "materialized"
    pure (some false)
    else do
      if ← eat "materialized" then pure (some true) else pure none
  expect "("
  let body ← withBody fuel
  expect ")"
  return ⟨name, columns, materialized, body⟩

private def withStatement (fuel : Nat) : Parser Statement := do
  expect "with"
  let recursive ← eat "recursive"
  let bindings ← separated (withBinding fuel) fuel
  let body ← withBody fuel
  if let .query q := body then
    unless q.ctes.isEmpty do fail "multiple WITH clauses are not allowed on the same query"
  return .withStatement ⟨recursive, bindings, body⟩

private def procedureInvocation (fuel : Nat) : Parser ProcedureCall := do
  let (schema, name) ← match ← qualifiedName fuel with
    | [name] => pure (none, name)
    | [schema, name] => pure (some schema, name)
    | _ => fail "CALL expects a procedure name or schema-qualified name"
  expect "("
  if ← eat "*" then
    expect ")"
    return {schema,name,arguments := [],modifier := .star}
  let modifier ← if ← eat "all" then pure CallModifier.all else if ← eat "distinct" then pure .distinct else pure .ordinary
  let parseArg := do
    let packed ← eat "variadic"
    return (packed, ← callArgument (fuel+1))
  let args ← if (← isAt ")") && modifier == .ordinary then pure [] else separated parseArg fuel
  let orderBy ← if ← eat "order" then do
    expect "by"
    separated (orderItem fuel) fuel
    else pure []
  expect ")"
  let variadic := args.getLast?.any Prod.fst
  if args.dropLast.any Prod.fst || (variadic && modifier != .ordinary) then fail "Unexpected VARIADIC argument"
  let namedArguments := args.zipIdx.filterMap fun ((_,arg),i) => match arg with
    | .named n _ spelling => some (i,n,spelling)
    | _ => none
  return {schema, name, arguments := args.map fun (_,a) => a.expression, variadic, namedArguments, modifier, orderBy}

private def renameArgMode : Parser (Option RenameArgumentMode) := do
  if ← eat "variadic" then return some .variadic
  if ← eat "in" then return some (if ← eat "out" then .inout else .input)
  if ← eat "inout" then return some .inout
  if ← eat "out" then return some .output
  return none

private def signatureArg (typeParser : Parser α) : Parser (Option Name × RenameArgumentMode × α) := do
  let mode ← renameArgMode
  let unnamed := do
    let t ← typeParser
    unless (← isAt ",") || (← isAt ")") || (← isAt "order") do fail "expected a signature delimiter"
    return (none,mode.getD .unspecified,t)
  let named := do
    let n ← argumentName
    let m ← if mode.isSome then pure mode else renameArgMode
    return (some n,m.getD .unspecified,← typeParser)
  alternative unnamed named

private def renameArg (fuel : Nat) : Parser RenameArgument := do
  let (n,m,t) ← signatureArg (dataType fuel)
  return ⟨n,m,t⟩

private def routineTargetParts (fuel : Nat) (arg : Parser α) :
    Parser (Option (List α) × Option (List α)) := do
  unless ← eat "(" do return (none,none)
  if ← eat "*" then
    expect ")"
    return (some [],none)
  let args ← if (← isAt ")") || (← isAt "order") then pure [] else separated arg fuel
  let ordered ← if ← eat "order" then do
    expect "by"
    some <$> separated arg fuel
    else pure none
  expect ")"
  return (some args,ordered)

private def routineReference (fuel : Nat) (kind : LabelRoutineKind) : Parser ObjectReference := do
  let names := (← alternative argumentName columnIdentifier) :: (← nameTail fuel)
  let (direct,ordered) ← routineTargetParts fuel (renameArg fuel)
  return .routine kind names direct ordered

private def dropArg (fuel : Nat) : Parser RoutineTargetArg := do
  let (n,m,t) ← signatureArg (routineTypeName fuel)
  return ⟨n,m,t⟩

private def objectNameWithSteps (fuel : Nat) (first : Parser Name) : Parser ForeignRelationName := do
  let mut names := #[← first]
  let mut invalid := #[]
  for _ in [:fuel] do
    if ← eat "." then
      if ← eat "*" then invalid := invalid.push RoutineNameStep.star
      else
        let field ← attributeName
        if invalid.isEmpty then names := names.push field else invalid := invalid.push (.field field)
    else if ← isAt "[" then invalid := invalid.push (.subscripts (← subscriptGroups fuel))
    else break
  return ⟨names.toList,invalid.toList⟩

private def dropTarget (fuel : Nat) : Parser RoutineTarget := do
  let n ← objectNameWithSteps fuel (alternative argumentName columnIdentifier)
  let (args,ordered) ← routineTargetParts fuel (dropArg fuel)
  if ordered.isSome then fail "ORDER BY requires an aggregate identity"
  return ⟨n.path,args,n.indirection⟩

private def executeArgs (fuel : Nat) : Parser (List Expr) := do
  if !(← eat "(") then return []
  let args ← separated (expression fuel 0) fuel
  expect ")"
  return args

private def labelObjectKind : Parser LabelNamedKind := do
  if ← eat "materialized" then
    expect "view"
    return .materializedView
  if ← eat "access" then
    expect "method"
    return .accessMethod
  if ← eat "event" then
    expect "trigger"
    return .eventTrigger
  if ← eat "table" then
    return .table
  if ← eat "sequence" then
    return .sequence
  if ← eat "view" then
    return .view
  if ← eat "index" then
    return .index
  if ← eat "column" then
    return .column
  if ← eat "collation" then
    return .collation
  if ← eat "conversion" then
    return .conversion
  if ← eat "statistics" then
    return .statistics
  if ← eat "database" then
    return .database
  if ← eat "role" then
    return .role
  if ← eat "subscription" then
    return .subscription
  if ← eat "tablespace" then
    return .tablespace
  if ← eat "extension" then
    return .extension
  if ← eat "language" then
    return .language
  if ← eat "publication" then
    return .publication
  if ← eat "schema" then
    return .schema
  if ← eat "server" then
    return .server
  if ← eat "foreign" then
    if ← eat "table" then return .foreignTable
    expect "data"
    expect "wrapper"
    return .fdw
  if ← eat "procedural" then expect "language"; return .language
  expect "text"
  expect "search"
  if ← eat "parser" then return .tsParser
  if ← eat "configuration" then return .tsConfig
  if ← eat "dictionary" then return .tsDictionary
  expect "template"
  return .tsTemplate

private def prepareTypes (fuel : Nat) : Parser (List DataType × List RoutineTargetType) := do
  unless ← eat "(" do return ([],[])
  let written ← separated (routineTypeName fuel) fuel
  expect ")"
  let ordinary := written.all fun
    | .named t => !t.setOf && !t.arrayKeyword && t.bounds.isEmpty && t.base.modifiers.isEmpty &&
      !(t.base.name matches .negativeScaleNumeric .. | .intervalRange ..)
    | _ => false
  if ordinary then
    return (written.filterMap (fun | .named t => some t.lookupType | _ => none), [])
  else
    let types ← written.mapM fun
      | .named t | .modified t _ _ =>
        let base := match t.base.name with
          | .negativeScaleNumeric .. => TypeName.numeric | .intervalRange .. => .interval | n => n
        pure {t with base := ⟨base,[]⟩}.lookupType
      | .columnType .. => fail "%TYPE is not a PREPARE parameter type"
    return (types,written)

private def statement (fuel : Nat) : Parser Statement := do
  if !(← read) && (← isAt "with") then
    return ← alternative (Statement.query <$> query fuel) (withStatement fuel)
  if ← eat "call" then
    if ← read then fail "CALL requires PostgreSQL"
    return .procedureCall (← procedureInvocation fuel)
  if ← eat "prepare" then
    if ← read then fail "PREPARE requires PostgreSQL"
    let name ← columnIdentifier
    let (types,written) ← prepareTypes fuel
    expect "as"
    return .prepared (.prepare ⟨name, types, .query (← query fuel), written⟩)
  if ← eat "execute" then
    if ← read then fail "EXECUTE requires PostgreSQL"
    let name ← columnIdentifier
    return .prepared (.execute name (← executeArgs fuel))
  if ← eat "deallocate" then
    if ← read then fail "DEALLOCATE requires PostgreSQL"
    if ← eat "prepare" then
      if (← peek).kind == .eof || (← isAt ";") then return .prepared (.deallocate (some "prepare"))
    if ← eat "all" then return .prepared (.deallocate none)
    return .prepared (.deallocate (some (← columnIdentifier)))
  if ← eat "explain" then return ← explainStatement fuel
  if ← eat "merge" then return ← mergeStatement fuel
  if ← eat "insert" then return ← insertStatement fuel
  if ← eat "update" then return ← updateStatement fuel
  if ← eat "delete" then return ← deleteStatement fuel
  if ← eat "create" then return ← createStatement fuel
  if ← eat "alter" then
    expect "table"
    let name ← identifier
    let actions ← separated (alterAction fuel) fuel
    if actions.length > 1 && actions.any (fun
      | .renameColumn .. | .renameTable .. => true | _ => false) then
      fail "RENAME must be a standalone ALTER TABLE action"
    return .alterTable name actions
  if ← eat "drop" then
    if (← isAt "routine") || (← isAt "procedure") || (← isAt "function") then
      if ← read then fail "routine removal requires PostgreSQL"
      let kind ← if ← eat "routine" then pure DroppedRoutineKind.routine else
        if ← eat "procedure" then pure .procedure else do expect "function"; pure .function
      let ifExists ← if ← eat "if" then do expect "exists"; pure true else pure false
      let first :: rest ← separated (dropTarget fuel) fuel | fail "expected a routine to drop"
      let cmd : RoutineRemoval := ⟨kind,first,rest,ifExists,← dropMode⟩
      if let some legacy := cmd.legacy? then return .dropRoutine legacy
      return .routineRemoval cmd
    if (← isAt "type") || (← isAt "domain") || (← isAt "extension") then
      if ← read then fail "object removal requires PostgreSQL"
      let ext ← eat "extension"
      let domain ← if ext then pure false else eat "domain"
      unless ext || domain do expect "type"
      let guarded ← if ← eat "if" then do expect "exists"; pure true else pure false
      let targets ← if ext then ObjectRemovalTargets.extensions <$> separated columnIdentifier fuel
        else ObjectRemovalTargets.types domain <$> separated (routineTypeName fuel) fuel
      return .objectRemoval ⟨targets,guarded,← dropMode⟩
    if (← isAt "trigger") || (← isAt "rule") || (← isAt "policy") then
      if ← read then fail "attached object removal requires PostgreSQL"
      let kind ← if ← eat "trigger" then pure RenameAttachment.trigger else
        if ← eat "rule" then pure .rule else do expect "policy"; pure .policy
      let guarded ← if ← eat "if" then do expect "exists"; pure true else pure false
      let name ← columnIdentifier
      expect "on"
      let path ← indexQualified fuel
      return .objectRemoval ⟨.attached kind path name,guarded,← dropMode⟩
    let label ← labelObjectKind
    if let some ns := label.dropScope? then
      if ← read then fail "catalog object removal requires PostgreSQL"
      let guarded ← if ← eat "if" then do expect "exists"; pure true else pure false
      let paths ← separated (if ns then indexQualified fuel else List.singleton <$> columnIdentifier) fuel
      return .objectRemoval ⟨.named label paths,guarded,← dropMode⟩
    let kind ← match label with
      | .table => pure DroppedRelationKind.table | .sequence => pure .sequence | .view => pure .view
      | .index => pure .index | .materializedView => pure .materializedView | .foreignTable => pure .foreignTable
      | _ => fail "expected a relation to drop"
    if (← read) && kind != .table then fail "typed relation removal requires PostgreSQL"
    let concurrent ← if kind == .index then eat "concurrently" else pure false
    let ifExists ← if ← eat "if" then do expect "exists"; pure true else pure false
    if ← read then return .dropTable (← identifier) ifExists (← dropMode)
    let paths ← separated (indexQualified fuel) fuel
    let cascade ← dropMode
    if kind == .view then
      if let [[name]] := paths then return .view (.drop none name ifExists cascade)
      if let [[schema,name]] := paths then return .view (.drop (some schema) name ifExists cascade)
    if kind == .table then
      if let [[name]] := paths then return .dropTable name ifExists cascade
    return .objectRemoval ⟨.relations kind concurrent paths,ifExists,cascade⟩
  return .query (← query fuel)

private def runComplete {α : Type} (source : String) (parser : Nat → Parser α)
    (sqlite : Bool := false) (allowCustom : Bool := true) : Except ParseError α := do
  let chars := source.toList
  let tokens ← lexLoop sqlite allowCustom (chars.length + 1) chars {} []
  let parseTokens := fun (preserveOperatorRuns : Bool) => (do
    let value ← parser (max tokens.length chars.length * 12 + 64)
    let _ ← eat ";"
    match (← peek).kind with
    | .eof => pure value
    | _ => fail "unexpected trailing SQL input").run sqlite |>.run {tokens, source, preserveOperatorRuns}
  if !sqlite && tokens.any (fun t => match t.kind with
      | .symbol op => op.length > 1 && op.contains '?' | _ => false) then
    -- Preserve established anonymous expressions with a trailing slot followed
    -- by an implicit alias, e.g. SELECT id+? n. OPERATOR(+?) is unambiguous.
    if tokens.any (fun t => match t.kind with
        | .symbol op => op.length > 1 && op.endsWith "?" | _ => false) then
      if let .ok (value, state) := parseTokens false then
        if state.anonymousCount > 0 then return value
    if let .ok (value, state) := parseTokens true then
      -- A consumed standalone binding already identifies a template. Preserve
      -- adjacent comparisons such as WHERE ?>0 in that same parameter stream.
      if state.anonymousCount > 0 then
        if let .ok (template, _) := parseTokens false then return template
      return value
  return (← parseTokens false).1

/-- PostgreSQL 16 pl_reserved_kwlist.h. An unreserved PL word such as
PERFORM can name an assignment target at the beginning of a statement. -/
def plReserved := ["all", "begin", "by", "case", "declare", "else", "end", "execute", "for",
  "foreach", "from", "if", "in", "into", "loop", "not", "null", "or", "strict", "then", "to",
  "using", "when", "while"]

private def plName : Parser Name := do
  let name ← match (← pop).kind with
    | .quoted s => pure s
    | .word s => if plReserved.contains s then fail "reserved PL/pgSQL identifier" else pure s
    | _ => fail "expected a PL/pgSQL variable name"
  if name.utf8ByteSize ≥ 64 then fail "PL/pgSQL local name exceeds the 63-byte profile"
  return name

private def plOpeningLabel : Parser (Option Name) := do
  unless ← eat "<<" do return none
  let name ← plName
  expect ">>"
  return some name

/-- A raw DO or CREATE is still a statement when the procedural compiler
rejects its body. Recognize only the complete token shapes below. In
particular an arbitrary failure of the PL parser supplies no evidence. -/
inductive PLStructureError where
  | blockEnd (opening closing : Name)
  | loopEnd (opening closing : Name) (returned : Nat)
  | emptyThen (condition : Bool)
  deriving Repr, BEq

def plStructureError? (source : String) : Option PLStructureError :=
  (runComplete source fun _ => do
    let outer ← plOpeningLabel
    expect "begin"
    if let some opening := outer then
      expect "null"; expect ";"; expect "end"
      let closing ← plName
      if closing == opening then fail "matching labels"
      return .blockEnd opening closing
    if ← eat "if" then
      let test ← if ← eat "true" then pure true else do expect "false"; pure false
      expect "then"; expect ";"; expect "end"
      return .emptyThen test
    let some opening ← plOpeningLabel | fail "expected opening loop label"
    expect "loop"; expect "return"
    let n ← natural
    expect ";"; expect "end"; expect "loop"
    let closing ← plName
    if closing == opening then fail "matching labels"
    expect ";"; expect "end"
    return .loopEnd opening closing n).toOption

private def plBlockEnd (label : Option Name) : Parser Unit := do
  expect "end"
  if label.isSome then
    let t ← peek
    if t.kind != .eof && t.kind != .symbol ";" then
      let closing ← plName
      unless label == some closing do fail "closing block label must match its opening label"

private def plTarget : Parser Name := do
  match (← peek).kind with
  | .parameter (.numbered idx) =>
    let _ ← pop
    return "$" ++ toString idx
  | _ => plName

private def plRaiseOption (fuel : Nat) : Parser (PLRaiseOption × Expr) := do
  let .word key := (← pop).kind.keyword | fail "expected a RAISE option"
  let some option := PLRaiseOption.all.find? (fun o => o.keyword.toLower == key)
    | fail "unknown RAISE option"
  unless ← eat ":=" do expect "="
  return (option, ← expression fuel 0)

private def plFieldTarget : Parser (Name × Option Name) := do
  let name ← plTarget
  -- The cursor component is a PL identifier. Unquoted SQL keywords
  -- such as SELECT work here, but PL reserved words still need quotes.
  if ← eat "." then return (name,some (← plName))
  return (name,none)

/-- The scanner consumes a dot only when another PL/pgSQL identifier
follows. For example, a trailing `.*` belongs to the surrounding SQL. -/
private def plDatumSuffix : Parser (Option Name) := do
  unless ← isAt "." do return none
  let some tok := (← get).tokens[1]? | return none
  match tok.kind with
  | .word w => if plReserved.contains w then return none
  | .quoted _ => pure ()
  | _ => return none
  let _ ← pop
  return some (← plName)

/-- PL/pgSQL scans up to three components of a destination as one datum.
After the third name, any further dot or subscript belongs to the SQL
operand, just as in pl_scanner.c. Keep two-part names ambiguous until
lexical resolution. -/
private def plDatumTarget : Parser PLLoopTarget := do
  let first ← plTarget
  let some second ← plDatumSuffix | return ⟨none,first,none⟩
  let some third ← plDatumSuffix | return ⟨none,first,some second⟩
  return ⟨some first,second,some third⟩

private def plDiagnostic : Parser (PLLoopTarget × PLDiagnostic) := do
  let dest ← plDatumTarget
  unless ← eat ":=" do expect "="
  let .word key := (← pop).kind.keyword | fail "expected a PL/pgSQL diagnostic item"
  let some item := PLDiagnostic.all.find? (fun d => d.keyword == key) | fail "unknown PL/pgSQL diagnostic item"
  return (dest,item)

private def plIntoFields (fuel : Nat) : Parser (Bool × List PLLoopTarget) := do
  expect "into"
  let strict ← eat "strict"
  return (strict, ← separated plDatumTarget fuel)

private def plActuals (fuel : Nat) : Parser (List CallArgument) := do
  unless ← eat "(" do return []
  let actuals ← separated (callArgument fuel) fuel
  if actuals.any (fun | .named _ _ .arrow => true | _ => false) then fail "cursor named arguments use :="
  expect ")"
  return actuals

private def plCursorLoopRef (fuel : Nat) : Parser (Option Name × Name × List CallArgument) := do
  let (n,field) ← plFieldTarget
  let args ← plActuals fuel
  unless ← isAt "loop" do fail "expected LOOP after cursor reference"
  return (field.map (fun _ => n),field.getD n,args)

/-- PL/pgSQL expressions use the PostgreSQL PL expression parse mode. A
query tail belongs to the implicit SELECT and keeps its original spelling. -/
private def plValueOrQuery (fuel : Nat) : Parser (Expr ⊕ Query) := do
  let start ← get
  let e ← expression fuel 0
  let .word k := (← peek).kind.keyword | return .inl e
  unless ["from","where","group","having","order","limit","offset","fetch","for"].contains k do return .inl e
  let head := start.tokens.headD {kind := .eof, position := {}}
  set {start with tokens := {head with kind := .word "select"} :: start.tokens}
  return .inr (← query fuel)

/-- Extract the SQL prefix before the PL terminator. Quoted words,
literals and parenthesized or bracketed SQL are separate lexer tokens. -/
private def plPrefix (stop : Lexeme) : List LexToken → Nat → List LexToken
  | [], _ => []
  | t :: ts, depth =>
    if t.kind == .eof || (depth == 0 && (t.kind.keyword == stop || t.kind == .symbol ";")) then [] else
    let depth := if [.symbol "(", .symbol "["].contains t.kind then depth + 1
      else if [.symbol ")", .symbol "]"].contains t.kind then depth - 1 else depth
    t :: plPrefix stop ts depth

private def plUntil (terminator : Lexeme) (source : Parser α) : Parser α := do
  let st ← get
  let prefixTokens := plPrefix terminator st.tokens 0
  let rest := st.tokens.drop prefixTokens.length
  let stop :: _ := rest | fail "missing procedural query terminator"
  unless stop.kind.keyword == terminator do fail "missing procedural query terminator"
  set {st with tokens := prefixTokens ++ [{stop with kind := .eof}]}
  let q ← source
  unless (← peek).kind == .eof do fail "unexpected trailing query-loop input"
  modify fun state => {state with tokens := rest}
  return q

/-- Reuse the top-level PostgreSQL token adapter for utility commands inside
quoted and unquoted routine bodies. The lexer records character offsets;
delimiters in literal contents are never statement separators. -/
private def routineUtilityUntil {α : Type} (terminator : Lexeme) (parse : String → Except ParseError α) : Parser α := do
  let state ← get
  let start := (← peek).position.offset
  let prefixTokens := plPrefix terminator state.tokens 0
  let remaining := state.tokens.drop prefixTokens.length
  let some stop := remaining.head? | fail "missing routine command terminator"
  let text := String.ofList ((state.source.toList.drop start).take (stop.position.offset - start))
  match parse text with
  | .error e => fail e.message
  | .ok cmd => do set {state with tokens := remaining}; return cmd

private def routineUtility {α : Type} (parse : String → Except ParseError α) : Parser α :=
  routineUtilityUntil (.symbol ";") parse

private def plCondition : Parser PLCondition := do
  if ← eat "others" then return .others
  if ← eat "sqlstate" then
    let .text code := (← pop).kind | fail "expected SQLSTATE code literal"
    return .sqlstate code
  let n ← plName
  return if n == "others" then .others else .named n

private def plConditions : Nat → Parser (List PLCondition)
  | 0 => fail "PL/pgSQL condition list bound exceeded"
  | n + 1 => do
    let first ← plCondition
    if ← eat "or" then return first :: (← plConditions n)
    return [first]

private def mutationRelation (fuel : Nat) (insert : Bool := false) : Parser MutationRelation := do
  let only ← if insert then pure false else eat "only"
  let enclosed ← if only then eat "(" else pure false
  let path := (← columnIdentifier) :: (← nameTail fuel)
  if enclosed then expect ")"
  let star ← if insert || only then pure false else eat "*"
  let alias ← if ← eat "as" then some <$> columnIdentifier
    else if insert || (← isAt "set") then pure none
    else alternative (some <$> columnIdentifier) (pure none)
  return ⟨path,if only then .only else if star then .explicitDescendants else .descendants,alias⟩

private def writtenFilter (fuel : Nat) : Parser (Option MutationFilter) := do
  unless ← eat "where" do return none
  if ((← get).tokens.take 2).map (·.kind.keyword) == [.word "current",.word "of"] then
    expect "current"
    expect "of"
    return some (.currentOf (← columnIdentifier))
  return some (.predicate (← expression fuel 0))

/-- The same UPDATE and DELETE grammar is used at the top level and
inside PL/pgSQL after removal of its procedural destination. -/
private def writtenChange (fuel : Nat) : Parser MutationTree := do
  if ← eat "update" then
    let t ← mutationRelation fuel
    expect "set"
    let xs ← separated (mutationAssignment fuel) fuel
    let src ← if ← eat "from" then some <$> fromExpr fuel else pure none
    let filter ← writtenFilter fuel
    return .update t xs src filter (← returningItems fuel)
  expect "delete"
  expect "from"
  let t ← mutationRelation fuel
  let src ← if ← eat "using" then some <$> fromExpr fuel else pure none
  let filter ← writtenFilter fuel
  return .delete t src filter (← returningItems fuel)

private def nestedMutationQuery (fuel : Nat) : Parser (Query × Option SelectIntoTarget) := do
  let start ← get
  let q ← query fuel
  let afterQuery ← get
  unless ← eat "into" do return (q,none)
  let persistence ← if ← eat "unlogged" then pure IntoPersistence.unlogged else
    if (← eat "temp") || (← eat "temporary") then pure .temporary else pure .permanent
  let _ ← eat "table"
  let path := (← columnIdentifier) :: (← nameTail fuel)
  let target : ConstraintRef ← match path with
    | [n] => pure ⟨n,none,none⟩ | [ns,n] => pure ⟨n,some ns,none⟩
    | [db,ns,n] => pure ⟨n,some ns,some db⟩ | _ => fail "expected SELECT INTO target"
  let rest ← get
  set {start with tokens := start.tokens.take (start.tokens.length - afterQuery.tokens.length) ++ rest.tokens}
  return (← query fuel,some ⟨persistence,target⟩)

private def writtenInsert (fuel : Nat) : Parser WrittenInsert := do
  expect "into"
  let target ← mutationRelation fuel true
  let columns ← if ← isAt "(" then alternative (enclosedList fuel (mutationColumnTarget fuel)) (pure []) else pure []
  let overriding ← identityOverride
  let (source,intoTarget) ← if ← eat "default" then do expect "values"; pure (InsertSource.defaultValues,none)
    else do
      let (q,dest) ← nestedMutationQuery fuel
      pure (insertQuerySource q,dest)
  let conflict ← if ← eat "on" then do
    expect "conflict"
    let target ← if ← eat "on" then do expect "constraint"; pure (some (.constraint (← columnIdentifier)))
      else if ← isAt "(" then do
        let xs ← enclosedList fuel (writtenIndexKey fuel)
        let pred ← if ← eat "where" then some <$> expression fuel 0 else pure none
        pure (some (.index xs pred))
      else pure none
    expect "do"
    let a ← if ← eat "nothing" then pure WrittenConflictAction.nothing else do
      expect "update"; expect "set"
      let xs ← separated (mutationAssignment fuel) fuel
      let pred ← if ← eat "where" then some <$> expression fuel 0 else pure none
      pure (.update xs pred)
    pure (some (target,a))
    else pure none
  return ⟨target,columns,overriding,source,intoTarget,conflict,← returningItems fuel⟩

private def mutationTree : Nat → Parser MutationTree
  | 0 => fail "mutation expression nesting bound exceeded"
  | fuel+1 => do
    if ← eat "with" then
      let recursive ← eat "recursive"
      let bindings ← separated (do
        let n ← columnIdentifier
        let cols ← if ← isAt "(" then names fuel else pure []
        expect "as"
        let materialized ← if ← eat "not" then do expect "materialized"; pure (some false)
          else do if ← eat "materialized" then pure (some true) else pure none
        expect "("; let body ← mutationTree fuel; expect ")"
        let search ← if ← eat "search" then do
          let depth ← eat "depth"
          unless depth do expect "breadth"
          expect "first"; expect "by"; let keys ← separated columnIdentifier fuel
          expect "set"; pure (some (depth,keys,← columnIdentifier))
          else pure none
        let cycle ← if ← eat "cycle" then do
          let keys ← separated columnIdentifier fuel; expect "set"; let mark ← columnIdentifier
          let values ← if ← eat "to" then do
            let a ← expression fuel 0; expect "default"; let b ← expression fuel 0; pure (some (a,b))
            else pure none
          expect "using"; pure (some (keys,mark,values,← columnIdentifier))
          else pure none
        return (MutationCTE.mk n cols materialized search cycle,body)) fuel
      return .common recursive bindings (← mutationTree fuel)
    if ← eat "insert" then return .insert (← writtenInsert fuel)
    if (← isAt "update") || (← isAt "delete") then return ← writtenChange fuel
    if ← eat "merge" then
      expect "into"
      let t ← mutationRelation fuel
      expect "using"
      let src ← fromAtom fuel
      let src ← joinTail fuel src
      expect "on"
      let qual ← expression fuel 0
      return .merge t src qual (← mergeClauses fuel)
    let (q,dest) ← nestedMutationQuery fuel
    return .selectQuery q dest

/-- A query alone uses the existing query nodes. Only data-modifying
commands, including those under WITH, need a written mutation tree. -/
private def plContainsWrite : Nat → MutationTree → Bool
  | 0,_ => false
  | fuel+1,.common _ bindings body =>
    plContainsWrite fuel body || bindings.any (fun pair => plContainsWrite fuel pair.2)
  | _+1,.insert .. | _+1,.update .. | _+1,.delete .. | _+1,.merge .. => true
  | _+1,_ => false

private def routineGrammar (source : String) : Except ParseError Unit :=
  match PostgresGrammar.parse source with
  | .ok _ => .ok ()
  | .error failure =>
    let error : PostgresGrammar.LexError := match failure with
      | .lexical e => e
      | .grammatical (.syntax _ token) | .grammatical (.invalidToken token) =>
        ⟨token.startOffset, "unexpected token in PostgreSQL routine syntax"⟩
      | .grammatical .inconclusive => ⟨0, "PostgreSQL routine grammar budget exhausted"⟩
      | .grammatical (.invalidTables message) => ⟨0, message⟩
    .error (PostgresGrammar.TypedTokens.sourceError source error)

/-- Written DML and query bodies in WITH, with the pinned grammar action checks. -/
def parseMutationTree (source : String) : Except ParseError MutationTree := do
  routineGrammar source
  runComplete source mutationTree

/-- Preserve compact query and command nodes when they consume the entire
source. Cursor declarations, OPEN FOR and FOR loops share the same typed
fallback for field updates and writable CTEs. -/
private def plCursorSource (fuel : Nat) (terminator : Lexeme) : Parser PLRowSource := do
  if ← isAt "show" then return .setting (← routineUtilityUntil terminator GucParser.parse)
  let compact : Parser PLRowSource := plUntil terminator do
    if ← eat "explain" then return .plan (← explainOptions fuel) (← query fuel)
    if ← isAt "with" then
      return ← alternative ((PLRowSource.statement ∘ WithBody.query) <$> query fuel) (do
        let .withStatement cmd ← withStatement fuel | fail "expected a WITH command"
        return .withCommand cmd)
    return .statement (← withBody fuel)
  alternative compact do
    let tree ← routineUtilityUntil terminator parseMutationTree
    unless plContainsWrite fuel tree do fail "expected a data-modifying command"
    return .mutationRows tree

private def plRowAnchor : Parser (Option Name × Name) := do
  let rel ← relationName
  expect "%"
  expect "rowtype"
  return rel

private def plTypeAnchor (fuel : Nat) : Parser (List Name) := do
  let head ← plTarget
  let tail ← nameTail fuel
  expect "%"
  expect "type"
  return head :: tail

private def plCursorType (fuel : Nat) : Parser PLCursorType :=
  alternative (do
    let (schema,table) ← plRowAnchor
    return .rowType schema table)
    (alternative (.typeRef <$> plTypeAnchor fuel) (.ordinary <$> dataType fuel))

private def plainFormals (formals : List (Name × PLCursorType)) : Option (List (Name × DataType)) :=
  formals.mapM fun (n,t) => match t with
    | .ordinary dt => some (n,dt)
    | _ => none

private def plDeclarations : Nat → Parser (List PLDeclaration)
  | 0 => fail "PL/pgSQL declaration bound exceeded"
  | fuel + 1 => do
    if ← isAt "begin" then return []
    if ← eat "declare" then return ← plDeclarations fuel
    if ← isAt "<<" then
      let some n ← plOpeningLabel | fail "expected a label after DECLARE"
      return .misplacedLabel n :: (← plDeclarations fuel)
    let name ← plName
    if ← eat "alias" then
      expect "for"
      let first ← plTarget
      let parts ← nameTail fuel
      expect ";"
      return .aliasVar name (first :: parts) :: (← plDeclarations fuel)
    let scroll ← if ← eat "no" then do expect "scroll"; pure (some false) else
      if ← eat "scroll" then pure (some true) else pure none
    if ← eat "cursor" then
      let formals ← if ← eat "(" then do
        let fs ← separated (do return (← plName, ← plCursorType fuel)) fuel
        expect ")"
        pure fs
        else pure []
      unless ← eat "for" do expect "is"
      let source ← plCursorSource fuel (.symbol ";")
      expect ";"
      let rest ← plDeclarations fuel
      let some formals := plainFormals formals | return .anchoredCursor name scroll source formals :: rest
      if let .statement (.query q) := source then return .cursor name scroll q formals :: rest
      return .cursorStatement name scroll source formals :: rest
    unless scroll.isNone do fail "expected CURSOR after SCROLL"
    let constant ← eat "constant"
    let rowType ← alternative (some <$> plRowAnchor) (pure none)
    let anchored ← if rowType.isSome then pure none else alternative (some <$> plTypeAnchor fuel) (pure none)
    let written ← if rowType.isSome || anchored.isSome then pure none else some <$> (do objectTypeBounds fuel false (← simpleType fuel true))
    let coll ← if ← eat "collate" then do
      let n ← plName
      pure (some (n :: (← nameTail fuel)))
      else pure none
    let notNull ← if ← eat "not" then do expect "null"; pure true else pure false
    let initializer ← if (← isAt "default") || (← isAt ":=") || (← isAt "=") then do
      let _ ← pop
      some <$> plValueOrQuery fuel
      else pure none
    expect ";"
    if let some (schema,table) := rowType then
      let rest ← plDeclarations fuel
      if !constant && !notNull && coll.isNone && initializer.isNone then
        return .rowType name schema table :: rest
      return .rowSpecified name schema table coll constant notNull initializer :: rest
    let expr := initializer.map (fun | .inl e => e | .inr q => .scalarQuery q)
    if let some ref := anchored then
      return .typeRef name ref constant notNull expr coll :: (← plDeclarations fuel)
    let some t := written | fail "expected variable type"
    if coll.isSome || t.arrayKeyword || t.bounds.any Option.isSome || initializer.any (· matches .inr _) then
      return .specified name t coll constant notNull initializer :: (← plDeclarations fuel)
    let type := {t.base with name := t.bounds.foldl (fun nm _ => .array nm) t.base.name}
    let initializer := expr
    if type.name == .named none "record" && type.modifiers.isEmpty && !constant && !notNull && initializer.isNone then
      return .recordVar name :: (← plDeclarations fuel)
    return .scalar ⟨name, type, constant, notNull, initializer⟩ :: (← plDeclarations fuel)

private def plOrdinaryChange (body : WithBody) (into : Option (Bool × List (Name × Option Name)))
    (next : PLProgram) : PLProgram :=
  match into with
  | none => .mutation body none next
  | some (strict,targets) =>
    if targets.any (·.2.isSome) then .fieldInto body strict targets next
    else .mutation body (some (strict,targets.map Prod.fst)) next

/-- Preserve the smaller public nodes when they can express all written
clauses. Keep a grouped assignment intact even for a single target. -/
private def plCompactChange (tree : MutationTree) (into : Option (Bool × List (Name × Option Name)))
    (next : PLProgram) : Option PLProgram := do
  let (target,sets,source,filter,returning) ← match tree with
    | .update t xs src f ret => some (t,some xs,src,f,ret)
    | .delete t src f ret => some (t,none,src,f,ret)
    | _ => none
  let (schema,table) ← match target.path with
    | [name] => some (none,name)
    | [ns,name] => some (some ns,name)
    | _ => none
  let alias := target.alias
  let inheritance := target.inheritance
  let assignments ← sets.mapM fun xs => xs.mapM fun item => do
    let .single ⟨column,[]⟩ value := item | none
    return Assignment.mk column value
  if let some (.currentOf cursor) := filter then
    let simple := inheritance == .descendants && source.isNone && returning.isEmpty && into.isNone
    let clauses : PLPositionedClauses := {inheritance,source,returning,into}
    let write := match assignments with
      | some xs => if simple then PLPositionedWrite.update schema table alias xs else .updateRows schema table alias xs clauses
      | none => if simple then PLPositionedWrite.delete schema table alias else .deleteRows schema table alias clauses
    return .positioned write cursor next
  guard (inheritance == .descendants)
  let whereClause := match filter with | some (.predicate e) => some e | _ => none
  let cmd := match assignments with
    | some xs => WithBody.update {schema,table,alias,assignments := xs,fromSource := source,whereClause,returning}
    | none => .delete {schema,table,alias,usingSource := source,whereClause,returning}
  return plOrdinaryChange cmd into next

/-- Extract the procedural destination before parsing the SQL command.
Keep INSERT INTO intact. Only inspect unquoted, top-level keywords. -/
private def plChange (fuel : Nat) : Parser (PLProgram → PLProgram) := do
  let initial ← get
  let insert ← isAt "insert"
  if insert && (initial.tokens.take 2).map (·.kind.keyword) != [.word "insert",.word "into"] then
    fail "expected INSERT INTO"
  let skip := if insert then 2 else 0
  let front := initial.tokens.take skip ++ plPrefix (.word "into") (initial.tokens.drop skip) 0
  let rest := initial.tokens.drop front.length
  let into ← if rest.head?.any (·.kind.keyword == .word "into") then do
    set {initial with tokens := rest}
    let dest ← plIntoFields fuel
    modify fun s => {s with tokens := front ++ s.tokens}
    pure (some dest)
    else pure none
  let qualified := into.filter (fun dest => dest.2.any (·.blockName.isSome))
  let compact := into.map (fun (strict,ts) => (strict,ts.map fun t => (t.name,t.field)))
  if insert then
    let cmd ← withBody fuel
    if ← isAt "into" then fail "INTO specified more than once"
    if let some (strict,targets) := qualified then return PLProgram.qualifiedInto cmd strict targets
    return plOrdinaryChange cmd compact
  let tree ← writtenChange fuel
  if ← isAt "into" then fail "INTO specified more than once"
  if let some (strict,targets) := qualified then return PLProgram.mutationRows tree (.qualifiedInto strict targets)
  return fun next => (plCompactChange tree compact next).getD (.writeTree tree compact next)

/-- PL/pgSQL reads a motion expression up to FROM or IN at SQL nesting
depth zero. IN inside parentheses is part of the SQL expression. -/
private def plMotionExpr (fuel : Nat) : Parser Expr := do
  let st ← get
  let fromTokens := plPrefix (.word "from") st.tokens 0
  let inTokens := plPrefix (.word "in") st.tokens 0
  let before := st.tokens.take (min fromTokens.length inTokens.length)
  let rest := st.tokens.drop before.length
  let stop :: _ := rest | fail "expected FROM or IN after cursor count"
  unless [Lexeme.word "from", .word "in"].contains stop.kind.keyword do fail "expected FROM or IN after cursor count"
  set {st with tokens := before ++ [{stop with kind := .eof}]}
  let e ← expression fuel 0
  unless (← peek).kind == .eof do fail "unexpected trailing cursor count expression"
  modify fun state => {state with tokens := rest}
  return e

/-- The PL scanner distinguishes a datum in first position from the
start of an SQL count expression. Keep lexical frames while parsing
nested programs. Siblings reuse the original environment. -/
private structure PLFrame where
  label : Option Name
  names : List Name
  scalars : List Name

private def plKnownScalar (ty : DataType) : Bool :=
  -- A catalog-defined type can be a composite. A declared array is a
  -- scalar PL datum even when its element is a composite.
  match ty.name with
  | .named .. => false
  | _ => true

private structure PLInput where
  parse : String → Except ParseError Statement
  frames : List PLFrame

private def PLInput.declare (env : PLInput) (label : Option Name) (ds : List PLDeclaration) : PLInput :=
  let names := ds.filterMap fun
    | .misplacedLabel _ => none
    | .scalar d => some d.name
    | .specified n .. | .aliasVar n .. | .rowType n .. | .recordVar n | .typeRef n ..
    | .cursorStatement n .. | .cursor n .. | .rowSpecified n .. | .anchoredCursor n .. => some n
  let scalars := ds.filterMap fun
    | .scalar d => if plKnownScalar d.type then some d.name else none
    | .specified n t .. => if plKnownScalar t.base || t.arrayKeyword || !t.bounds.isEmpty then some n else none
    | .cursorStatement n .. | .cursor n .. | .anchoredCursor n .. => some n
    | _ => none
  {env with frames := ⟨label,names,scalars⟩ :: env.frames}

private def plMotionName : Lexeme → Option Name
  | .word n => if plReserved.contains n then none else some n
  | .quoted n => some n
  | .parameter (.numbered i) => some ("$" ++ toString i)
  | _ => none

private def PLInput.startsDatum (env : PLInput) (tokens : List LexToken) : Bool := Id.run do
  let some first := tokens.head? >>= fun t => plMotionName t.kind | return false
  -- As in plpgsql_ns_lookup, a scalar cannot supply a field. Continue
  -- looking for a matching label or an enclosing record in that case.
  if !tokens[1]?.any (·.kind == .symbol ".") then
    return env.frames.any (fun f => f.names.contains first)
  let some second := tokens[2]? >>= fun t => plMotionName t.kind | return false
  let field := tokens[3]?.any (·.kind == .symbol ".")
  return env.frames.any fun f =>
    (f.names.contains first && !f.scalars.contains first) ||
    (f.label == some first && f.names.contains second && (!field || !f.scalars.contains second))

private def plCursorMotion (env : PLInput) (fuel : Nat) : Parser (Option PLCursorMotion) := do
  if ← eat "next" then return some .next
  if ← eat "prior" then return some .prior
  if ← eat "first" then return some .first
  if ← eat "last" then return some .last
  if ← eat "absolute" then return some (.absolute (← plMotionExpr fuel))
  if ← eat "relative" then return some (.relative (← plMotionExpr fuel))
  let forward ← eat "forward"
  if forward || (← eat "backward") then
    if ← eat "all" then return some (.many forward none)
    if (← isAt "from") || (← isAt "in") then return some (if forward then .next else .prior)
    return some (.many forward (some (← plMotionExpr fuel)))
  if ← eat "all" then return some (.many true none)
  -- read_fetch_direction treats a leading datum as a bare cursor, even
  -- when SQL could also parse a call beginning with that name. Otherwise
  -- try the entire count through FROM/IN, restoring bare cursor syntax
  -- when there is no such expression.
  if (← isAt "from") || (← isAt "in") || env.startsDatum (← get).tokens then return none
  alternative (do return some (.many true (some (← plMotionExpr fuel)))) (pure none)

/-- Retain only independently excluded SQL. An unsupported typed query can
still have a raw derivation and must continue to its ordinary parser. -/
private def rejectedSqlBefore (stop : Lexeme) : Parser String := do
  let st ← get
  let first ← peek
  let prefixTokens := plPrefix stop st.tokens 0
  let rest := st.tokens.drop prefixTokens.length
  let tok :: _ := rest | fail "missing embedded SQL delimiter"
  unless tok.kind.keyword == stop do fail "missing embedded SQL delimiter"
  let sql := (String.ofList ((st.source.toList.drop first.position.offset).take
    (tok.position.offset - first.position.offset))).trimAscii.toString
  unless (PostgresGrammar.exclude? .default sql).isSome do fail "no source-bound SQL grammar exclusion"
  set {st with tokens := rest}
  return sql

private def plBranch (value : Expr ⊕ Query) (yes no next : PLProgram) : PLProgram :=
  match value with | .inl e => .branch e yes no next | .inr q => .branchQuery q yes no next

private def plPlainSelect (q : Query) : Option (List Expr × Option Expr) := do
  let .select s := q.body | none
  guard (q == {body := .select s} && s.source.isNone && !s.distinct && s.distinctOn.isEmpty &&
    s.groupBy.isEmpty && s.having.isNone)
  let values ← s.items.mapM fun | .expression e none => some e | _ => none
  return (values, s.whereClause)

private def plSelectInto (fuel : Nat) : Parser (Query × Bool × List PLLoopTarget) := do
  let st ← get
  let prefixTokens := plPrefix (.word "into") st.tokens 0
  set {st with tokens := st.tokens.drop prefixTokens.length}
  let (strict, targets) ← plIntoFields fuel
  modify fun state => {state with tokens := prefixTokens ++ state.tokens}
  return (← query fuel, strict, targets)

/-- In RETURN QUERY, SELECT INTO is SQL table creation, including when the
relation name is also a PL variable. Resolve its placement with the raw grammar. -/
private def plReturnInto? : Parser (Option (SelectIntoTarget × Query)) := do
  let st ← get
  let body := plPrefix (.symbol ";") st.tokens 0
  unless body.any (·.kind.keyword == .word "into") do return none
  let rest := st.tokens.drop body.length
  let some stop := rest.head? | fail "missing RETURN QUERY terminator"
  let start := (← peek).position.offset
  let text := String.ofList ((st.source.toList.drop start).take (stop.position.offset - start))
  let some (target,stripped) := SelectIntoParser.detach text | return none
  let .ok q := runComplete stripped query | fail "unsupported query in RETURN QUERY SELECT INTO"
  set {st with tokens := rest}
  return some (target,q)

private def treeTokens : PostgresGrammar.GrammarTree → List PostgresGrammar.Token
  | .terminal t => [t]
  | .rule _ sons => sons.flatMap treeTokens

private def productionTokens (grammar : PostgresGrammar.Grammar) (symbol : Nat) : PostgresGrammar.GrammarTree → List (List PostgresGrammar.Token)
  | .terminal _ => []
  | .rule prod children =>
    if grammar.productions[prod]?.any (·.lhs == symbol) then
      [children.flatMap treeTokens]
    else children.flatMap (productionTokens grammar symbol)

/-- The pinned stmtmulti grammar delimits commands even when their bodies contain
nested SQL-standard blocks, dollar strings, semicolons or multibyte characters. -/
private def quotedCommands (text : String) : Except ParseError (List String) := do
  let .ok parsed := PostgresGrammar.parse text | throw ⟨{},"expected a SQL statement list"⟩
  let some (_,symbol) := PostgresGrammar.Generated.nonterminals.find? (·.1 == "toplevel_stmt")
    | throw ⟨{},"missing PostgreSQL toplevel_stmt symbol"⟩
  let mut commands := #[]
  for tokens in productionTokens PostgresGrammar.Generated.grammar symbol parsed.grammatical.tree do
    if let some first := tokens.head? then
      let some last := tokens.getLast? | throw ⟨{},"missing final SQL body token"⟩
      let some command := String.fromUTF8? (text.toUTF8.extract first.startOffset last.endOffset)
        | throw ⟨{},"invalid SQL body byte span"⟩
      commands := commands.push command
  return commands.toList

/-- SPI accepts a statement list. Preserve each typed child in source
order, splitting at PostgreSQL reductions rather than semicolon bytes. -/
def dynamicCommands? (sql : String) : Option PLCommand := do
  guard (sql.contains ';')
  let texts ← (quotedCommands sql).toOption
  let first :: tail := texts | none
  guard (PostgresGrammar.routineBodyError? sql).isNone
  let parseOne := fun text => (runComplete text withBody).toOption
  let some last := tail.getLast? | return .template (← parseOne first)
  return .batch (← parseOne first) (← tail.dropLast.mapM parseOne) (← parseOne last)

private def plCommand (fuel : Nat) : Parser PLCommand := do
  let value ← expression fuel 0
  if let .literal (.text sql) := value then
    if let .ok body := runComplete sql withBody then
      if (PostgresGrammar.routineBodyError? sql).isNone then return .template body
    if let some parsed := dynamicCommands? sql then return parsed
  return .runtime value

private def plUsing (fuel : Nat) : Parser (List Expr) := do
  if ← eat "using" then separated (expression fuel 0) fuel else pure []

private def plDestination (fuel : Nat) : Parser PLDestination := do
  let (strict,fields) ← plIntoFields fuel
  if fields.any (·.blockName.isSome) then return .qualifiedInto strict fields
  if fields.any (·.field.isSome) then return .intoFields strict (fields.map fun t => (t.name,t.field))
  return .into strict (fields.map (·.name))

/-- Ignore the SQL introducer in INSERT INTO or MERGE INTO, including
when the command follows a WITH clause. plPrefix already skips nested
queries, subscripts, strings and quoted identifiers. -/
private def plBeforeDestination (tokens : List LexToken) : List LexToken :=
  let first := plPrefix (.word "into") tokens 0
  let rest := tokens.drop first.length
  if first.getLast?.any (fun t => [Lexeme.word "insert",.word "merge"].contains t.kind.keyword) &&
      rest.head?.any (·.kind.keyword == .word "into") then
    first ++ rest.take 1 ++ plPrefix (.word "into") (rest.drop 1) 0
  else first

private def plMutationRows (fuel : Nat) (returning : Bool) : Parser (PLProgram → PLProgram) := do
  let dest ← if returning then pure PLDestination.returnRows else do
    let st ← get
    let front := plBeforeDestination st.tokens
    let rest := st.tokens.drop front.length
    if rest.head?.any (·.kind.keyword == .word "into") then
      set {st with tokens := rest}
      let dest ← plDestination fuel
      modify fun s => {s with tokens := front ++ s.tokens}
      let tokens := (← get).tokens
      if (tokens.drop (plBeforeDestination tokens).length).head?.any (·.kind.keyword == .word "into") then
        fail "INTO specified more than once"
      pure dest
    else pure PLDestination.discard
  let tree ← plUntil (.symbol ";") (mutationTree fuel)
  unless plContainsWrite fuel tree do fail "expected a data-modifying command"
  return fun next => .mutationRows tree dest next

private def plQueryReturn (fuel : Nat) : Parser (PLProgram → PLProgram) := do
  if let some (target,q) ← plReturnInto? then
    return fun next => .returnIntoRelation target q next
  let q ← plUntil (.symbol ";") (query fuel)
  if let some ([value], condition) := plPlainSelect q then return fun next => .returnQuery value condition next
  return fun next => .returnRows q next

private def plQueryInto (fuel : Nat) : Parser (PLProgram → PLProgram) := do
  let (q, strict, refs) ← plSelectInto fuel
  if ← isAt "into" then fail "INTO specified more than once"
  unless ← isAt ";" do fail "unexpected trailing SELECT INTO input"
  if refs.any (·.blockName.isSome) then return PLProgram.qualifiedInto (.query q) strict refs
  if refs.any (·.field.isSome) then return PLProgram.fieldInto (.query q) strict (refs.map fun t => (t.name,t.field))
  let targets := refs.map (·.name)
  if let some (values, predicate) := plPlainSelect q then
    return fun next => .selectInto values strict targets predicate next
  return fun next => .intoRows q strict targets next

private def plExecution (fuel : Nat) : Parser (PLCommand × List Expr × PLDestination) := do
  let cmd ← plCommand fuel
  if ← isAt "into" then
    let dest ← plDestination fuel
    return (cmd, ← plUsing fuel, dest)
  let args ← plUsing fuel
  if ← isAt "into" then
    return (cmd, args, ← plDestination fuel)
  return (cmd, args, .discard)

private inductive PLForHeader where
  | dynamic (targets : List Name) (cmd : PLCommand) (args : List Expr)
  | rejected (targets : List Name) (source : String)
  | rows (targets : List PLLoopTarget) (source : PLRowSource)
  | plan (targets : List Name) (options : List ExplainOption) (q : Query)
  | query (targets : List Name) (q : Query)
  | cursor (recordName : Name) (blockName : Option Name) (cursor : Name) (args : List CallArgument)
  | range (name : Name) (reverse : Bool) (lo hi : Expr) (step : Option Expr)

private def populateClause : Parser Bool := do
  unless ← eat "with" do return true
  let skip ← eat "no"
  expect "data"
  return !skip

private def intoDestination (fuel : Nat) : Parser (Bool × IntoDestination) := do
  expect "create"
  let persistence ← createPersistence
  let mv ← eat "materialized"
  if mv then expect "view" else expect "table"
  let guarded ← eat "if"
  if guarded then expect "not"; expect "exists"
  let target ← match ← indexQualified fuel with
    | [n] => pure (ConstraintRef.mk n none none)
    | [sc,n] => pure ⟨n,some sc,none⟩
    | [db,sc,n] => pure ⟨n,some sc,some db⟩
    | _ => fail "expected a table name with at most a database and schema qualifier"
  let aliases ← optionalNames fuel
  let accessMethod ← if ← eat "using" then some <$> columnIdentifier else pure none
  let options ← if ← eat "with" then enclosedList fuel viewRelOption else pure []
  let o ← tableTail fuel {}
  expect "as"
  return (mv,⟨target,persistence,guarded,aliases,accessMethod,options,o.withoutOids,o.onCommit,o.tablespace⟩)

private def executeInto (fuel : Nat) : Parser ExecuteInto := do
  let (mv,d) ← intoDestination fuel
  if mv then fail "expected TABLE for AS EXECUTE"
  expect "execute"
  let prepared ← columnIdentifier
  let args ← executeArgs fuel
  return ⟨d.target,d.persistence,d.guarded,d.aliases,d.accessMethod,d.storage,d.withoutOids,d.onCommit,
    d.tablespace,prepared,args,← populateClause⟩

private def queryInto (fuel : Nat) : Parser Statement := do
  let (mv,d) ← intoDestination fuel
  let q ← query fuel
  let data ← populateClause
  if d.target.database.isNone && d.persistence == .permanent && d.accessMethod.isNone && d.storage.isEmpty &&
      !d.withoutOids && d.onCommit.isNone && d.tablespace.isNone then
    return .materialization (.create mv d.guarded d.target.schema d.target.name d.aliases q data)
  return .queryInto ⟨d,mv,q,data,none⟩

private def materialization (_fuel : Nat) : Parser MaterializationDDL := do
  if ← eat "refresh" then
    expect "materialized"; expect "view"
    let concurrent ← eat "concurrently"
    let (ns,n) ← relationName
    return .refresh concurrent ns n (← populateClause)
  fail "expected REFRESH MATERIALIZED VIEW"



private def plDirectives : Nat → Parser (List PLDirective)
  | 0 => fail "PL/pgSQL compiler option bound exceeded"
  | n + 1 => do
    unless ← eat "#" do return []
    let d ← if ← eat "variable_conflict" then do
      let m ← if ← eat "error" then pure PLConflict.error else if ← eat "use_variable" then pure .useVariable
        else do expect "use_column"; pure .useColumn
      pure (PLDirective.variableConflict m)
    else if ← eat "print_strict_params" then do
      let m ← plName
      pure (if m == "on" || m == "off" then .printStrictParams (m == "on") else .invalidStrictParams m)
    else do expect "option"; expect "dump"; pure .dump
    return d :: (← plDirectives n)

mutual
private def plKeyConstraint (fuel : Nat) : Parser PLKeyConstraint := do
  expect "alter"; expect "table"
  let (schema,n) ← relationName
  expect "add"
  let label ← if ← eat "constraint" then some <$> columnIdentifier else pure none
  let key ← if ← eat "unique" then TableConstraint.unique <$> names fuel else do
    expect "primary"; expect "key"; pure (.primaryKey (← names fuel))
  return ⟨⟨schema,n⟩,label,key⟩

private def plSequence (embedded : PLInput) : Nat → Parser PLProgram
  | 0 => fail "PL/pgSQL block nesting bound exceeded"
  | fuel + 1 => do
    if (← isAt "exception") || (← isAt "when") then return .done
    if (← isAt "end") || (← isAt "else") || (← isAt "elsif") || (← isAt "elseif") then return .done
    let tokens := (← get).tokens
    if tokens[1]?.any (·.kind == .symbol "[") ||
        (tokens[1]?.any (·.kind == .symbol ".") &&
          tokens[3]?.any (fun t => t.kind == .symbol "[" || t.kind == .symbol ".")) then
      if invalidQualifiedHead (← peek) then fail "array assignment target requires a column identifier"
      let n ← plTarget
      let steps ← assignmentSteps fuel
      if steps.any (· matches .star) then fail "a composite wildcard is not an assignment target"
      unless ← eat ":=" do expect "="
      let e ← expression fuel 0
      expect ";"
      let next ← plSequence embedded fuel
      return match steps with
        | [.subscripts xs] => .assignSubscript n none xs e next
        | [.field f, .subscripts xs] => .assignSubscript n (some f) xs e next
        | _ => .assignPath ⟨n,steps⟩ e next
    if tokens[1]?.any (·.kind == .symbol ".") && tokens[3]?.any (fun t => t.kind == .symbol ":=" || t.kind == .symbol "=") then
      let n ← plTarget
      expect "."
      let field ← identifier
      let _ ← pop
      let value ← plValueOrQuery fuel
      expect ";"
      let next ← plSequence embedded fuel
      return match value with | .inl e => .assignField n field e next | .inr q => .assignQuery n (some field) q next
    if tokens[1]?.any (fun t => t.kind == .symbol ":=" || t.kind == .symbol "=") then
      -- PostgreSQL also parses the SQL assignment target as ColId. PL/pgSQL
      -- declarations alone admit additional unquoted SQL keywords.
      if invalidQualifiedHead (← peek) then fail "assignment target requires a PostgreSQL column identifier"
      let name ← plTarget
      let _ ← pop
      let value ← plValueOrQuery fuel
      expect ";"
      let next ← plSequence embedded fuel
      return match value with | .inl e => .assign name e next | .inr q => .assignQuery name none q next
    if (← isAt "grant") || (← isAt "revoke") then
      let cmd ← routineUtility ObjectPrivilegeParser.parse
      expect ";"
      return .sqlStatement (.privileges cmd) (← plSequence embedded fuel)
    if ((← isAt "alter") || (← isAt "create") || (← isAt "drop")) &&
        tokens[1]?.any (·.kind == .word "tablespace") then
      let cmd ← routineUtility TablespaceParser.parse
      expect ";"
      return .sqlStatement (.tablespace cmd) (← plSequence embedded fuel)
    if (← isAt "import") || ((← isAt "create") && tokens[1]?.any (fun t => [Lexeme.word "foreign", .word "function", .word "procedure", .word "or", .word "extension", .word "operator", .word "aggregate", .word "cast"].contains t.kind)) ||
        ((← isAt "alter") && tokens[1]?.any (·.kind == .word "extension")) then
      let state ← get
      let parsed ← (some <$> routineUtility embedded.parse) <|> pure none
      if let some cmd := parsed then
        expect ";"
        let next ← plSequence embedded fuel
        match cmd with
        | .routine r =>
          if let .plpgsql b := r.body then return .installRoutine r.plHeader b next
          let some b := r.body.sql? | fail "expected a typed nested routine"
          return .sqlStatement (.sqlRoutine r.plHeader b) next
        | .routineDeclaration d =>
          unless (d.languages == ["c"] || d.languages == ["internal"]) &&
              d.sources.length == 1 && d.parsedBody.isNone do
            fail "expected a single external routine declaration"
          let h : PLRoutineHeader := ⟨d.name,d.schema,d.arguments,d.result,d.replace,d.properties,
            d.typeColumns,d.writtenTypes,d.defaults⟩
          return .sqlStatement (.linkRoutine h d.clauses) next
        | .conversionDDL c => return .sqlStatement (.conversion c) next
        | .foreignTable x => return .sqlStatement (.foreignTable x) next
        | .extensionDDL x => return .sqlStatement (.extension x) next
        | .catalogObject x => return .sqlStatement (.catalog x) next
        | .callableDefinition x => return .sqlStatement (.callable x) next
        | _ => fail "expected a nested definition"
      set state
    if ← isAt "deallocate" then
      let .prepared (.deallocate n) ← statement fuel | fail "expected DEALLOCATE"
      expect ";"
      return .sqlStatement (.deallocate n) (← plSequence embedded fuel)
    if (← isAt "create") || (← isAt "drop") || (← isAt "refresh") || (← isAt "truncate") ||
        (← isAt "analyze") || (← isAt "analyse") || (← isAt "vacuum") then
      let cmd ← if ← isAt "truncate" then PLSQLStatement.truncate <$> routineUtility TruncateParser.parse
        else if (← isAt "analyze") || (← isAt "analyse") || (← isAt "vacuum") then
          PLSQLStatement.maintenance <$> routineUtility MaintenanceParser.parse
        else if ← isAt "refresh" then PLSQLStatement.materialization <$> materialization fuel
        else do
          match ← alternative (queryInto fuel) (statement fuel) with
          | .view (.drop ns n guard cascade) => pure (.dropView ns n guard cascade)
          | .view (.define d) => pure (.view d)
          | .view (.create sc n aliases q) => pure (.view ⟨sc,n,aliases,q,false,false,.permanent,[],none,none⟩)
          | .createIndex cmd => pure (.index cmd)
          | .createTable c => pure (.table (.create c))
          | .dropTable n guard cascade => pure (.table (.drop n guard cascade))
          | .materialization cmd => pure (.materialization cmd)
          | .queryInto cmd => pure (.queryInto cmd)
          | _ => fail "expected an embedded relation command"
      expect ";"
      return .sqlStatement cmd (← plSequence embedded fuel)
    if (← isAt "merge") || (← isAt "alter") || (← isAt "set") then
      let cmd ← if ← isAt "set" then PLSQLStatement.setting <$> routineUtility GucParser.parse else
        alternative (PLSQLStatement.key <$> plKeyConstraint fuel) do
        match ← statement fuel with
        | .merge m => pure (.merge m)
        | .alterTable n actions => pure (.alterTable n actions)
        | _ => fail "expected MERGE or ALTER TABLE"
      expect ";"
      return .sqlStatement cmd (← plSequence embedded fuel)
    if ← eat "comment" then
      expect "on"
      let kind ← if ← eat "function" then pure LabelRoutineKind.function else if ← eat "procedure" then pure .procedure
        else if ← eat "aggregate" then pure .aggregate else do expect "routine"; pure .routine
      let .routine k ns args ordered ← routineReference fuel kind | fail "expected a routine identity"
      expect "is"
      let value ← if ← eat "null" then pure none else do
        let .text v := (← pop).kind | fail "expected comment text or NULL"
        pure (some v)
      expect ";"
      return .routineComment ⟨k,ns,args,ordered,value⟩ (← plSequence embedded fuel)
    if (← isAt "insert") || (← isAt "update") || (← isAt "delete") then
      let command ← alternative (do
        let cmd ← plChange fuel
        unless ← isAt ";" do fail "unexpected trailing mutation input"
        return cmd) (plMutationRows fuel false)
      expect ";"
      return command (← plSequence embedded fuel)
    if ← eat "call" then
      let cmd ← procedureInvocation fuel
      expect ";"
      return .procedureCall cmd (← plSequence embedded fuel)
    if ← eat "do" then
      let language ← eat "language"
      if language then
        unless ← eat "plpgsql" do fail "nested DO requires built-in plpgsql"
      let .text sql := (← pop).kind | fail "expected PL/pgSQL body literal"
      if !language && (← eat "language") then
        unless ← eat "plpgsql" do fail "nested DO requires built-in plpgsql"
      expect ";"
      let .ok nested := runComplete sql (fun _ => plBlock ⟨embedded.parse,[⟨none,["found"],["found"]⟩]⟩ fuel)
        | fail "invalid nested DO body"
      return .anonymous nested (← plSequence embedded fuel)
    if (← isAt "commit") || (← isAt "rollback") then
      let commit ← eat "commit"
      unless commit do expect "rollback"
      let chain ← if ← eat "and" then do
        let yes := !(← eat "no")
        expect "chain"
        pure (some yes)
      else pure none
      expect ";"
      return .transaction commit chain (← plSequence embedded fuel)
    if ← eat "case" then
      let subject ← if ← isAt "when" then pure none else some <$> expression fuel 0
      unless ← isAt "when" do fail "expected procedural CASE WHEN"
      let arms ← plCaseArms embedded fuel
      expect "end"
      expect "case"
      expect ";"
      return .caseStmt subject arms (← plSequence embedded fuel)
    if ← eat "execute" then
      let (cmd, args, dest) ← plExecution fuel
      expect ";"
      return .executeSQL cmd args dest (← plSequence embedded fuel)
    if (← isAt "open") || (← isAt "close") then
      let opening ← eat "open"
      unless opening do expect "close"
      let (name,field) ← plFieldTarget
      if opening then
        let scroll ← if ← eat "no" then do expect "scroll"; pure (some false) else
          if ← eat "scroll" then pure (some true) else pure none
        if ← eat "for" then
          if ← eat "execute" then
            let cmd ← plCommand fuel
            let args ← plUsing fuel
            expect ";"
            let next ← plSequence embedded fuel
            if let some f := field then return .qualifiedCursor name f (.openFor scroll (.dynamic cmd args)) next
            return .openExecute name scroll cmd args next
          let source ← plCursorSource fuel (.symbol ";")
          expect ";"
          let next ← plSequence embedded fuel
          if let some f := field then return .qualifiedCursor name f (.openFor scroll source) next
          if let .statement (.query q) := source then return .openQuery name scroll q next
          return .openRows name scroll source next
        unless scroll.isNone do fail "OPEN SCROLL requires FOR"
      let args ← if opening then plActuals fuel else pure []
      expect ";"
      let action := if !opening then PLCursorAction.closeCursor else if args.isEmpty then .openCursor else .openWith args
      let next ← plSequence embedded fuel
      if let some f := field then return .qualifiedCursor name f (.action action) next
      return .cursorAction name action next
    if (← isAt "fetch") || (← isAt "move") then
      let moving ← eat "move"
      unless moving do expect "fetch"
      let direction ← plCursorMotion embedded fuel
      unless ← eat "from" do
        if direction.isSome then expect "in" else let _ ← eat "in"; pure ()
      let motion := direction.getD .next
      let (name,field) ← plFieldTarget
      let action ← if moving then pure (.move motion) else do
        expect "into"
        let targets ← separated plDatumTarget fuel
        if targets.any (·.blockName.isSome) then pure (.fetchQualified motion targets)
        else if targets.any (·.field.isSome) then pure (.fetchFields motion (targets.map fun t => (t.name,t.field)))
        else pure (.fetch motion (targets.map (·.name)))
      expect ";"
      let next ← plSequence embedded fuel
      if let some f := field then return .qualifiedCursor name f (.action action) next
      return .cursorAction name action next
    if ← eat "get" then
      let stacked ← eat "stacked"
      unless stacked do let _ ← eat "current"; pure ()
      expect "diagnostics"
      let entries ← separated plDiagnostic fuel
      expect ";"
      let next ← plSequence embedded fuel
      if entries.any (·.1.blockName.isSome) then return .qualifiedDiagnostics stacked entries next
      if entries.any (·.1.field.isSome) then
        return .diagnosticFields stacked (entries.map fun (t,item) => ((t.name,t.field),item)) next
      return .diagnostics stacked (entries.map fun (t,item) => (t.name,item)) next
    if (← isAt "<<") || (← isAt "while") || (← isAt "loop") || (← isAt "for") || (← isAt "foreach") then
      let label ← plOpeningLabel
      if let some n := label then
        if (← isAt "declare") || (← isAt "begin") then
          let ds ← if ← eat "declare" then plDeclarations fuel else pure []
          expect "begin"
          let scope := embedded.declare label ds
          let body ← plSequence scope fuel
          let handlers ← if ← eat "exception" then some <$> plHandlers scope fuel else pure none
          plBlockEnd label
          expect ";"
          let inside := handlers.elim body (fun hs => .handled [] body hs .done)
          return .namedBlock n ds inside (← plSequence embedded fuel)
      let arrayLoop ← if ← eat "foreach" then do
        let dest ← plDatumTarget
        let more ← if ← eat "," then separated plDatumTarget fuel else pure []
        let slice ← if ← eat "slice" then natural else pure 0
        if slice > 2147483647 then fail "FOREACH slice exceeds a PostgreSQL integer"
        expect "in"
        expect "array"
        pure (some (dest, more, slice, ← expression fuel 0))
        else pure none
      let forHeader ← if arrayLoop.isNone && (← eat "for") then do
        let refs ← separated plDatumTarget fuel
        let fields := refs.any (·.field.isSome)
        let targets := refs.map (·.name)
        expect "in"
        -- MERGE is also a legal cursor name and range expression.
        let mergeInto := ((← get).tokens.take 2).map (·.kind.keyword) == [.word "merge",.word "into"]
        if (← isAt "insert") || (← isAt "update") || (← isAt "delete") || mergeInto || (← isAt "show") then
          pure (some (PLForHeader.rows refs (← plCursorSource fuel (.word "loop"))))
        else if ← eat "execute" then
          let cmd ← plCommand fuel
          let args ← plUsing fuel
          pure (some (if fields then PLForHeader.rows refs (.dynamic cmd args) else .dynamic targets cmd args))
        else if ← eat "explain" then
          let opts ← explainOptions fuel
          let q ← plUntil (.word "loop") (query fuel)
          pure (some (if fields then .rows refs (.plan opts q) else .plan targets opts q))
        else
          let rowQuery ← if ← queryStart then alternative (some <$> plUntil (.word "loop") (query fuel)) (pure none) else pure none
          let cte ← if rowQuery.isNone && (← isAt "with") then
            alternative (some <$> plCursorSource fuel (.word "loop")) (pure none) else pure none
          let rejected ← if rowQuery.isNone && cte.isNone && (← queryStart) then
            alternative (some <$> rejectedSqlBefore (.word "loop")) (pure none) else pure none
          let cursor ← if rowQuery.isNone then alternative (some <$> plCursorLoopRef fuel) (pure none) else pure none
          if let some source := cte then pure (some (.rows refs source)) else
          if let some sql := rejected then do
            if refs.any (·.blockName.isSome) then fail "invalid SQL for a block-qualified loop target"
            pure (some (.rejected targets sql))
          else if let some q := rowQuery then
            pure (some (if fields then .rows refs (.statement (.query q)) else .query targets q)) else
            if fields then fail "expected a row-producing SQL source for a qualified loop target" else
            if let some (blockName, n, args) := cursor then do
              let [recordName] := targets | fail "cursor FOR requires one record target"
              pure (some (.cursor recordName blockName n args))
            else do
              let [indexName] := targets | fail "integer FOR requires one loop variable"
              let reverse ← eat "reverse"
              let first ← expression fuel 0
              expect ".."
              let last ← expression fuel 0
              let step ← if ← eat "by" then some <$> expression fuel 0 else pure none
              pure (some (.range indexName reverse first last step))
        else pure (none : Option PLForHeader)
      let condition ← if forHeader.isSome || arrayLoop.isSome then pure none else
        if ← eat "while" then some <$> expression fuel 0 else pure none
      expect "loop"
      let introduced := match forHeader with
        | some (.range n ..) | some (.cursor n ..) => [n]
        | _ => []
      let scalars := if forHeader matches some (.range ..) then introduced else []
      let body ← plSequence {embedded with frames := ⟨label,introduced,scalars⟩ :: embedded.frames} fuel
      expect "end"
      expect "loop"
      unless ← isAt ";" do
        let closing ← plName
        unless label == some closing do fail "closing loop label must match its opening label"
      expect ";"
      let next ← plSequence embedded fuel
      if let some (dest, more, slice, array) := arrayLoop then
        let targets := dest :: more
        if targets.any (·.blockName.isSome) then return .forQualifiedEach label targets slice array body next
        if targets.any (·.field.isSome) then
          return .forEachTargets label (targets.map fun t => (t.name,t.field)) slice array body next
        return .forEach label dest.name slice array body next (more.map (·.name))
      if let some (.rows targets source) := forHeader then
        if targets.any (·.blockName.isSome) then return .forQualifiedRows label targets source body next
        return .forRows label (targets.map fun t => (t.name,t.field)) source body next
      if let some (.dynamic ns cmd args) := forHeader then return .forExecute label ns cmd args body next
      if let some (.cursor recordName blockName cursor args) := forHeader then
        if let some n := blockName then return .forQualifiedCursor label recordName n cursor body next args
        return .forCursor label recordName cursor body next args
      if let some (.rejected targets sql) := forHeader then return .rejectedForQuery label targets sql body next
      if let some (.plan targets opts q) := forHeader then return .forExplain label targets opts q body next
      if let some (.query targets q) := forHeader then return .forQuery label targets q body next
      if let some (.range indexName reverse first last step) := forHeader then
        return .forRange label indexName reverse first last step body next
      return .loopStmt label condition body next
    if (← isAt "exit") || (← isAt "continue") then
      let continuing ← eat "continue"
      unless continuing do expect "exit"
      let target ← if (← isAt ";") || (← isAt "when") then pure none else some <$> plName
      let condition ← if ← eat "when" then some <$> expression fuel 0 else pure none
      expect ";"
      return .transfer continuing target condition (← plSequence embedded fuel)
    if ← eat "declare" then
      let decls ← plDeclarations fuel
      expect "begin"
      let scope := embedded.declare none decls
      let body ← plSequence scope fuel
      let handlers ← if ← eat "exception" then some <$> plHandlers scope fuel else pure none
      expect "end"
      expect ";"
      let next ← plSequence embedded fuel
      return match handlers with | some hs => .handled decls body hs next | none => .declared decls body next
    if ← eat "null" then
      expect ";"
      return .skip (← plSequence embedded fuel)
    if ← eat "raise" then
      if ← eat ";" then return .rethrow (← plSequence embedded fuel)
      let token ← peek
      let level := [PLSeverity.debug, .log, .info, .notice, .warning, .exception].find?
        (fun level => token.kind.keyword == .word level.keyword.toLower)
      if level.isSome then let _ ← pop; pure ()
      let form ← if let .text message := (← peek).kind then do
        let _ ← pop
        let args ← if ← eat "," then separated (expression fuel 0) fuel else pure []
        pure (PLRaiseForm.format message args)
        else if ← eat "sqlstate" then do
          let .text code := (← pop).kind | fail "expected a SQLSTATE code literal"
          pure (.sqlstate code)
        else if ← isAt "using" then pure .optionsOnly
        else pure (.named (← plName))
      let options ← if ← eat "using" then separated (plRaiseOption fuel) fuel else pure []
      expect ";"
      let next ← plSequence embedded fuel
      if let .format message args := form then
        if options.isEmpty then return .raiseMessage (level.getD .exception) message args next
      return .raiseStructured (level.getD .exception) form options next
    if ← eat "assert" then
      let condition ← expression fuel 0
      let message ← if ← eat "," then some <$> expression fuel 0 else pure none
      expect ";"
      return .assertion condition message (← plSequence embedded fuel)
    if ← eat "return" then
      if ← eat "next" then
        if ← eat ";" then return .returnNextOutputs (← plSequence embedded fuel)
        let value ← expression fuel 0
        expect ";"
        return .returnNext value (← plSequence embedded fuel)
      if ← eat "query" then
        if ← eat "execute" then
          let cmd ← plCommand fuel
          let args ← plUsing fuel
          expect ";"
          return .executeSQL cmd args .returnRows (← plSequence embedded fuel)
        let command ← alternative (plQueryReturn fuel) (plMutationRows fuel true)
        expect ";"
        return command (← plSequence embedded fuel)
      unless ← isAt ";" do
        let value ← plValueOrQuery fuel
        expect ";"
        let next ← plSequence embedded fuel
        return match value with | .inl e => .returnValue e next | .inr q => .returnSource q next
      expect ";"
      return .returnVoid (← plSequence embedded fuel)
    if ← eat "begin" then
      let body ← plSequence embedded fuel
      let handlers ← if ← eat "exception" then some <$> plHandlers embedded fuel else pure none
      expect "end"
      expect ";"
      let next ← plSequence embedded fuel
      return match handlers with | some hs => .handled [] body hs next | none => .block body next
    if ← eat "if" then
      let condition ← plValueOrQuery fuel
      expect "then"
      let yes ← plSequence embedded fuel
      let no ← plElseArm embedded fuel
      expect "end"
      expect "if"
      expect ";"
      return plBranch condition yes no (← plSequence embedded fuel)
    if (← isAt "select") || (← isAt "with") then
      let command ← alternative (plQueryInto fuel) (plMutationRows fuel false)
      expect ";"
      return command (← plSequence embedded fuel)
    if !(← isAt "perform") then
      -- An ordinary T_WORD head starts an embedded SQL command in pl_gram.y.
      -- Limit this witness to the unambiguous two-identifier command shape.
      let tokens := (← get).tokens
      let (.word first) := (← peek).kind | fail "expected a PL/pgSQL statement"
      let twoWords := tokens[1]?.any (fun t => t.kind matches .word _) && tokens[2]?.any (·.kind == .symbol ";")
      let qualified := tokens[1]?.any (·.kind == .symbol ".") && tokens[2]?.any (fun t => t.kind matches .word _ | .quoted _) &&
        tokens[3]?.any (·.kind == .symbol ";")
      unless !plReserved.contains first && (twoWords || qualified) do fail "expected a PL/pgSQL statement"
      let sql ← rejectedSqlBefore (.symbol ";")
      expect ";"
      return .sqlStatement (.rejectedSQL sql) (← plSequence embedded fuel)
    -- PL/pgSQL parses PERFORM using a SELECT token in place of the keyword.
    let head ← pop
    modify fun s => {s with tokens := {head with kind := .word "select"} :: s.tokens}
    let q ← query fuel
    expect ";"
    let next ← plSequence embedded fuel
    if let some ([value], none) := plPlainSelect q then return .perform value next
    return .performRows q next

private def plBlock (embedded : PLInput) : Nat → Parser PLProgram
  | 0 => fail "PL/pgSQL block nesting bound exceeded"
  | fuel + 1 => do
    let options ← plDirectives fuel
    let label ← plOpeningLabel
    let declarations ← if ← eat "declare" then some <$> plDeclarations fuel else pure none
    expect "begin"
    let embedded := embedded.declare label (declarations.getD [])
    let program ← plSequence embedded fuel
    let handlers ← if ← eat "exception" then some <$> plHandlers embedded fuel else pure none
    plBlockEnd label
    let result := if let some n := label then
      .namedBlock n (declarations.getD []) (handlers.elim program (fun hs => .handled [] program hs .done)) .done
      else match handlers,declarations with
      | some hs,ds => PLProgram.handled (ds.getD []) program hs .done
      | none,none => program
      | none,some locals => .declared locals program .done
    return if options.isEmpty then result else .configured options result

private def plCaseArms (embedded : PLInput) : Nat → Parser PLCaseArms
  | 0 => fail "PL/pgSQL CASE nesting bound exceeded"
  | n + 1 => do
    if ← eat "when" then
      let values ← separated (expression n 0) n
      expect "then"
      let action ← plSequence embedded n
      return .whenArm values action (← plCaseArms embedded n)
    if ← eat "else" then return .elseArm (← plSequence embedded n)
    return .missing

private def plHandlers (embedded : PLInput) : Nat → Parser PLHandlers
  | 0 => fail "PL/pgSQL exception handler bound exceeded"
  | n + 1 => do
    expect "when"
    let cs ← plConditions n
    expect "then"
    let names := ["sqlstate","sqlerrm"]
    let action ← plSequence {embedded with frames := ⟨none,names,names⟩ :: embedded.frames} n
    if ← isAt "when" then return .more cs action (← plHandlers embedded n)
    return .last cs action

private def plElseArm (embedded : PLInput) : Nat → Parser PLProgram
  | 0 => fail "PL/pgSQL branch nesting bound exceeded"
  | fuel + 1 => do
    if (← isAt "elsif") || (← isAt "elseif") then
      let _ ← pop
      let condition ← plValueOrQuery fuel
      expect "then"
      return plBranch condition (← plSequence embedded fuel) (← plElseArm embedded fuel) .done
    if ← eat "else" then plSequence embedded fuel else pure .done
end




open PostgresGrammar.TypedTokens in
private def doOptions (pieces : List PostgresGrammar.SourcePiece) (eof : Nat) :
    Except PostgresGrammar.LexError (List DoOption) := do
  let some head := pieces.head? | throw ⟨eof,"expected DO"⟩
  unless kind head "DO" do throw ⟨0,"expected DO"⟩
  let mut values := #[]
  let mut language := false
  for p in pieces.tail do
    if language then
      let name ← if kind p "IDENT" || kind p "SCONST" then
        match p.value? with | some s => pure s | none => throw ⟨p.token.startOffset,"expected a language name"⟩
        else pure p.token.lexeme.toLower
      values := values.push (.language name)
      language := false
    else if kind p "LANGUAGE" then language := true
    else if kind p "SCONST" then
      let some body := p.value? | throw ⟨p.token.startOffset,"expected a string literal"⟩
      values := values.push (.body body)
    else throw ⟨p.token.startOffset,"expected a DO option"⟩
  if language then throw ⟨eof,"expected a language name"⟩
  return values.toList

private def plOptionBody? (opts : List DoOption) : Option String := do
  let [body] := opts.filterMap (fun | .body s => some s | _ => none) | none
  let langs := opts.filterMap (fun | .language n => some n | _ => none)
  guard (langs.isEmpty || langs == ["plpgsql"])
  return body

/-- The decoded body passed to the inline PL/pgSQL compiler. A quoted
language name is an option value and cannot be mistaken for the body. -/
def inlinePLSource? (source : String) : Option String := do
  plOptionBody? (← (PostgresGrammar.TypedTokens.parseWith source doOptions).toOption)

private def routineMode : Parser (Option RoutineMode) := do
  if ← eat "in" then return some (if ← eat "out" then .inout else .input)
  if ← eat "out" then return some .output
  if ← eat "inout" then return some .inout
  if ← eat "variadic" then return some .variadic
  return none

/-- Preserve type spellings that have distinct grammar nodes while exposing
the OID lookup type to the ordinary routine checker. -/
private structure RoutineTypeSpelling where
  type : DataType
  column : Option Name := none
  written : Option RoutineTargetType := none

private def routineTypeSpelling (fuel : Nat) : Parser RoutineTypeSpelling := do
  let spelling ← routineTypeName fuel
  match spelling with
  | .columnType false [rel,col] => return ⟨⟨.named none rel,[]⟩,some col,none⟩
  | .columnType false [schema,rel,col] => return ⟨⟨.named (some schema) rel,[]⟩,some col,none⟩
  | .columnType _ ns => return ⟨⟨.named none (ns.getLastD ""),[]⟩,none,some spelling⟩
  | .named t =>
    let distinct := t.setOf || t.arrayKeyword || (!t.bounds.isEmpty && t.bounds != [none]) || !t.base.modifiers.isEmpty ||
      (t.base.name matches .bit | .char | .intervalRange _)
    return ⟨t.lookupType,none,if distinct then some spelling else none⟩
  | .modified t .. => return ⟨t.lookupType,none,some spelling⟩

private def routineArgWith (argType : Parser RoutineTypeSpelling) : Parser (RoutineArgument × RoutineTypeSpelling) := do
  let mode ← routineMode
  let backup ← get
  try
    let spelling ← argType
    if (← isAt ",") || (← isAt ")") || (← isAt "=") || (← isAt "default") then return (⟨none, spelling.type, mode.getD .input⟩,spelling)
  catch _ => pure ()
  set backup
  let name ← argumentName
  let mode ← if mode.isSome then pure mode else routineMode
  let spelling ← argType
  return (⟨some name,spelling.type,mode.getD .input⟩,spelling)

private def routineArgument (deferModifiers : Bool) (fuel : Nat) : Parser RoutineArgument := do
  let (arg,_) ← routineArgWith (do return {type := ← dataTypeWith deferModifiers fuel})
  return arg


/-- Parse each explainable child through the same entry point as a standalone
statement. The grammar check on the option prefix admits template parameters
in the child while retaining PostgreSQL's exact option-name categories. -/
private def parseExplained (source : String) (parseChild : String → Except ParseError Statement) : Except ParseError Statement := do
  let (opts,pos) ← runComplete source (fun fuel => do
    expect "explain"
    let opts ← explainOptions fuel
    let pos := (← peek).position
    modify fun s => {s with tokens := s.tokens.getLast?.toList}
    return (opts,pos)) false true
  let chars := source.toList
  routineGrammar (String.ofList (chars.take pos.offset) ++ " SELECT")
  let body := chars.drop pos.offset
  let child ← (parseChild (String.ofList body)).mapError fun e =>
    {e with position := (body.take e.position.offset).foldl advance pos}
  let wrapped ← match child with
    | .query q => return .explain opts q
    | .mutationTree t => pure (.mutationTree t)
    | .insert x => pure (.insert x) | .update x => pure (.update x)
    | .delete x => pure (.delete x) | .merge x => pure (.merge x)
    | .withStatement x => pure (.withStatement x)
    | .cursor (.declare d) => pure (.declare d)
    | .executeInto c => pure (.executeInto c)
    | .queryInto c => pure (.queryInto c)
    | .selectInto t q => pure (.selectInto t q)
    | .prepared (.execute n args) => pure (.execute n args)
    | .materialization x => pure (.materialization x)
    | _ => throw ⟨pos,"expected a PostgreSQL EXPLAIN child statement"⟩
  return .explainCommand opts wrapped

private def routineExplain (source : String) : Except ParseError RoutineCommand := do
  let child ← parseExplained source fun sql =>
    match PostgresGrammar.leadingWord? sql with
    | some "declare" => Statement.cursor <$> CursorParser.parse sql (fun q => runComplete q query)
    | some "create" | some "refresh" =>
      match runComplete sql executeInto with
      | .ok cmd => pure (.executeInto cmd)
      | .error _ => if PostgresGrammar.leadingWord? sql == some "refresh" then
          Statement.materialization <$> runComplete sql materialization else runComplete sql queryInto
    | _ => runComplete sql statement
  match child with
  | .explain opts q => return .explain opts q
  | .explainCommand opts c => return .explainCommand opts c
  | _ => throw ⟨{}, "expected an EXPLAIN command"⟩

private def routineCommand (fuel : Nat) : Parser RoutineCommand := do
  let head := (← peek).kind.keyword
  if [Lexeme.word "declare",.word "fetch",.word "move",.word "close"].contains head then
    return .cursor (← routineUtility fun sql => CursorParser.parse sql (fun q => runComplete q query))
  if [Lexeme.word "vacuum",.word "analyze",.word "analyse"].contains head then
    return .maintenance (← routineUtility MaintenanceParser.parse)
  if head == .word "grant" || head == .word "revoke" then
    return ← routineUtility fun sql => do
      let lexed ← (PostgresGrammar.lex sql).mapError (PostgresGrammar.TypedTokens.sourceError sql)
      match MembershipParser.parse sql (head == .word "grant") (lexed.pieces.drop 1) with
      | .ok edit => return .role ⟨.role,edit⟩
      | .error _ => return .privileges (← ObjectPrivilegeParser.parse sql)
  if [Lexeme.word "alter",.word "create",.word "drop"].contains head &&
      (← get).tokens[1]?.any (fun t => [.word "publication",.word "subscription"].contains t.kind.keyword) then
    return .replication (← routineUtility fun sql => ReplicationParser.parse sql (fun q => runComplete q (fun n => expression n 0)))
  if head == .word "create" then
    let result ← alternative (some <$> queryInto fuel) (pure none)
    match result with
    | some (.materialization cmd) => return .materialization cmd
    | some (.queryInto cmd) => return .queryInto cmd
    | _ => pure ()
  if [Lexeme.word "listen", .word "unlisten", .word "notify", .word "checkpoint", .word "discard"].contains head then
    return .utility (← routineUtility UtilityParser.parse)
  if [Lexeme.word "begin", .word "start", .word "commit", .word "end", .word "rollback", .word "abort",
      .word "savepoint", .word "release"].contains head then
    return .transaction (← routineUtility TransactionParser.parse)
  if head == .word "explain" then return ← routineUtility routineExplain
  if head == .word "truncate" then return .truncate (← routineUtility TruncateParser.parse)
  if head == .word "lock" || (head == .word "set" && (← get).tokens[1]?.any (·.kind.keyword == .word "constraints")) then
    return .transactionControl (← routineUtility TransactionControlParser.parse)
  if [Lexeme.word "show", .word "reset", .word "set"].contains head then return .guc (← routineUtility GucParser.parse)
  match ← statement fuel with
  | .procedureCall cmd => pure (.procedureCall cmd)
  | .insert i => pure (.ordinary (.insert i))
  | .update u => pure (.ordinary (.update u))
  | .delete d => pure (.ordinary (.delete d))
  | .query q => pure (.ordinary (.query q))
  | .merge m => pure (.merge m)
  | .withStatement w => pure (.withStatement w)
  | .explain opts q => pure (.explain opts q)
  | .createTable c => pure (.createTable c)
  | .alterTable n actions => pure (.alterTable n actions)
  | .dropTable n guard cascade => pure (.dropTable n guard cascade)
  | _ => fail "the parsed statement needs another SQL routine command form"

private def routineQueries (atomic : Bool) : Nat → Parser (List RoutineCommand × Option Expr)
  | 0 => fail "routine body nesting bound exceeded"
  | fuel + 1 => do
    if atomic then
      if ← eat "end" then return ([], none)
    if !atomic && (← peek).kind == .eof then return ([], none)
    if ← eat ";" then return ← routineQueries atomic fuel
    if atomic then
      if ← eat "return" then
        let value ← expression fuel 0
        expect ";"
        let (later,last) ← routineQueries true fuel
        if later.isEmpty && last.isNone then return ([],some value)
        return (.intermediateReturn value :: later,last)
    let value ← routineCommand fuel
    if !atomic && (← peek).kind == .eof then return ([value], none)
    expect ";"
    let (tail, ret) ← routineQueries atomic fuel
    return (value :: tail, ret)

private def routineReturnType (fuel : Nat) : Parser (RoutineResult × List (RoutineTypePosition × RoutineTypeSpelling)) := do
  if (← isAt "returns") && (← get).tokens[1]?.any (·.kind.keyword == .word "null") then return (.inferredOutput,[])
  unless ← eat "returns" do return (.inferredOutput,[])
  if ← eat "table" then
    expect "("
    let cols ← separated (do let n ← argumentName; return (n, ← routineTypeSpelling fuel)) fuel
    expect ")"
    return (.table (cols.map fun (n,t) => (n,t.type)),
      cols.zipIdx.map fun ((_,t),i) => (.tableColumn i,t))
  let set ← eat "setof"
  if !set then
    -- VOID followed by array or typmod syntax starts a generic type.
    if (← isAt "void") && !(← get).tokens[1]?.any (fun tok =>
        tok.kind == .symbol "[" || tok.kind == .symbol "(" || tok.kind == .symbol "." ||
        tok.kind.keyword == .word "array" || tok.kind == .symbol "%") then
      let _ ← pop
      return (.voidFunction,[])
  let t ← routineTypeSpelling fuel
  return ((if set then .setOf t.type else .scalar t.type),[(.result,t)])

private def routineClauses : Nat → Parser (List RoutineClause)
  | 0 => fail "routine option bound exceeded"
  | fuel+1 => do
    let clause : RoutineClause ← if ← eat "language" then do
      let lang ← match (← peek).kind with
        | .text s => do let _ ← pop; pure s
        | _ => attributeName
      pure (.language lang)
    else if ← eat "as" then do
      let .text source := (← pop).kind | fail "expected a quoted routine body"
      let second ← if ← eat "," then do
        let .text value := (← pop).kind | fail "expected the second AS string"
        pure (some value)
        else pure none
      pure (.source ⟨source,second⟩)
    else if ← eat "transform" then do
      let t := do expect "for"; expect "type"; dataType fuel
      let written := do expect "for"; expect "type"; routineTypeName fuel
      alternative (.transforms <$> separated t fuel) (.writtenTransforms <$> separated written fuel)
    else if ← eat "window" then pure .window
    else do
      let .word key := (← peek).kind.keyword | return []
      unless ["strict","returns","called","security","external","leakproof","not","parallel","cost","rows",
          "immutable","stable","volatile","support","set","reset"].contains key do return []
      let state ← get
      let atPos := (← peek).position.offset
      let suffix := String.ofList (state.source.toList.drop atPos)
      match RoutinePropertyParser.parseFirst suffix with
      | .error e => fail e.message
      | .ok (p,stop) =>
        set {state with tokens := state.tokens.dropWhile (fun t => t.position.offset < atPos + stop)}
        pure (.property p)
    return clause :: (← routineClauses fuel)

private def inlineRoutineBody (fuel : Nat) : Parser RoutineBody := do
  if ← eat "return" then return .directReturn (← expression fuel 0)
  expect "begin"
  expect "atomic"
  let (queries,ret) ← routineQueries true fuel
  return match queries.mapM RoutineCommand.ordinary? with
    | some plain => .atomic plain ret | none => .atomicCommands queries ret

/-- Parameters and compiler-provided variables live in the implicit
outer block labelled with the function or procedure name. -/
private def plOuterFrame (r : RoutineDeclaration) : PLFrame :=
  let outputs := match r.result with
    | .table columns => columns.map Prod.fst
    | .scalar ⟨.named _ "trigger",_⟩ =>
      ["new","old","tg_name","tg_when","tg_level","tg_op","tg_relid","tg_relname",
       "tg_table_name","tg_table_schema","tg_nargs","tg_argv"]
    | .scalar ⟨.named _ "event_trigger",_⟩ => ["tg_event","tg_tag"]
    | _ => []
  let numbered := (List.range (r.arguments.length + outputs.length)).map fun i => "$" ++ toString (i+1)
  let scalars := r.arguments.filterMap fun arg => if plKnownScalar arg.type then arg.name else none
  let fields := match r.result with
    | .table columns => columns.filterMap fun (n,t) => if plKnownScalar t then some n else none
    | _ => outputs.filter (fun n => n != "new" && n != "old")
  ⟨some r.name,"found" :: (r.arguments.filterMap (·.name) ++ outputs ++ numbered),
    "found" :: (scalars ++ fields)⟩

private def routineDefinitionWith (headerOnly : Bool) (parsePL : PLFrame → String → Except ParseError PLProgram) (fuel : Nat) : Parser Statement := do
  expect "create"
  let replace ← if ← eat "or" then do expect "replace"; pure true else pure false
  let proc ← if ← eat "procedure" then pure true else do expect "function"; pure false
  let (schema, name) ← alternative (do
    let head ← columnIdentifier
    expect "."
    return (some head, ← attributeName)) (do return (none, ← argumentName))
  expect "("
  let arg := do
    let (a,col) ← routineArgWith (routineTypeSpelling fuel)
    let d ← if (← eat "default") || (← eat "=") then some <$> expression fuel 0 else pure none
    return (a,col,d)
  let args ← if ← isAt ")" then pure [] else separated arg fuel
  expect ")"
  let (result,resultCols) ← if proc then pure (RoutineResult.procedure,[]) else routineReturnType fuel
  let positions := (args.zipIdx.map fun ((_,spelling,_),i) => (RoutineTypePosition.argument i,spelling)) ++ resultCols
  let defaults := args.zipIdx.filterMap fun ((_,_,d),i) => d.map fun e => (i,e)
  let typeColumns := positions.filterMap fun (pos,t) => t.column.map fun col => (pos,col)
  let writtenTypes := positions.filterMap fun (pos,t) => t.written.map fun typ => (pos,typ)
  let args := args.map Prod.fst
  let clauses ← routineClauses fuel
  let r : RoutineDeclaration := {schema,name,arguments := args,result,replace,clauses,typeColumns,writtenTypes,defaults}
  let inlineBody ← if (← isAt "begin") || (← isAt "return") then some <$> inlineRoutineBody fuel else pure none
  let r := {r with parsedBody := inlineBody}
  if headerOnly then return .routineDeclaration r
  let unusual := r.isWindow || r.clauses.any (fun | .transforms _ | .writtenTransforms _ => true | _ => false)
  if r.languages.length > 1 || r.sources.length > 1 then return .routineDeclaration r
  let body : RoutineBody ← if let some b := inlineBody then do
    if r.source.isSome || !(r.language.isNone || r.language == some "sql") then return .routineDeclaration r
    pure b
  else do
    let some src := r.source | return .routineDeclaration r
    if src.second.isSome then return .routineDeclaration r
    match r.language with
    | some "sql" =>
      if let .error err := routineGrammar src.first then
        if (PostgresGrammar.routineBodyError? src.first).isSome then return .routineDeclaration r
        fail s!"in SQL routine body: {err}"
      match runComplete src.first (routineQueries false) with
      | .ok (queries, _) => pure (match queries.mapM RoutineCommand.ordinary? with
        | some plain => .quoted plain | none => .quotedCommands queries)
      | .error _ => return .routineDeclaration r
    | some "plpgsql" =>
      match parsePL (plOuterFrame r) src.first with
      | .ok b => pure (.plpgsql b)
      | .error err =>
        if missingPLBlock src.first || (plStructureError? src.first).isSome then return .routineDeclaration r
        fail s!"in PL/pgSQL routine body: {err}"
    | _ => return .routineDeclaration r
  if unusual then return .routineDeclaration {r with parsedBody := some body}
  return .routine {name,schema,arguments := args,result,body,replace,properties := r.properties,typeColumns,writtenTypes,defaults}

private def routineDefinition := routineDefinitionWith false

private def routineStrings {source : String} (lexed : PostgresGrammar.Lexed source) : String := Id.run do
  let mut output := ""
  for piece in lexed.pieces do
    let decoded := if PostgresGrammar.TypedTokens.kind piece "SCONST" then piece.value? else none
    let raw := decoded.map (fun value => "'" ++ value.replace "'" "''" ++ "'") |>.getD piece.token.lexeme
    output := output ++ piece.trivia ++ raw
  return output ++ lexed.trailing

/-- Preserve the scanner value of each string, including both items of an AS
clause, before the recursive descent parser reads the routine. -/
private def routineSource? {source : String} (lexed : PostgresGrammar.Lexed source) : Option String := do
  let names := (lexed.tokens.take 4).map (·.lexeme.toLower)
  guard (names.take 2 == ["create", "function"] || names.take 2 == ["create", "procedure"] ||
    names == ["create", "or", "replace", "function"] || names == ["create", "or", "replace", "procedure"])
  return routineStrings lexed

private def statisticsAlias (fuel : Nat) : Parser (Option Name × List Name) := do
  let a ← if ← eat "as" then some <$> columnIdentifier
    else if (← isAt "tablesample") || (← isAt "repeatable") then pure none else alias?
  return (a,← if a.isSome then optionalNames fuel else pure [])

private def statisticsRelation (fuel : Nat) : Parser StatisticsSource := do
  let only ← eat "only"
  let wrapped ← if only then eat "(" else pure false
  let path ← indexQualified fuel
  if wrapped then expect ")"
  let star ← if only then pure false else eat "*"
  let inheritance := if only then TruncateInheritance.only else if star then .explicitDescendants else .descendants
  let t : TruncateTarget ← match path with
    | [n] => pure ⟨n,none,none,inheritance⟩
    | [s,n] => pure ⟨n,some s,none,inheritance⟩
    | [d,s,n] => pure ⟨n,some s,some d,inheritance⟩
    | _ => fail "expected a statistics relation name"
  let (a,cols) ← statisticsAlias fuel
  let sample ← if ← eat "tablesample" then do
    let method ← indexQualified fuel
    let args ← enclosedList fuel (expression fuel 0)
    let repeatable ← if ← eat "repeatable" then do
      expect "("
      let e ← expression fuel 0
      expect ")"
      pure (some e)
      else pure none
    pure (some (StatisticsSample.mk method args repeatable))
    else pure none
  return .relation t a cols sample

mutual
  private def statisticsAtom : Nat → Parser StatisticsSource
    | 0 => fail "statistics source nesting bound exceeded"
    | fuel + 1 => do
      let ordinary := do
        let x ← fromAtom fuel
        if x matches .table .. | .decorated .. then fail "expected a derived or function source"
        return StatisticsSource.ordinary x
      let grouped := do
        expect "("
        let x ← statisticsJoin fuel
        expect ")"
        let (a,cols) ← statisticsAlias fuel
        return a.elim x (fun n => .grouped x n cols)
      let value := do
        let lateral ← eat "lateral"
        let e ← expression fuel 0
        unless e matches .contextValue _ do fail "expected a context value"
        let ord ← if ← eat "with" then do expect "ordinality"; pure true else pure false
        let (a,cols) ← statisticsAlias fuel
        return StatisticsSource.ordinary (.rangeFunction e a cols lateral ord)
      alternative grouped (alternative ordinary (alternative value (statisticsRelation fuel)))

  private def statisticsJoin : Nat → Parser StatisticsSource
    | 0 => fail "statistics join nesting bound exceeded"
    | fuel + 1 => do
      let mut left ← statisticsAtom fuel
      for _ in [:fuel] do
        let natJoin ← eat "natural"
        let some kind ← parseJoinKind | break
        let right ← statisticsAtom fuel
        let condition ← if natJoin then pure JoinCondition.natural else if kind == .cross then pure .none
          else if ← eat "on" then pure (.on (← expression fuel 0))
          else do expect "using"; pure (.using (← names fuel))
        left := .join kind left right condition
      return left
end

private def statistics (fuel : Nat) : Parser StatisticsDDL := do
  let create ← eat "create"
  unless create do expect "alter"
  expect "statistics"
  let conditional ← eat "if"
  if conditional then
    if create then expect "not"
    expect "exists"
  let ident ← if create && !conditional && ((← isAt "on") || (← isAt "(")) then pure []
    else pure ((← columnIdentifier) :: (← nameTail fuel))
  unless create do
    expect "set"
    expect "statistics"
    let negative ← eat "-"
    unless negative do let _ ← eat "+"
    let n ← natural
    return .alter ident conditional (if negative then -(n : Int) else n)
  let kinds ← optionalNames fuel
  expect "on"
  let element := do
    let grouped ← isAt "("
    let e ← expression fuel 0
    if !grouped then
      if let .column none n none := e then return StatisticsElement.column n
    return .expression e
  let elements ← separated (alternative element (StatisticsElement.column <$> columnIdentifier)) fuel
  expect "from"
  let ordinary := do
    let src ← fromExpr fuel
    if src matches .decorated .. then fail "expected written statistics relation"
    unless (← peek).kind == .eof || (← isAt ";") do fail "expected end of statistics source"
    return StatisticsDDL.create ident conditional kinds elements src
  let written := do
    let sources ← separated (statisticsJoin fuel) fuel
    if let [.relation t a cols none] := sources then
      if t.database.isNone && t.inheritance == .descendants then
        return .create ident conditional kinds elements (.table t.name a cols t.schema)
    return .createSources ident conditional kinds elements sources
  alternative ordinary written

private def policyRole : Parser SchemaRole := do
  if ← eat "current_user" then return .currentUser
  if ← eat "current_role" then return .currentRole
  if ← eat "session_user" then return .sessionUser
  let n ← columnIdentifier
  if n == "none" then fail "role name none is reserved"
  return if n == "public" then .publicRole else .named n

private def policyPredicate (fuel : Nat) : Parser Expr := do
  expect "("
  let e ← expression fuel 0
  expect ")"
  return e

private def policy (fuel : Nat) : Parser PolicyDDL := do
  let create ← eat "create"
  unless create do expect "alter"
  expect "policy"
  let n ← columnIdentifier
  expect "on"
  let (schema,table) ← relationName
  let definition ← if create then do
    let permissive ← if ← eat "as" then do
      let mode ← columnIdentifier
      if mode == "permissive" then pure true
      else if mode == "restrictive" then pure false
      else fail "unknown row security option"
    else pure true
    let cmd ← if ← eat "for" then do
      if ← eat "select" then pure PolicyCommand.select
      else if ← eat "update" then pure .update
      else if ← eat "delete" then pure .delete
      else if ← eat "insert" then pure .insert
      else do expect "all"; pure .all
    else pure .all
    pure (some (permissive,cmd))
  else pure none
  let roles ← if ← eat "to" then do
    let mut rs := #[← policyRole]
    for _ in [:fuel] do
      unless ← eat "," do break
      rs := rs.push (← policyRole)
    pure (some rs.toList)
  else pure none
  let predicate ← if ← eat "using" then pure (some (← policyPredicate fuel)) else pure none
  let checkExpr ← if ← eat "with" then do expect "check"; pure (some (← policyPredicate fuel)) else pure none
  return ⟨n,schema,table,definition,roles,predicate,checkExpr⟩

private def signedDomainInteger : Parser Int := do
  let negative ← eat "-"
  unless negative do let _ ← eat "+"
  let n ← natural
  return if negative then -(Int.ofNat n) else Int.ofNat n

private def domainDefault : Parser DomainDefault := do
  -- An explicit unary plus survives in pg_type.typdefault. Keep its expression tree.
  if ← eat "+" then fail "unary plus requires a written domain default"
  if ← eat "null" then return .null
  if let .text v := (← peek).kind then
    let _ ← pop
    return .quoted v
  return .integer (← signedDomainInteger)

private def domainPredicate : Parser DomainPredicate := do
  expect "check"; expect "("; expect "value"
  let result ← if ← eat "is" then do
    let negated ← eat "not"
    expect "null"
    pure (.isNull negated)
  else do
    let op : ComparisonOp ← match (← pop).kind with
      | .symbol "=" => pure .eq | .symbol "<>" | .symbol "!=" => pure .ne
      | .symbol "<" => pure .lt | .symbol "<=" => pure .le
      | .symbol ">" => pure .gt | .symbol ">=" => pure .ge
      | _ => fail "expected a comparison with the domain VALUE"
    pure (.compare op (← signedDomainInteger))
  expect ")"
  return result

private def domainAlter : Parser DomainAlter := do
  if ← eat "set" then
    if ← eat "default" then return .defaultValue (some (← domainDefault))
    expect "not"; expect "null"; return .nullability true
  if ← eat "drop" then
    if ← eat "default" then return .defaultValue none
    if ← eat "not" then expect "null"; return .nullability false
    expect "constraint"
    let guard ← eat "if"
    if guard then expect "exists"
    let n ← columnIdentifier
    let casc ← eat "cascade"
    unless casc do let _ ← eat "restrict"
    return .dropCheck n guard casc
  if ← eat "validate" then expect "constraint"; return .validate (← columnIdentifier)
  expect "add"; expect "constraint"
  let n ← columnIdentifier
  let p ← domainPredicate
  let nv ← eat "not"
  if nv then expect "valid"
  return .addCheck n p nv

private def writtenDomainClause (fuel : Nat) : Parser WrittenDomainClause := do
  let before ← get
  let label ← if ← eat "constraint" then some <$> columnIdentifier else pure none
  -- CREATE DOMAIN uses DEFAULT b_expr. Parentheses re-enable the
  -- full expression grammar, including an expression-level COLLATE.
  if ← eat "default" then
    let e ← expression fuel 2 false
    return .rule ⟨label,.defaultValue e,← assertionAttributes fuel⟩
  let primary ← eat "primary"
  if primary || (← eat "unique") then
    if primary then expect "key"
    let nulls ← if ← eat "nulls" then do
      let distinct ← eat "not"
      expect "distinct"
      pure (some (!distinct))
      else pure none
    let target ← if ← isAt "(" then pure (.columns (← names fuel)) else pure DomainKeyTarget.column
    let includes ← if ← eat "include" then names fuel else pure []
    let options ← if ← eat "with" then relationOptions fuel else pure []
    let (target,tablespace) ← if ← eat "using" then do
      expect "index"
      if ← eat "tablespace" then pure (target,some (← columnIdentifier))
      else pure (.usingIndex (← columnIdentifier),none)
      else pure (target,none)
    return .key label primary nulls target (← assertionAttributes fuel) includes tablespace options
  set before
  return .rule (← createRule fuel true)

private def writtenDomain (fuel : Nat) : Parser WrittenDomain := do
  let create ← eat "create"
  unless create do expect "alter"
  expect "domain"
  let path := (← columnIdentifier) :: (← nameTail fuel)
  let edit ← if create then do
    let _ ← eat "as"
    let base ← routineTypeName fuel
    let mut clauses := #[]
    for _ in [:fuel] do
      if (← peek).kind == .eof || (← isAt ";") then break
      clauses := clauses.push (← writtenDomainClause fuel)
    pure (.create base clauses.toList)
  else if ← eat "add" then pure (.add (← writtenDomainClause fuel))
  else if ← isAt "set" then do
    alternative (do expect "set"; expect "default"; pure (.setDefault (← expression fuel 0)))
      (.alter <$> domainAlter)
  else pure (.alter (← domainAlter))
  return ⟨path,edit⟩

private def typeDefinition (fuel : Nat) : Parser TypeDefinition := do
  let create ← eat "create"
  unless create do expect "alter"
  let domain ← eat "domain"
  unless domain do expect "type"
  let (schema,name) ← relationName
  let action ← if domain then do
    if !create then pure (.alterDomain (← domainAlter)) else do
      let _ ← eat "as"
      let t ← dataType fuel
      let mut clauses := #[]
      for _ in [:fuel] do
        if ← eat "default" then clauses := clauses.push (.defaultValue (← domainDefault))
        else if ← eat "not" then expect "null"; clauses := clauses.push (.nullability true)
        else if ← eat "null" then clauses := clauses.push (.nullability false)
        else if ← eat "constraint" then
          let n ← columnIdentifier
          clauses := clauses.push (.check n (← domainPredicate))
        else break
      pure (.createDomain t clauses.toList)
  else if create then do
    expect "as"; expect "("
    let fields ← if ← isAt ")" then pure [] else separated (do return (← columnIdentifier, ← dataType fuel)) fuel
    expect ")"
    pure (.createComposite fields)
  else do
    if ← eat "set" then do
      expect "("; expect "storage"; expect "="
      let storage ← attributeName
      expect ")"
      pure (.storage storage)
    else do
      let edit : CompositeAlter ← if ← eat "add" then do
        expect "attribute"; pure (.add (← columnIdentifier) (← dataType fuel))
      else if ← eat "drop" then do
        expect "attribute"
        let guarded ← eat "if"
        if guarded then expect "exists"
        pure (.drop (← columnIdentifier) guarded)
      else do
        expect "alter"; expect "attribute"
        let n ← columnIdentifier
        if ← eat "set" then expect "data"
        expect "type"
        pure (.change n (← dataType fuel))
      let cascade ← eat "cascade"
      unless cascade do let _ ← eat "restrict"
      pure (.alterComposite edit cascade)
  return ⟨schema,name,action⟩

private def definitionHead (second : PostgresGrammar.SourcePiece) (rest : List PostgresGrammar.SourcePiece) : Bool :=
  let kind := PostgresGrammar.TypedTokens.kind
  kind second "DOMAIN_P" || (kind second "TYPE_P" && (rest.zip rest.tail).any (fun (l,r) =>
    ((kind l "ADD_P" || kind l "DROP" || kind l "ALTER") && kind r "ATTRIBUTE") ||
    ((kind l "AS" || kind l "SET") && kind r "'('")))

private def opNameRef : Parser OpMemberRef := do
  let (schema,name) ← relationName
  return ⟨schema,name⟩

private def opTypeList (fuel : Nat) : Parser (List DataType) := do
  expect "("
  let types ← separated (dataType fuel) fuel
  expect ")"
  return types

private def definitionOptions (fuel : Nat) (required : Bool) : Parser (List DefinitionOption) := do
  expect "("
  let one := do
    let n ← attributeName
    let val ← if ← eat "=" then some <$> definitionValue fuel
      else if required then fail "expected = in type setting" else pure none
    return DefinitionOption.mk n val
  let opts ← separated one fuel
  expect ")"
  return opts

private def writtenIndexCmd (fuel : Nat) : Parser CreateIndexDefinition := do
  expect "create"
  let unique ← eat "unique"
  expect "index"
  let concurrent ← eat "concurrently"
  let guardName ← if ← eat "if" then do expect "not"; expect "exists"; pure true else pure false
  let name ← if ← isAt "on" then pure none else some <$> columnIdentifier
  expect "on"
  let only ← eat "only"
  let parens ← if only then eat "(" else pure false
  let path ← indexQualified fuel
  if parens then expect ")"
  let star ← if only then pure false else eat "*"
  let mode := if only then TruncateInheritance.only else if star then .explicitDescendants else .descendants
  let target : TruncateTarget ← match path with
    | [n] => pure ⟨n,none,none,mode⟩ | [s,n] => pure ⟨n,some s,none,mode⟩
    | [db,s,n] => pure ⟨n,some s,some db,mode⟩ | _ => fail "invalid relation name"
  let method ← if ← eat "using" then some <$> columnIdentifier else pure none
  let keys ← enclosedList fuel (writtenIndexKey fuel)
  let includes ← if ← eat "include" then enclosedList fuel (writtenIndexKey fuel) else pure []
  let nulls ← if ← eat "nulls" then do
    let neg ← eat "not"
    expect "distinct"
    pure (some neg)
    else pure none
  let storage ← if ← eat "with" then indexParameters fuel else pure []
  let tablespace ← if ← eat "tablespace" then some <$> columnIdentifier else pure none
  let pred ← if ← eat "where" then some <$> expression fuel 0 else pure none
  return ⟨unique,concurrent,guardName,name,target,method,keys,includes,nulls,storage,tablespace,pred⟩

private def aggregateSignature (fuel : Nat) : Parser (List RoutineTargetArg × Option (List RoutineTargetArg)) := do
  let arg := do
    let a ← dropArg fuel
    if a.mode == .output || a.mode == .inout then fail "aggregate arguments must be IN or VARIADIC"
    return a
  expect "("
  let direct ← if ← eat "*" then pure [] else if ← isAt "order" then pure [] else separated arg fuel
  let ordered ← if ← eat "order" then expect "by"; some <$> separated arg fuel else pure none
  expect ")"
  if direct.getLast?.any (·.mode == .variadic) then
    if let some xs := ordered then
      unless xs.length == 1 && xs.head?.any (fun a => a.mode == .variadic && direct.getLast?.any (·.type == a.type)) do
        fail "VARIADIC ordered-set argument must match the direct argument"
  return (direct,ordered)

private def callableDefinition (fuel : Nat) : Parser CallableDefinition := do
  expect "create"
  let replace ← eat "or"
  if replace then expect "replace"
  if ← eat "operator" then
    let op ← anyOperatorName fuel
    return .operator op (← definitionOptions fuel false)
  expect "aggregate"
  let names := (← alternative argumentName columnIdentifier) :: (← nameTail fuel)
  let modern := do
    let (direct,ordered) ← aggregateSignature fuel
    let opts ← definitionOptions fuel false
    return CallableDefinition.aggregate replace names (.arguments direct ordered) opts
  alternative modern (CallableDefinition.aggregate replace names .legacy <$> definitionOptions fuel true)

private def createCollationCmd (fuel : Nat) : Parser CreateCollation := do
  expect "create"
  expect "collation"
  let conditional ← if ← eat "if" then do expect "not"; expect "exists"; pure true else pure false
  let path := (← columnIdentifier) :: (← nameTail fuel)
  let source ← if ← eat "from" then do pure (.copy ((← columnIdentifier) :: (← nameTail fuel)))
    else pure (.options (← definitionOptions fuel false))
  return ⟨path,conditional,source⟩

private def createSearchCmd (fuel : Nat) : Parser SearchDefinition := do
  expect "create"
  expect "text"
  expect "search"
  let kind ← if ← eat "parser" then pure SearchDefinitionKind.parser else if ← eat "dictionary" then pure .dictionary
    else if ← eat "template" then pure .template else do expect "configuration"; pure .configuration
  let path := (← columnIdentifier) :: (← nameTail fuel)
  return ⟨kind,path,← definitionOptions fuel false⟩

private def compositeField (fuel : Nat) (name : Name) : Parser CompositeAttributeDefinition := do
  let t ← routineTypeName fuel
  let c ← if ← eat "collate" then some <$> qualifiedName fuel else pure none
  return ⟨name,t,c⟩

private def compositeAttributeCommand (fuel : Nat) : Parser CompositeAttributeCommand := do
  let edit : CompositeAttributeEdit ← if ← eat "add" then do
    expect "attribute"
    pure (.add (← compositeField fuel (← argumentName)))
  else if ← eat "drop" then do
    expect "attribute"
    let guarded ← eat "if"
    if guarded then expect "exists"
    pure (.drop (← columnIdentifier) guarded)
  else do
    expect "alter"
    expect "attribute"
    let n ← columnIdentifier
    if ← eat "set" then expect "data"
    expect "type"
    pure (.change (← compositeField fuel n))
  return ⟨edit, ← dropMode⟩

private def alterCompositeCmd (fuel : Nat) : Parser StructuredTypeDDL := do
  expect "alter"
  expect "type"
  let names := (← columnIdentifier) :: (← nameTail fuel)
  return .alterComposite names (← separated (compositeAttributeCommand fuel) fuel)

private def structuredTypeCmd (fuel : Nat) : Parser StructuredTypeDDL := do
  expect "create"
  expect "type"
  let names := (← columnIdentifier) :: (← nameTail fuel)
  expect "as"
  if ← eat "range" then return .range names (← definitionOptions fuel false)
  expect "("
  let columns ← separated (do compositeField fuel (← argumentName)) fuel
  expect ")"
  unless columns.any (fun c => c.collation.isSome || !(c.type matches .named _)) do
    fail "expected a written attribute type or collation"
  return .composite names columns

private def baseTypeCmd (fuel : Nat) : Parser BaseTypeDDL := do
  let create ← eat "create"
  unless create do expect "alter"
  expect "type"
  let names := (← columnIdentifier) :: (← nameTail fuel)
  if create then
    if ← isAt "(" then return ⟨names,.define (← definitionOptions fuel false)⟩
    return ⟨names,.shell⟩
  expect "set"
  return ⟨names,.settings (← definitionOptions fuel true)⟩

private def operatorIdentity (fuel : Nat) : Parser (OperatorIdentity DataType) := do
  let ref ← opSymbolRef
  expect "("
  let operand := do if ← eat "none" then pure none else some <$> dataType fuel
  let left ← operand
  expect ","
  let right ← operand
  expect ")"
  return ⟨{ref with name := if ref.name == "!=" then "<>" else ref.name},left,right⟩

private def aggregateIdentity (fuel : Nat) : Parser (AggregateIdentity DataType) := do
  let ref ← alternative opNameRef (do return ⟨none,← argumentName⟩)
  expect "("
  if ← eat "*" then
    expect ")"
    return ⟨ref,[],none⟩
  let direct ← if ← isAt "order" then pure [] else separated (dataType fuel) fuel
  let ordered ← if ← eat "order" then do
    expect "by"
    some <$> separated (dataType fuel) fuel
    else pure none
  expect ")"
  return ⟨ref,direct,ordered⟩

private def writtenOperatorIdentity (fuel : Nat) : Parser WrittenOperatorIdentity := do
  let path ← anyOperatorName fuel
  expect "("
  let operand := do if ← eat "none" then pure none else some <$> routineTypeName fuel
  let left ← operand
  expect ","
  let right ← operand
  expect ")"
  return ⟨path,left,right⟩

private def writtenOperatorAlter (fuel : Nat) : Parser WrittenOperatorAlter := do
  let target ← writtenOperatorIdentity fuel
  expect "set"
  return ⟨target,← definitionOptions fuel true⟩

private def operatorObjectCmd (fuel : Nat) : Parser (WrittenOperatorObjectDDL) := do
  if ← eat "alter" then
    expect "operator"
    let original := do
      let target ← operatorIdentity fuel
      expect "set"
      expect "("
      let setting := do
        let n ← attributeName
        expect "="
        let f ← if ← eat "none" then pure none else some <$> opNameRef
        return EstimatorSetting.mk n f
      let options ← separated setting fuel
      expect ")"
      return OperatorObjectDDL.alter target options
    return ← alternative original (OperatorObjectDDL.alterDefinition <$> writtenOperatorAlter fuel)
  expect "drop"
  let op ← eat "operator"
  unless op do expect "aggregate"
  let guarded ← eat "if"
  if guarded then expect "exists"
  let cascading := do
    if ← eat "cascade" then return true
    let _ ← eat "restrict"
    return false
  if op then
    return ← alternative (do
      let ids ← separated (operatorIdentity fuel) fuel
      return .dropOperators guarded (← cascading) ids) (do
        let ids ← separated (writtenOperatorIdentity fuel) fuel
        return .dropOperatorDefinitions guarded (← cascading) ids)
  let plain := do
    let ids ← separated (aggregateIdentity fuel) fuel
    let c ← cascading
    unless (← peek).kind == .eof || (← isAt ";") do fail "expected end of DROP AGGREGATE"
    return OperatorObjectDDL.dropAggregates guarded c ids
  let written := do
    let obj := do
      let path := (← alternative argumentName columnIdentifier) :: (← nameTail fuel)
      let (direct,ordered) ← aggregateSignature fuel
      return WrittenAggregateIdentity.mk path direct ordered
    let ids ← separated obj fuel
    return .dropAggregateDefinitions guarded (← cascading) ids
  alternative plain written

private def familyItem (fuel : Nat) : Parser (OpFamilyItem DataType) := do
  if ← eat "storage" then return .storage (← dataType fuel)
  if ← eat "operator" then
    let n ← natural
    let op ← opSymbolRef
    let args ← if ← isAt "(" then some <$> opTypeList fuel else pure none
    if args.any (·.length != 2) then fail "index operator identities require both operands, or NONE"
    if ← eat "for" then expect "search"
    let _ ← eat "recheck"
    return .search n op args
  expect "function"
  let n ← natural
  let types ← if ← isAt "(" then some <$> opTypeList fuel else pure none
  let name ← opNameRef
  return .support n types name (← opTypeList fuel)

private def dropFamilyItem (fuel : Nat) : Parser (DropFamilyItem DataType) := do
  let fn ← eat "function"
  unless fn do expect "operator"
  let n ← natural
  return ⟨fn,n,← opTypeList fuel⟩

private def operatorFamilyCmd (fuel : Nat) : Parser (OpFamilyDDL DataType) := do
  let create ← eat "create"
  let alter ← eat "alter"
  unless create || alter do expect "drop"
  expect "operator"
  let cls ← eat "class"
  unless cls do expect "family"
  let guarded ← eat "if"
  if guarded then expect "exists"
  let target ← opNameRef
  if create && cls then
    let defaulted ← eat "default"
    expect "for"
    expect "type"
    let ty ← dataType fuel
    expect "using"
    let method ← columnIdentifier
    let family ← if ← eat "family" then some <$> opNameRef else pure none
    expect "as"
    return ⟨target,method,.createClass defaulted ty family (← separated (familyItem fuel) fuel)⟩
  expect "using"
  let method ← columnIdentifier
  if create then return ⟨target,method,.createFamily⟩
  if alter then
    if ← eat "add" then return ⟨target,method,.add (← separated (familyItem fuel) fuel)⟩
    expect "drop"
    return ⟨target,method,.remove (← separated (dropFamilyItem fuel) fuel)⟩
  let cascade ← eat "cascade"
  let _ ← eat "restrict"
  return ⟨target,method,.drop cls guarded cascade⟩

private def writtenFamilyMember (fuel : Nat) : Parser OperatorFamilyMember := do
  if ← eat "storage" then return .storage (← routineTypeName fuel)
  if ← eat "function" then
    let n ← natural
    let associated ← if ← isAt "(" then some <$> enclosedList fuel (routineTypeName fuel) else pure none
    return .support n associated (← dropTarget fuel)
  expect "operator"
  let n ← natural
  let op ← anyOperatorName fuel
  let operand := do if ← eat "none" then pure none else some <$> routineTypeName fuel
  let args ← if ← eat "(" then do
    let a ← operand
    expect ","
    let b ← operand
    expect ")"
    pure (some (a,b))
    else pure none
  let ord ← if ← eat "for" then do
    if ← eat "search" then pure none else do
      expect "order"; expect "by"
      some <$> indexQualified fuel
    else pure none
  let _ ← eat "recheck"
  return .operator n op args ord

private def writtenOperatorFamily (fuel : Nat) : Parser OperatorFamilyDefinition := do
  if ← eat "drop" then
    expect "operator"
    let cls ← eat "class"
    unless cls do expect "family"
    let guarded ← eat "if"
    if guarded then expect "exists"
    let path ← indexQualified fuel
    expect "using"
    let method ← columnIdentifier
    let cascade ← eat "cascade"
    unless cascade do let _ ← eat "restrict"
    return ⟨path,method,.drop cls guarded cascade⟩
  let create ← eat "create"
  unless create do expect "alter"
  expect "operator"
  let cls ← eat "class"
  unless cls do expect "family"
  let target ← indexQualified fuel
  if cls then
    let isDefault ← eat "default"
    expect "for"; expect "type"
    let ty ← routineTypeName fuel
    expect "using"
    let m ← columnIdentifier
    let fam ← if ← eat "family" then some <$> indexQualified fuel else pure none
    expect "as"
    return ⟨target,m,.createClass isDefault ty fam (← separated (writtenFamilyMember fuel) fuel)⟩
  expect "using"
  let m ← columnIdentifier
  if create then return ⟨target,m,.createFamily⟩
  if ← eat "add" then return ⟨target,m,.add (← separated (writtenFamilyMember fuel) fuel)⟩
  expect "drop"
  let member := do
    let fn ← eat "function"
    unless fn do expect "operator"
    return DropFamilyItem.mk fn (← natural) (← enclosedList fuel (routineTypeName fuel))
  return ⟨target,m,.remove (← separated member fuel)⟩

private def foreignTableOptions (fuel : Nat) : Parser (List (Name × String)) := do
  unless ← eat "options" do return []
  expect "("
  let options ← separated (do
    let n ← attributeName
    let .text v := (← pop).kind | fail "expected foreign option string"
    return (n,v)) fuel
  expect ")"
  return options

private def foreignSimpleField (fuel : Nat) : Parser (ForeignField DataType) := do
  let col ← columnIdentifier
  let t ← dataType fuel
  let opts ← foreignTableOptions fuel
  let coll ← if ← eat "collate" then pure (some (← qualifiedName fuel)) else pure none
  let d ← if ← eat "default" then pure (some (← signedDomainInteger)) else pure none
  let nn ← eat "not"
  if nn then expect "null" else let _ ← eat "null"
  unless (← isAt ",") || (← isAt ")") do fail "expected end of simple foreign column"
  return ⟨col,t,opts,coll,nn,d⟩

private def foreignElement (fuel : Nat) (overrideColumn : Bool) : Parser ForeignTableElement := do
  if overrideColumn then return .table (← createElement fuel true)
  let withOptions := do
    let col ← columnIdentifier
    let typ ← dataType fuel
    let opts ← foreignTableOptions fuel
    if opts.isEmpty then fail "expected foreign column options"
    let defn ← columnConstraints fuel {name := col,type := typ}
    let rules ← createColumnRules fuel
    return ForeignTableElement.columnOptions defn rules opts
  alternative (ForeignTableElement.field <$> foreignSimpleField fuel)
    (alternative withOptions (ForeignTableElement.table <$> createElement fuel))

private def foreignPartitionBound (fuel : Nat) : Parser ForeignBound := do
  let written := do
    expect "for"; expect "values"
    if ← eat "with" then
      let opts ← enclosedList fuel (do let n ← alternative argumentName columnIdentifier; return (n,← natural))
      if let [("modulus",m),("remainder",r)] := opts then return ForeignBound.ordinary (.hash m r)
      return ForeignBound.hashOptions opts
    let e := do if ← eat "default" then return none else return some (← expression fuel 0)
    if ← eat "in" then
      let vals ← enclosedList fuel e
      if let some xs := vals.mapM id then return .ordinary (.list xs)
      return .listWithDefault vals
    let datum := do
      if ← eat "default" then return none
      if ← eat "minvalue" then return some PartitionDatum.minimum
      if ← eat "maxvalue" then return some .maximum
      if ← eat "current_timestamp" then return some .currentTimestamp
      return some (.value (← expression fuel 0))
    expect "from"
    let start ← enclosedList fuel datum
    expect "to"
    let finish ← enclosedList fuel datum
    if let some a := start.mapM id then
      if let some b := finish.mapM id then return .ordinary (.range a b)
    return .rangeWithDefault start finish
  if ← eat "default" then return .ordinary .fallback
  written

private def foreignTableCommand (fuel : Nat) : Parser (ForeignTableCommand DataType) := do
  if ← eat "import" then
    expect "foreign"; expect "schema"
    let remote ← columnIdentifier
    let filter ← if ← eat "limit" then do expect "to"; pure (.limit (← names fuel))
      else do
        if ← eat "except" then pure (.except (← names fuel)) else pure .all
    expect "from"; expect "server"
    let srv ← columnIdentifier
    expect "into"
    let dest ← columnIdentifier
    return .importSchema remote filter srv dest (← foreignTableOptions fuel)
  expect "create"; expect "foreign"; expect "table"
  let conditional ← eat "if"
  if conditional then expect "not"; expect "exists"
  let target ← objectNameWithSteps fuel columnIdentifier
  let partition ← eat "partition"
  let (elements,origin) ← if partition then do
      expect "of"
      let parent ← objectNameWithSteps fuel columnIdentifier
      let els ← if ← isAt "(" then enclosedList fuel (foreignElement fuel true) else pure []
      pure (els, ForeignTableOrigin.partition parent (← foreignPartitionBound fuel))
    else do
      expect "("
      let els ← if ← isAt ")" then pure [] else separated (foreignElement fuel false) fuel
      expect ")"
      let parents ← if ← eat "inherits" then enclosedList fuel (objectNameWithSteps fuel columnIdentifier) else pure []
      pure (els, .ordinary parents)
  expect "server"
  let srv ← columnIdentifier
  let opts ← foreignTableOptions fuel
  if target.indirection.isEmpty && origin == .ordinary [] then
    if let some fields := elements.mapM (fun | .field f => some f | _ => none) then
      match target.path with
      | [n] => return .create none n conditional fields srv opts
      | [ns,n] => return .create (some ns) n conditional fields srv opts
      | _ => pure ()
  return .define ⟨target,conditional,elements,origin,srv,opts⟩

private def asAtTop (ts : List PostgresGrammar.SourcePiece) := Id.run do
  let mut depth : Nat := 0
  for t in ts do
    if PostgresGrammar.TypedTokens.kind t "'('" then depth := depth + 1
    else if PostgresGrammar.TypedTokens.kind t "')'" then depth := depth - 1
    else if depth == 0 && PostgresGrammar.TypedTokens.kind t "AS" then return true
  return false

/-- The signature-less form of function_with_argtypes also admits a lone
type_func_name_keyword. A qualified head still uses ColId. -/
private def routineIdentityName : Parser (Option Name × Name) :=
  alternative relationName (do return (none, ← argumentName))

private def alterRoutineIdentityWith (deferModifiers : Bool) (fuel : Nat) : Parser ConversionFunction := do
  let (schema,n) ← routineIdentityName
  unless ← eat "(" do return ⟨schema,n,none⟩
  if ← eat ")" then return ⟨schema,n,some []⟩
  let args ← separated (routineArgument deferModifiers fuel) fuel
  expect ")"
  unless args.all (·.mode == .input) do fail "routine alteration supports input-only argument identities"
  return ⟨schema,n,some (args.map (·.type))⟩

private def alterRoutineIdentity := alterRoutineIdentityWith false

private def conversionFunction (fuel : Nat) : Parser ConversionFunction := do
  let (schema,n) ← routineIdentityName
  unless ← eat "(" do return ⟨schema,n,none⟩
  if ← eat ")" then return ⟨schema,n,some []⟩
  let args ← separated (dataType fuel) fuel
  expect ")"
  return ⟨schema,n,some args⟩

private def numericObjectReference : Parser String := do
  let negative ← eat "-"
  unless negative do let _ ← eat "+"; pure ()
  let .number n := (← pop).kind | fail "expected a numeric large object identifier"
  return (if negative then "-" else "") ++ n

private def addressTypeName (fuel : Nat) : Parser RoutineTargetType := do
  let t ← routineTypeName fuel
  if t matches .columnType .. then fail "expected a PostgreSQL type name"
  return t

private def labelType (domain : Bool) (fuel : Nat) : Parser LabelTarget := do
  let written ← addressTypeName fuel
  if let .named t := written then
    if !t.setOf && !t.arrayKeyword && !t.bounds.any Option.isSome && t.base.modifierValues.isEmpty then
      return .typeName domain t.lookupType
  return .writtenType domain written

private def labelRoutine (fuel : Nat) (kind : LabelRoutineKind) : Parser LabelTarget :=
  alternative (LabelTarget.routine kind <$> conversionFunction fuel) (do
    let names := (← alternative argumentName columnIdentifier) :: (← nameTail fuel)
    let (direct,ordered) ← routineTargetParts fuel (dropArg fuel)
    return .writtenRoutine kind names direct ordered)

private def securityLabel (fuel : Nat) : Parser SecurityLabel := do
  expect "security"
  expect "label"
  let provider ← if ← eat "for" then do
    if let .text v := (← peek).kind then let _ ← pop; pure (some v) else some <$> attributeName
  else pure none
  expect "on"
  let target ← if ← eat "type" then labelType false fuel
    else if ← eat "domain" then labelType true fuel
    else if ← eat "large" then do
      expect "object"; let n ← numericObjectReference
      pure (n.toNat?.map LabelTarget.largeObject |>.getD (.writtenLargeObject n))
    else if ← eat "function" then labelRoutine fuel .function
    else if ← eat "procedure" then labelRoutine fuel .procedure
    else if ← eat "routine" then labelRoutine fuel .routine
    else if ← eat "aggregate" then do
      let (ns,n) ← relationName
      expect "("
      let args ← if ← eat "*" then pure [] else separated (dataType fuel) fuel
      expect ")"
      pure (.routine .aggregate ⟨ns,n,some args⟩)
    else do
      let k ← labelObjectKind
      let ids := (← columnIdentifier) :: (← nameTail fuel)
      pure (.named k ids)
  expect "is"
  let val ← if ← eat "null" then pure none else do
    let .text v := (← pop).kind | fail "expected a security label string"
    pure (some v)
  return ⟨provider,target,val⟩

private def alterOwner (fuel : Nat) : Parser AlterOwner := do
  expect "alter"
  let target ← if ← eat "type" then OwnerTarget.typeName false <$> qualifiedName fuel
    else if ← eat "domain" then OwnerTarget.typeName true <$> qualifiedName fuel
    else if ← eat "large" then do
      expect "object"; let n ← numericObjectReference
      pure (n.toNat?.map OwnerTarget.largeObject |>.getD (.writtenLargeObject n))
    else if ← eat "aggregate" then OwnerTarget.aggregate <$> aggregateIdentity fuel
    else if ← eat "function" then OwnerTarget.routine .function <$> alterRoutineIdentity fuel
    else if ← eat "procedure" then OwnerTarget.routine .procedure <$> alterRoutineIdentity fuel
    else if ← eat "routine" then OwnerTarget.routine .routine <$> alterRoutineIdentity fuel
    else if ← eat "operator" then do
      let isClass ← eat "class"
      if isClass || (← eat "family") then
        let n ← opNameRef
        expect "using"
        pure (.operatorGroup isClass n (← columnIdentifier))
      else OwnerTarget.operator <$> operatorIdentity fuel
    else do
      let k ← labelObjectKind
      unless [.collation,.conversion,.language,.schema,.statistics,.tsDictionary,.tsConfig,.fdw,
        .server,.eventTrigger,.publication,.subscription].contains k do fail "expected an independently owned object"
      pure (.named k ((← columnIdentifier) :: (← nameTail fuel)))
  expect "owner"
  expect "to"
  return ⟨target,← policyRole⟩

private def catalogRoutine (fuel : Nat) (kind : LabelRoutineKind) : Parser ObjectReference :=
  alternative (routineReference fuel kind) (do
    let names := (← alternative argumentName columnIdentifier) :: (← nameTail fuel)
    let (direct,ordered) ← routineTargetParts fuel (dropArg fuel)
    return .writtenRoutine kind names direct ordered)

private def renameRoutine (fuel : Nat) (kind : LabelRoutineKind) : Parser RenameTarget := do
  match ← catalogRoutine fuel kind with
  | .routine k ns args ordered => return .routine k ns args ordered
  | .writtenRoutine k ns args ordered => return .writtenRoutine k ns args ordered
  | _ => fail "expected a routine identity"

private def catalogReference (fuel : Nat) : Parser ObjectReference := do
  if ← eat "type" then return .typeName false (← addressTypeName fuel)
  if ← eat "domain" then return .typeName true (← addressTypeName fuel)
  if ← eat "function" then return ← catalogRoutine fuel .function
  if ← eat "procedure" then return ← catalogRoutine fuel .procedure
  if ← eat "routine" then return ← catalogRoutine fuel .routine
  if ← eat "aggregate" then return ← catalogRoutine fuel .aggregate
  if ← eat "cast" then
    expect "("
    let src ← addressTypeName fuel
    expect "as"
    let dst ← addressTypeName fuel
    expect ")"
    return .cast src dst
  if ← eat "transform" then
    expect "for"
    let t ← addressTypeName fuel
    expect "language"
    return .transform t (← columnIdentifier)
  if ← eat "large" then
    expect "object"
    return .largeObject (← numericObjectReference)
  if ← eat "operator" then
    let cls ← eat "class"
    if cls || (← eat "family") then
      let name ← opNameRef
      expect "using"
      return .operatorGroup cls name (← columnIdentifier)
    return ← alternative (ObjectReference.operator <$> operatorIdentity fuel) (alternative
      (ObjectReference.writtenOperator <$> writtenOperatorIdentity fuel) (do
      let ref ← opSymbolRef
      expect "("
      let t ← dataType fuel
      expect ")"
      return .shortOperator ref t))
  if ← eat "constraint" then
    let n ← columnIdentifier
    expect "on"
    let domain ← eat "domain"
    return .constraint domain (← indexQualified fuel) n
  if (← isAt "rule") || (← isAt "trigger") || (← isAt "policy") then
    let k ← if ← eat "rule" then pure RenameAttachment.rule
      else if ← eat "trigger" then pure .trigger else do expect "policy"; pure .policy
    let n ← columnIdentifier
    expect "on"
    return .attached k (← indexQualified fuel) n
  let k ← labelObjectKind
  return .named k (← indexQualified fuel)

private def schemaMoveCommand (fuel : Nat) : Parser SchemaMove := do
  expect "alter"
  let target ← if ← eat "type" then pure (.typePath false (← indexQualified fuel))
    else if ← eat "domain" then pure (.typePath true (← indexQualified fuel))
    else SchemaMoveTarget.catalog <$> catalogReference fuel
  expect "set"
  expect "schema"
  return ⟨target,← columnIdentifier⟩

private def catalogObjectCommand (fuel : Nat) : Parser CatalogObjectCommand := do
  if ← eat "alter" then
    expect "extension"
    let name ← columnIdentifier
    let add ← eat "add"
    unless add do expect "drop"
    return .extensionMember name add (← catalogReference fuel)
  expect "comment"
  expect "on"
  let target ← catalogReference fuel
  expect "is"
  if ← eat "null" then return .comment target none
  let .text value := (← pop).kind | fail "expected comment text"
  return .comment target (some value)

private def renameGuard : Parser Bool := do
  let guarded ← eat "if"
  if guarded then expect "exists"
  return guarded

private def renameRelKind : LabelNamedKind → Option RelationCommandKind
  | .table => some .table | .view => some .view | .materializedView => some .materializedView
  | .index => some .index | .sequence => some .sequence | .foreignTable => some .foreignTable
  | _ => none

private def renameRelation (fuel : Nat) (kind : RelationCommandKind) : Parser RenameTarget := do
  let guarded ← renameGuard
  let onlyMode ← eat "only"
  let enclosed ← if onlyMode then eat "(" else pure false
  let path ← indexQualified fuel
  if enclosed then expect ")"
  let descendants ← eat "*"
  let inheritMode := if onlyMode then TruncateInheritance.only else if descendants then .explicitDescendants else .descendants
  let target : TruncateTarget ← match path with
    | [n] => pure ⟨n,none,none,inheritMode⟩
    | [s,n] => pure ⟨n,some s,none,inheritMode⟩
    | [db,s,n] => pure ⟨n,some s,some db,inheritMode⟩
    | _ => fail "expected a PostgreSQL relation name"
  expect "rename"
  let member ← if ← isAt "to" then pure RenameMember.relation
    else if ← eat "constraint" then RenameMember.constraint <$> columnIdentifier
    else do
      let _ ← eat "column"
      RenameMember.column <$> columnIdentifier
  return .relation kind guarded target member

private def renameCatalogTarget (fuel : Nat) : Parser RenameTarget := do
  let target ← if ← eat "aggregate" then renameRoutine fuel .aggregate
    else if ← eat "function" then renameRoutine fuel .function
    else if ← eat "procedure" then renameRoutine fuel .procedure
    else if ← eat "routine" then renameRoutine fuel .routine
    else if ← eat "operator" then do
      let isClass ← eat "class"
      unless isClass do expect "family"
      let ref ← opNameRef
      expect "using"
      pure (.catalog (.operatorGroup isClass ref (← columnIdentifier)))
    else if (← isAt "rule") || (← isAt "trigger") || (← isAt "policy") then do
      let kind ← if ← eat "rule" then pure RenameAttachment.rule
        else if ← eat "trigger" then pure .trigger else do expect "policy"; pure .policy
      let guarded ← renameGuard
      let old ← columnIdentifier
      expect "on"
      pure (.attached kind guarded (← indexQualified fuel) old)
    else do
      let kind ← labelObjectKind
      if let some rel := renameRelKind kind then return ← renameRelation fuel rel
      pure (.catalog (.named kind (← indexQualified fuel)))
  expect "rename"
  return target

/-- Feed the typed rename grammar the identifier value produced by scan.l and
parser.c, including UTF-8 clipping, doubled quotes and Unicode escape decoding. -/
private def renameSpelling (p : PostgresGrammar.SourcePiece) : String :=
  if PostgresGrammar.TypedTokens.kind p "IDENT" then
    if let some n := p.value? then
      "\"" ++ n.replace "\"" "\"\"" ++ "\""
    else p.token.lexeme
  else p.token.lexeme

private def objectTokenSql (p : PostgresGrammar.SourcePiece) : String :=
  if PostgresGrammar.TypedTokens.kind p "SCONST" then
    (p.value?.map fun v => "'" ++ v.replace "'" "''" ++ "'").getD p.token.lexeme
  else if let some n := PostgresGrammar.tokenInteger? p.token then toString n
  else renameSpelling p

private def parseCatalogObject (source : String) : Except ParseError Statement := do
  let tokens ← (PostgresGrammar.lex source).mapError (PostgresGrammar.TypedTokens.sourceError source)
  let spelling := tokens.pieces.map objectTokenSql
  return .catalogObject (← runComplete (String.intercalate " " spelling) catalogObjectCommand false true)

private def renameRoleSpec : Parser SchemaRole := do
  if ← eat "current_role" then return .currentRole
  if ← eat "current_user" then return .currentUser
  if ← eat "session_user" then return .sessionUser
  let n ← alternative argumentName columnIdentifier
  return if n == "public" then .publicRole else .named n

private def extendedPrivileges (fuel : Nat) : Parser ExtendedPrivileges := do
  let grant ← eat "grant"
  unless grant do expect "revoke"
  let only ← if grant then pure false else eat "grant"
  if only then expect "option"; expect "for"
  let cols := do
    if ← isAt "(" then enclosedList fuel columnIdentifier else pure []
  let privs ← if ← eat "all" then do
    let _ ← eat "privileges"
    pure (PrivilegeSelection.all (← cols))
    else do
      let one := do
        let position ← get
        if ← eat "alter" then
          if ← eat "system" then return AccessPrivilege.mk "alter system" []
          set position
        return AccessPrivilege.mk (← attributeName) (← cols)
      pure (.listed (← separated one fuel))
  expect "on"
  let targets ← if ← eat "all" then do
    let k ← if ← eat "functions" then pure DroppedRoutineKind.function
      else if ← eat "procedures" then pure .procedure else do expect "routines"; pure .routine
    expect "in"; expect "schema"
    pure (ExtendedPrivilegeTargets.routinesInSchemas k (← separated columnIdentifier fuel))
    else if ← eat "large" then do
      expect "object"
      let number := do
        let negative ← eat "-"
        unless negative do let _ ← eat "+"
        let tok ← pop
        let .number _ := tok.kind | fail "expected a large object number"
        -- objectTokenSql has converted ICONST to its integer value. Keep FCONST
        -- verbatim for oidin, including radix prefixes and digit separators.
        let width := (← peek).position.offset - tok.position.offset
        let n := (((← get).source.drop tok.position.offset).take width).trimAscii.toString
        return (if negative then "-" else "") ++ n
      pure (.largeObjects (← separated number fuel))
    else if ← eat "parameter" then do
      pure (.parameters (← separated (indexQualified fuel) fuel))
    else do
      let k ← if ← eat "function" then pure DroppedRoutineKind.function
        else if ← eat "procedure" then pure .procedure else do expect "routine"; pure .routine
      pure (.routines k (← separated (dropTarget fuel) fuel))
  expect (if grant then "to" else "from")
  let recipient := do
    let _ ← eat "group"
    let r ← renameRoleSpec
    if r == .named "none" then fail "role name none is reserved"
    return r
  let recipients ← separated recipient fuel
  let opt ← if grant then eat "with" else pure false
  if opt then expect "grant"; expect "option"
  let issuer ← if ← eat "granted" then do expect "by"; some <$> renameRoleSpec else pure none
  let cascade ← if grant then pure false else eat "cascade"
  if !grant && !cascade then let _ ← eat "restrict"; pure ()
  return ⟨if grant then .grant opt else .revoke only cascade,privs,targets,recipients,issuer⟩

private def alterForeignOptions (fuel : Nat) : Parser (List ForeignOption) := do
  expect "options"
  enclosedList fuel do
    if ← eat "drop" then return .drop (← attributeName)
    let setValue ← eat "set"
    let adding ← if setValue then pure false else eat "add"
    let n ← attributeName
    let .text v := (← pop).kind | fail "expected foreign option string"
    return if setValue then .set n v else if adding then .explicitAdd n v else .add n v

private def generatedWhen : Parser Bool := do
  if ← eat "always" then return true
  expect "by"; expect "default"; return false

private def identityNumber (kind : SequenceNumberKind) : Parser ColumnIdentityEdit := do
  match ← sequenceConstant with
  | .inl value =>
    return match kind with
      | .increment => .increment value | .start => .start value | .cache => .cache value
      | .restart => .restart (some value) | .min => .minimum (some value) | .max => .maximum (some value)
  | .inr text => return if kind == .restart then .numericRestart text else .numericLiteral kind text

private def columnSequenceOption (fuel : Nat) : Parser ColumnIdentityEdit := do
  if ← eat "generated" then return .generated (← generatedWhen)
  if ← eat "increment" then do let _ ← eat "by"; return ← identityNumber .increment
  if ← eat "start" then do let _ ← eat "with"; return ← identityNumber .start
  if ← eat "cache" then return ← identityNumber .cache
  if ← eat "logged" then return .logged true
  if ← eat "unlogged" then return .logged false
  if ← eat "sequence" then do expect "name"; return .sequenceName (← indexQualified fuel)
  if ← eat "restart" then do
    if ← eat "with" then return ← identityNumber .restart
    return ← alternative (identityNumber .restart) (pure (.restart none))
  let no ← eat "no"
  if ← eat "minvalue" then return ← if no then pure (.minimum none) else identityNumber .min
  if ← eat "maxvalue" then return ← if no then pure (.maximum none) else identityNumber .max
  expect "cycle"; return .cycle (!no)

private def alterConstraintDefinition (fuel : Nat) : Parser RelationConstraint := do
  let label ← if ← eat "constraint" then some <$> columnIdentifier else pure none
  if ← eat "check" then do
    expect "("; let e ← expression fuel 0; expect ")"
    return .check ⟨label,.check e,← assertionAttributes fuel⟩
  if ← eat "foreign" then do
    expect "key"
    let cols ← names fuel
    expect "references"
    let ref ← objectNameWithSteps fuel columnIdentifier
    let keys ← if ← isAt "(" then names fuel else pure []
    let mode ← keyMatch
    return .foreignKey label cols ref keys mode (← fkActions fuel) (← assertionAttributes fuel)
  if ← eat "exclude" then do
    let am ← if ← eat "using" then some <$> columnIdentifier else pure none
    let es ← enclosedList fuel (exclusionElement fuel)
    let index ← constraintIndexOptions fuel true
    let pred ← if ← eat "where" then do expect "("; let e ← expression fuel 0; expect ")"; pure (some e) else pure none
    return .exclusion label am es index pred (← assertionAttributes fuel)
  let primary ← eat "primary"
  if primary then expect "key" else expect "unique"
  let distinct ← if ← eat "nulls" then do let n ← eat "not"; expect "distinct"; pure (some (!n)) else pure none
  let target ← if ← eat "using" then do expect "index"; pure (.usingIndex (← columnIdentifier))
    else pure (.columns (← names fuel))
  let index ← constraintIndexOptions fuel true
  return .key label primary distinct target index.includes (← assertionAttributes fuel) index.options index.tablespace

private def relationEdit (fuel : Nat) (kind : RelationCommandKind) : Parser RelationAlterStep := do
  let save ← get
  if ← eat "cluster" then do expect "on"; return .cluster (some (← columnIdentifier))
  if ← eat "inherit" then return .inherit true (← objectNameWithSteps fuel columnIdentifier)
  if ← eat "no" then do expect "inherit"; return .inherit false (← objectNameWithSteps fuel columnIdentifier)
  if ← eat "of" then return .ofType (some (← indexQualified fuel))
  if ← eat "not" then do expect "of"; return .ofType none
  if ← eat "attach" then do
    expect "partition"; let child ← objectNameWithSteps fuel columnIdentifier
    return .attach child (← if kind == .index then pure none else some <$> foreignPartitionBound fuel)
  if ← eat "detach" then do
    expect "partition"; let child ← objectNameWithSteps fuel columnIdentifier
    let concurrently ← eat "concurrently"
    return .detach child concurrently (← eat "finalize")
  if ← eat "validate" then do expect "constraint"; return .validateConstraint (← columnIdentifier)
  if ← eat "owner" then do expect "to"; return .owner (← renameRoleSpec)
  if ← eat "options" then do set save; return .foreignOptions none (← alterForeignOptions fuel)
  if ← eat "add" then do
    if (← peek).kind.keyword matches .word "constraint" | .word "check" | .word "primary" | .word "unique" | .word "foreign" | .word "exclude" then
      return .constraint (← alterConstraintDefinition fuel)
    let _ ← eat "column"
    let guarded ← eat "if"
    if guarded then do expect "not"; expect "exists"
    return .column guarded (← foreignElement fuel false)
  if ← eat "drop" then
    if ← eat "constraint" then do
      let guarded ← renameGuard
      let n ← columnIdentifier
      let cascade ← eat "cascade"
      unless cascade do let _ ← eat "restrict"
      return .dropConstraint n guarded cascade
    else set save
  if ← eat "reset" then return .reloptions none true (← relationOptions fuel)
  if ← eat "set" then
    if ← eat "logged" then return .logged true
    if ← eat "unlogged" then return .logged false
    if ← isAt "(" then return .reloptions none false (← relationOptions fuel)
    if ← eat "without" then do expect "cluster"; return .cluster none
    if ← eat "access" then do expect "method"; return .accessMethod (← columnIdentifier)
    if ← eat "tablespace" then return .tablespace (← columnIdentifier)
    set save
  if ← eat "alter" then
    if ← eat "constraint" then return .alterConstraint (← columnIdentifier) (← assertionAttributes fuel)
    let _ ← eat "column"
    if let .number _ := (← peek).kind then
      let ordinal ← natural
      expect "set"; expect "statistics"
      return .statistics (.numbered ordinal) (← signedDomainInteger)
    let name ← columnIdentifier
    if ← isAt "options" then return .foreignOptions (some name) (← alterForeignOptions fuel)
    if ← eat "reset" then return .reloptions (some name) true (← relationOptions fuel)
    if ← eat "add" then do
      expect "generated"; let always ← generatedWhen; expect "as"; expect "identity"
      let opts ← if ← eat "(" then do
        let mut xs := #[]
        for _ in [:fuel] do
          if ← eat ")" then break
          xs := xs.push (← columnSequenceOption fuel)
        pure xs.toList
        else pure []
      return .addIdentity name always opts
    if ← eat "drop" then
      if ← eat "expression" then return .dropExpression name (← renameGuard)
      if ← eat "identity" then return .dropIdentity name (← renameGuard)
    else
      let beforeSet ← get
      if ← eat "set" then
        if ← eat "statistics" then return .statistics (.named name) (← signedDomainInteger)
        if ← isAt "(" then return .reloptions (some name) false (← relationOptions fuel)
        let _ ← eat "data"
      if ← eat "type" then do
        let t ← routineTypeName fuel
        let coll ← if ← eat "collate" then some <$> indexQualified fuel else pure none
        let usingExpr ← if ← eat "using" then some <$> expression fuel 0 else pure none
        return .changeType name t coll usingExpr
      set beforeSet
      let identityEdits := do
        let mut xs := #[]
        for _ in [:fuel] do
          if ← eat "set" then xs := xs.push (← columnSequenceOption fuel)
          else if ← isAt "restart" then xs := xs.push (← columnSequenceOption fuel)
          else break
        if xs.isEmpty then fail "expected identity alteration"
        return RelationAlterStep.changeIdentity name xs.toList
      if let some r ← alternative (some <$> identityEdits) (pure none) then return r
    set save
  return .legacy (← alterAction fuel)

/-- Setting actions have no nested lists. Stop at a punctuation token,
so commas inside quoted identifiers or comments never split a clause. -/
private def relationSettingStep : Parser RelationAlterStep := do
  let state ← get
  let start := (← peek).position.offset
  let rest := state.tokens.dropWhile fun tok =>
    !(tok.kind matches .symbol "," | .symbol ";" | .eof)
  let some endTok := rest.head? | fail "expected ALTER action"
  let sql := ((state.source.drop start).take (endTok.position.offset - start)).toString
  let .ok setting := RelationSettingsParser.parseSetting sql | fail "expected relation setting"
  set {state with tokens := rest}
  return match setting with
    | .statistics a n => .statistics a n
    | .logged b => .logged b
    | other => .setting other

private def relationAlterStep (fuel : Nat) (kind : RelationCommandKind) : Parser RelationAlterStep :=
  alternative (relationEdit fuel kind) relationSettingStep

private def relationAlteration (fuel : Nat) : Parser RelationAlteration := do
  expect "alter"
  let kind ← if ← eat "table" then pure RelationCommandKind.table else if ← eat "view" then pure .view
    else if ← eat "index" then pure .index else if ← eat "sequence" then pure .sequence
    else if ← eat "materialized" then do expect "view"; pure .materializedView
    else do expect "foreign"; expect "table"; pure .foreignTable
  if ← eat "all" then do
    expect "in"; expect "tablespace"
    let src ← columnIdentifier
    let roles ← if ← eat "owned" then do expect "by"; separated renameRoleSpec fuel else pure []
    expect "set"; expect "tablespace"; let dest ← columnIdentifier
    return ⟨kind,.allInTablespace src roles dest (← eat "nowait")⟩
  let guarded ← renameGuard
  let only ← eat "only"
  let parens ← if only then eat "(" else pure false
  let rel ← objectNameWithSteps fuel columnIdentifier
  if parens then expect ")"
  let descendants ← eat "*"
  let mode := if only then TruncateInheritance.only else if descendants then .explicitDescendants else .descendants
  return ⟨kind,.relation guarded mode rel (← separated (relationAlterStep fuel kind) fuel)⟩

private def renameCommand (fuel : Nat) : Parser RenameCommand := do
  expect "alter"
  if (← isAt "role") || (← isAt "user") || (← isAt "group") then
    let form ← if ← eat "user" then pure RoleAlias.user else if ← eat "group" then pure .group else do expect "role"; pure .role
    let old ← renameRoleSpec
    expect "rename"
    expect "to"
    let fresh ← renameRoleSpec
    if let .named a := old then
      if let .named b := fresh then
        if a != "none" && b != "none" then fail "use the role catalog command"
    return .reservedRole form old fresh
  if (← isAt "type") || (← isAt "domain") then
    let domain ← eat "domain"
    unless domain do expect "type"
    let names ← indexQualified fuel
    expect "rename"
    if ← eat "to" then return .rename (.catalog (.typeName domain names)) (← columnIdentifier)
    expect (if domain then "constraint" else "attribute")
    let old ← columnIdentifier
    expect "to"
    let fresh ← columnIdentifier
    let cascade ← eat "cascade"
    unless cascade do let _ ← eat "restrict"
    return .rename (.typeMember domain names old cascade) fresh
  let target ← renameCatalogTarget fuel
  expect "to"
  return .rename target (← columnIdentifier)

private def conversionDropSuffix : Parser Bool := do
  if ← eat "cascade" then return true
  let _ ← eat "restrict"
  return false

private def parseCastDDL (fuel : Nat) (create guarded : Bool) : Parser ConversionDDL := do
  expect "("
  let a ← routineTypeName fuel
  expect "as"
  let b ← routineTypeName fuel
  expect ")"
  unless create do return .dropCast guarded a b (← conversionDropSuffix)
  let method : CastMethod ← if ← eat "without" then do expect "function"; pure .binary
    else do
      expect "with"
      if ← eat "inout" then pure .inout else do expect "function"; pure (.function (← dropTarget fuel))
  let ctx : CastContext ← if ← eat "as" then do
      if ← eat "implicit" then pure .implicit else do expect "assignment"; pure .assignment
    else pure .explicit
  return .createCast a b method ctx

private def conversionDDL (fuel : Nat) : Parser ConversionDDL := do
  let create ← eat "create"
  unless create do expect "drop"
  let replace ← eat "or"
  if replace then expect "replace"
  let cast ← eat "cast"
  unless cast do expect "transform"
  let guarded ← eat "if"
  if guarded then expect "exists"
  if cast then return ← parseCastDDL fuel create guarded
  expect "for"
  let t ← routineTypeName fuel
  expect "language"
  let lang ← columnIdentifier
  unless create do return .dropTransform guarded t lang (← conversionDropSuffix)
  expect "("
  let arm := do
    let fromSql ← eat "from"
    unless fromSql do expect "to"
    expect "sql"; expect "with"; expect "function"
    return (fromSql,← dropTarget fuel)
  let xs ← separated arm fuel
  expect ")"
  return .createTransform replace t lang ((xs.find? (·.1)).map (·.2)) ((xs.find? (!·.1)).map (·.2))

private def conversionHead (second : PostgresGrammar.SourcePiece) (rest : List PostgresGrammar.SourcePiece) :=
  let isK := PostgresGrammar.TypedTokens.kind
  isK second "CAST" || isK second "TRANSFORM" || (isK second "OR" && rest[0]?.any (isK · "REPLACE") && rest[1]?.any (isK · "TRANSFORM"))

private def opFamilyHead (second : PostgresGrammar.SourcePiece) (rest : List PostgresGrammar.SourcePiece) :=
  PostgresGrammar.TypedTokens.kind second "OPERATOR" && rest.head?.any (fun p =>
    PostgresGrammar.TypedTokens.kind p "CLASS" || PostgresGrammar.TypedTokens.kind p "FAMILY")

private def foreignHead (second : PostgresGrammar.SourcePiece) (rest : List PostgresGrammar.SourcePiece) : Bool :=
  let kind := PostgresGrammar.TypedTokens.kind
  kind second "SERVER" || (kind second "FOREIGN" && rest.head?.any (kind · "DATA_P")) ||
    (kind second "USER" && rest.head?.any (kind · "MAPPING"))

/-- Parse one statement. Mixing numbered and anonymous parameters is rejected. -/
private def nestedDefinition (parsePL : PLFrame → String → Except ParseError PLProgram) (source : String) : Except ParseError Statement := do
  let lexed ← (PostgresGrammar.lex source).mapError (PostgresGrammar.TypedTokens.sourceError source)
  let prepared := (routineSource? lexed).getD source
  if let .ok r := runComplete prepared (routineDefinition parsePL) then return r
  if let .ok c := runComplete source foreignTableCommand false true then return .foreignTable c
  if let .ok c := ExtensionParser.parse source then return .extensionDDL c
  if let .ok c := runComplete source conversionDDL false true then return .conversionDDL c
  if let .ok c := runComplete source callableDefinition false true then return .callableDefinition c
  parseCatalogObject source

private def parsePLDepth : Nat → PLFrame → String → Except ParseError PLProgram
  | 0, _, _ => .error ⟨{},"PL/pgSQL nested declaration bound exceeded"⟩
  | fuel + 1, frame, body => do
    let prepared := match PostgresGrammar.lex body with
      | .ok source => routineStrings source
      | .error _ => body
    runComplete prepared (plBlock ⟨nestedDefinition (parsePLDepth fuel),[frame]⟩)

private def parsePLIn (frame : PLFrame) (body : String) : Except ParseError PLProgram :=
  parsePLDepth (body.length + 1) frame body

def parsePLBlock (body : String) : Except ParseError PLProgram := parsePLIn ⟨none,["found"],["found"]⟩ body

/-- Recover the original stored AS string for a declaration checked with
check_function_bodies disabled. Inline SQL bodies are analyzed during CREATE. -/
def quotedRoutineHeader? (source : String) : Option RoutineDeclaration := do
  let lexed ← (PostgresGrammar.lex source).toOption
  let prepared ← routineSource? lexed
  let .routineDeclaration r ← (runComplete prepared (routineDefinitionWith true parsePLIn)).toOption | none
  guard (!r.hasInlineBody && (r.languages == ["sql"] || r.languages == ["plpgsql"]))
  let [⟨_,none⟩] := r.sources | none
  return r

private def parseBase (source : String) : Except ParseError Statement :=
  match PostgresGrammar.leadingWord? source with
  | some head =>
    if head == "create" || head == "alter" then do
      let .ok lexed := PostgresGrammar.lex source | runComplete source statement
      if let first :: second :: rest := lexed.pieces then
        if head == "create" && rest.any (PostgresGrammar.TypedTokens.kind · "EXECUTE") &&
            ["TABLE","TEMP","TEMPORARY","LOCAL","GLOBAL","UNLOGGED"].any (PostgresGrammar.TypedTokens.kind second) then
          let normalized := String.intercalate " " (lexed.pieces.map objectTokenSql)
          if let .ok cmd := runComplete normalized executeInto false true then
            routineGrammar source
            return .executeInto cmd
        if head == "alter" && !["DATABASE","TABLESPACE"].any (PostgresGrammar.TypedTokens.kind second) &&
            rest.any (PostgresGrammar.TypedTokens.kind · "RENAME") then
          let normalized := String.intercalate " " (lexed.pieces.map renameSpelling)
          if let .ok c := runComplete normalized renameCommand false true then
            routineGrammar source
            if PostgresGrammar.TypedTokens.kind second "TABLE" then
              if let .ok legacy@(.alterTable ..) := runComplete normalized statement then return legacy
            return .objectRename c
        if head == "alter" && !["DATABASE","TABLESPACE"].any (PostgresGrammar.TypedTokens.kind second) &&
            rest.any (PostgresGrammar.TypedTokens.kind · "OWNER") then
          if let .ok c := runComplete source alterOwner false true then
            routineGrammar source
            return .objectOwner c
        if head == "alter" && ["TABLE","INDEX","VIEW","MATERIALIZED","FOREIGN","SEQUENCE"].any
            (PostgresGrammar.TypedTokens.kind second) then
          if let .ok c := RelationSettingsParser.parse source then
            routineGrammar source
            return .relationSettings c
          if let .ok cmd := runComplete source relationAlteration then
            routineGrammar source
            if let .ok legacy := runComplete source statement then return legacy
            return .relationAlteration cmd
        if head == "create" && RuleParser.starts lexed.pieces then
          routineGrammar source
          return .rule (← RuleParser.parse source (fun sql => runComplete sql (fun fuel => expression fuel 0))
            (fun sql => match runComplete sql withBody with
              | .ok b => pure (.statement b)
              | .error _ => RuleAction.mutation <$> runComplete sql mutationTree))
        if head == "create" && TriggerParser.starts lexed.pieces then
          routineGrammar source
          return .createTrigger (← TriggerParser.parse source (fun sql => runComplete sql (fun fuel => expression fuel 0)))
        if head == "alter" && ["AGGREGATE","COLLATION","CONVERSION_P","DOMAIN_P","EXTENSION","OPERATOR",
            "STATISTICS","TEXT_P","TYPE_P","FUNCTION","PROCEDURE","ROUTINE"].any (PostgresGrammar.TypedTokens.kind second) &&
            rest.any (PostgresGrammar.TypedTokens.kind · "SCHEMA") then
          let normalized := String.intercalate " " (lexed.pieces.map objectTokenSql)
          if let .ok cmd := runComplete normalized schemaMoveCommand false true then
            routineGrammar source
            -- A written IN limits lookup to input arguments. Keep it and
            -- any argument names in the typed signature. Unmarked positional
            -- arguments still round-trip through the existing ALTER identity.
            if let .catalog (.routine kind _ (some args) _) := cmd.target then
              if (kind == .procedure || kind == .routine) &&
                  args.any (fun a => a.mode != .unspecified || a.name.isSome) then
                return .schemaMove cmd
            if ["FUNCTION","PROCEDURE","ROUTINE"].any (PostgresGrammar.TypedTokens.kind second) then
              if let .ok old := AlterObjectParser.parse source lexed.pieces (fun sql => runComplete sql alterRoutineIdentity) then
                return .alterObject old
            return .schemaMove cmd
        if head == "create" && (PostgresGrammar.TypedTokens.kind second "AGGREGATE" ||
            (PostgresGrammar.TypedTokens.kind second "OR" && rest[1]?.any (PostgresGrammar.TypedTokens.kind · "AGGREGATE")) ||
            (PostgresGrammar.TypedTokens.kind second "OPERATOR" && !opFamilyHead second rest)) then
          routineGrammar source
          let normalized := String.intercalate " " (lexed.pieces.map objectTokenSql)
          return .callableDefinition (← runComplete normalized callableDefinition false true)
        if opFamilyHead second rest then
          routineGrammar source
          if let .ok cmd := runComplete source operatorFamilyCmd then return .opFamily cmd
          let normalized := String.intercalate " " (lexed.pieces.map objectTokenSql)
          return .writtenOpFamily (← runComplete normalized writtenOperatorFamily false true)
        if head == "alter" && PostgresGrammar.TypedTokens.kind second "OPERATOR" then
          routineGrammar source
          return .operatorObject (← runComplete source operatorObjectCmd false true)
        if head == "create" && HandlerParser.starts lexed.pieces then
          routineGrammar source
          return ← HandlerParser.parse source
        if head == "alter" && PostgresGrammar.TypedTokens.kind second "COLLATION" &&
            rest.any (PostgresGrammar.TypedTokens.kind · "REFRESH") then
          routineGrammar source
          return .refreshCollation (← AlterObjectParser.collationVersion source lexed.pieces)
        if head == "alter" && ["TABLE","SEQUENCE","FOREIGN","MATERIALIZED","VIEW","INDEX","TRIGGER","FUNCTION","PROCEDURE","ROUTINE"].any
            (PostgresGrammar.TypedTokens.kind second) && AlterObjectParser.accepts lexed.pieces then
          routineGrammar source
          return .alterObject (← AlterObjectParser.parse source lexed.pieces (fun sql => runComplete sql alterRoutineIdentity))
        if head == "alter" && ["FUNCTION","PROCEDURE","ROUTINE"].any (PostgresGrammar.TypedTokens.kind second) then
          routineGrammar source
          return .routineProperties (← RoutinePropertyParser.parse source lexed.pieces (fun sql => runComplete sql (alterRoutineIdentityWith true)))
        if head == "alter" && PostgresGrammar.TypedTokens.kind second "SYSTEM_P" then
          routineGrammar source
          return .systemConfig (← SystemConfigParser.parse source)
        if PostgresGrammar.TypedTokens.kind second "STATISTICS" then
          routineGrammar source
          return .statistics (← runComplete source statistics)
        if PostgresGrammar.TypedTokens.kind second "POLICY" then
          routineGrammar source
          if let .ok cmd := runComplete source policy then return .rowPolicy cmd
          let normalized := String.intercalate " " (lexed.pieces.map objectTokenSql)
          return .rowPolicy (← runComplete normalized policy false true)
        if PostgresGrammar.TypedTokens.kind second "EVENT" && rest.head?.any (PostgresGrammar.TypedTokens.kind · "TRIGGER") then
          routineGrammar source
          return .eventTrigger (← EventTriggerParser.parse source)
        if PostgresGrammar.TypedTokens.kind second "PUBLICATION" || PostgresGrammar.TypedTokens.kind second "SUBSCRIPTION" then
          routineGrammar source
          return .replicationDDL (← ReplicationParser.parse source (fun sql => runComplete sql (fun fuel => expression fuel 0)))
        if head == "create" && PostgresGrammar.TypedTokens.kind second "COLLATION" then
          routineGrammar source
          return .createCollation (← runComplete source createCollationCmd false true)
        if head == "create" && PostgresGrammar.TypedTokens.kind second "TEXT_P" && rest.head?.any (PostgresGrammar.TypedTokens.kind · "SEARCH") then
          routineGrammar source
          return .searchDefinition (← runComplete source createSearchCmd false true)
        if head == "alter" && PostgresGrammar.TypedTokens.kind second "TEXT_P" && rest.head?.any (PostgresGrammar.TypedTokens.kind · "SEARCH") then
          routineGrammar source
          return .textSearch (← TextSearchParser.parse source)
        if head == "create" && PostgresGrammar.TypedTokens.kind second "FOREIGN" && rest.head?.any (PostgresGrammar.TypedTokens.kind · "TABLE") then
          routineGrammar source
          return .foreignTable (← runComplete source foreignTableCommand)
        if foreignHead second rest then
          routineGrammar source
          return .foreignDDL (← ForeignParser.parse source)
        if head == "alter" && PostgresGrammar.TypedTokens.kind second "DEFAULT" then
          routineGrammar source
          return .defaultPrivileges (← DefaultPrivilegeParser.parse source)
        let persistence := fun t => if PostgresGrammar.TypedTokens.kind t "UNLOGGED" then some TablePersistence.unlogged
          else if ["TEMP","TEMPORARY"].any (PostgresGrammar.TypedTokens.kind t) then some .temporary else none
        if head == "create" then
          let decorated := if ["LOCAL","GLOBAL"].any (PostgresGrammar.TypedTokens.kind second) then rest else second :: rest
          if let p :: seq :: tail := decorated then
            if let some kind := persistence p then
              if PostgresGrammar.TypedTokens.kind seq "SEQUENCE" then
                routineGrammar source
                return .sequenceDDL (← SequenceParser.parse source true tail kind)
        if PostgresGrammar.TypedTokens.kind second "SEQUENCE" then
          routineGrammar source
          return .sequenceDDL (← SequenceParser.parse source (head == "create") rest)
        if head == "create" && (PostgresGrammar.TypedTokens.kind second "MATERIALIZED" ||
            (PostgresGrammar.TypedTokens.kind second "UNLOGGED" && rest.head?.any (PostgresGrammar.TypedTokens.kind · "MATERIALIZED")) ||
            ((PostgresGrammar.TypedTokens.kind second "TABLE" ||
              (["TEMP","TEMPORARY","LOCAL","GLOBAL","UNLOGGED"].any (PostgresGrammar.TypedTokens.kind second) &&
                (rest.take 2).any (PostgresGrammar.TypedTokens.kind · "TABLE"))) && asAtTop rest)) then
          routineGrammar source
          return ← runComplete source queryInto
        if PostgresGrammar.TypedTokens.kind second "TYPE_P" then
          let normalized := String.intercalate " " (lexed.pieces.map objectTokenSql)
          if head == "create" then
            if let .ok cmd := runComplete normalized structuredTypeCmd false true then
              routineGrammar source
              return .structuredType cmd
          if let .ok cmd := runComplete normalized baseTypeCmd false true then
            routineGrammar source
            if let .settings [⟨"storage", some v⟩] := cmd.edit then
              if let some setting := (match v with | .name [n] | .keyword n => some n | _ => none) then
                if let [n] := cmd.target then return .typeDefinition ⟨none,n,.storage setting⟩
                if let [ns,n] := cmd.target then return .typeDefinition ⟨some ns,n,.storage setting⟩
            return .baseType cmd
        if definitionHead second rest then
          routineGrammar source
          if PostgresGrammar.TypedTokens.kind second "DOMAIN_P" then
            if let .ok defn := runComplete source typeDefinition then return .typeDefinition defn
            return .writtenDomain (← runComplete source writtenDomain)
          if let .ok defn := runComplete source typeDefinition then return .typeDefinition defn
          if head == "alter" then
            let normalized := String.intercalate " " (lexed.pieces.map objectTokenSql)
            return .structuredType (← runComplete normalized alterCompositeCmd false true)
          return .typeDefinition (← runComplete source typeDefinition)
        if conversionHead second rest then
          routineGrammar source
          return .conversionDDL (← runComplete source conversionDDL)
        if PostgresGrammar.TypedTokens.kind second "EXTENSION" then
          routineGrammar source
          if let .ok cmd := ExtensionParser.parse source then return .extensionDDL cmd
          return ← parseCatalogObject source
        if PostgresGrammar.TypedTokens.kind second "TABLESPACE" then
          routineGrammar source
          return .tablespaceDDL (← TablespaceParser.parse source)
        if PostgresGrammar.TypedTokens.kind second "DATABASE" then
          return .databaseDDL (← DatabaseParser.parse source head rest)
        if let some alias := RoleParser.alias? second then
          routineGrammar source
          return .roleDDL (← RoleParser.parseAfterAlias source head alias rest)
        if head == "create" && (PostgresGrammar.TypedTokens.kind second "INDEX" || PostgresGrammar.TypedTokens.kind second "UNIQUE") then
          routineGrammar source
          let prepared := String.join (lexed.pieces.map fun p =>
            p.trivia ++ if PostgresGrammar.TypedTokens.kind p "IDENT" then
              (p.value?.map (fun n => "\"" ++ n.replace "\"" "\"\"" ++ "\"")).getD p.token.lexeme
            else p.token.lexeme) ++ lexed.trailing
          match runComplete prepared statement with
          | .ok simple => return simple
          | .error _ =>
            -- Keep the scalar parser's keyword-like function heads, including COUNT(*).
            -- The token adapter handles Unicode escapes and other scanner normalization.
            match runComplete source writtenIndexCmd false true with
            | .ok cmd => return .indexDefinition cmd
            | .error _ => return .indexDefinition (← runComplete prepared writtenIndexCmd false true)
        if PostgresGrammar.TypedTokens.kind second "TYPE_P" then
          return .enumDDL (← EnumParser.parseAfterType source (head == "create") rest)
        if PostgresGrammar.TypedTokens.kind first "CREATE" && PostgresGrammar.TypedTokens.kind second "SCHEMA" then
          return .createSchema (← CreateSchemaParser.parseAfterSchema source rest)
      match routineSource? lexed with
      | some prepared => do
        routineGrammar source
        runComplete prepared (routineDefinition parsePLIn)
      | none => do
        let cmd ← runComplete source statement
        if cmd matches .view .. then routineGrammar source
        return cmd
    else if head == "security" then do
      routineGrammar source
      return .securityLabel (← runComplete source securityLabel)
    else if head == "load" then do
      routineGrammar source
      return .loadLibrary (← AlterObjectParser.library source)
    else if head == "copy" then do
      routineGrammar source
      let compact := fun sql => runComplete sql fun fuel => do
        if ← eat "merge" then
          let .merge cmd ← mergeStatement fuel | fail "expected MERGE"
          return CopySubject.merge cmd
        return .statement (← withBody fuel)
      -- Keep compact subjects and the existing SELECT INTO detachment.
      -- Written mutations preserve partial targets, grouped assignments and WITH.
      let body := fun sql => match compact sql with
        | .ok cmd => .ok cmd
        | .error err => match runComplete sql mutationTree with
          | .ok (.selectQuery ..) | .error _ => .error err
          | .ok tree => .ok (CopySubject.mutation tree)
      return .copyCommand (← CopyParser.parse source body (fun sql => runComplete sql (fun fuel => expression fuel 0)))
    else if head == "import" then do
      routineGrammar source
      return .foreignTable (← runComplete source foreignTableCommand)
    else if head == "refresh" then do
      routineGrammar source
      return .materialization (← runComplete source materialization)
    else if ["cluster","reindex"].contains head then do
      routineGrammar source
      return .indexMaintenance (← MaintenanceParser.parseIndex source)
    else if ["vacuum","analyze","analyse"].contains head then do
      routineGrammar source
      return .maintenance (← MaintenanceParser.parse source)
    else if head == "comment" then do
      routineGrammar source
      if let .ok cmd := CommentParser.parse source then return .commentOn cmd
      return ← parseCatalogObject source
    else if head == "grant" || head == "revoke" then do
      let lexed ← (PostgresGrammar.lex source).mapError (PostgresGrammar.TypedTokens.sourceError source)
      routineGrammar source
      match MembershipParser.parse source (head == "grant") (lexed.pieces.drop 1) with
      | .ok edit => return .roleDDL ⟨.role,edit⟩
      | .error e =>
        if lexed.pieces.any (PostgresGrammar.TypedTokens.kind · "ON") then
          if let .ok basic := ObjectPrivilegeParser.parse source then return .objectPrivileges basic
          let adapted := String.intercalate " " (lexed.pieces.map objectTokenSql)
          return .extendedPrivileges (← runComplete adapted extendedPrivileges false true)
        throw e
    else if head == "reassign" then do
      routineGrammar source
      let lexed ← (PostgresGrammar.lex source).mapError (PostgresGrammar.TypedTokens.sourceError source)
      return .ownedCommand (← RoleParser.owned source true (lexed.pieces.drop 2))
    else if head == "drop" then do
      if let .ok lexed := PostgresGrammar.lex source then
        if let _ :: second :: rest := lexed.pieces then
          if ["FUNCTION","PROCEDURE","ROUTINE","TABLE","TYPE_P","DOMAIN_P","EXTENSION","INDEX","MATERIALIZED","SEQUENCE","VIEW",
              "TRIGGER","RULE","POLICY","COLLATION","CONVERSION_P","STATISTICS","TEXT_P","EVENT","ACCESS","PROCEDURAL",
              "LANGUAGE","SCHEMA","SERVER","PUBLICATION"].any
              (PostgresGrammar.TypedTokens.kind second) || (PostgresGrammar.TypedTokens.kind second "FOREIGN" &&
              rest.head?.any (fun p => ["DATA_P","TABLE"].any (PostgresGrammar.TypedTokens.kind p))) then
            routineGrammar source
            let normalized := String.intercalate " " (lexed.pieces.map objectTokenSql)
            return ← runComplete normalized statement false true
          if opFamilyHead second rest then
            routineGrammar source
            if let .ok cmd := runComplete source operatorFamilyCmd then return .opFamily cmd
            let normalized := String.intercalate " " (lexed.pieces.map objectTokenSql)
            return .writtenOpFamily (← runComplete normalized writtenOperatorFamily false true)
          if PostgresGrammar.TypedTokens.kind second "OPERATOR" || PostgresGrammar.TypedTokens.kind second "AGGREGATE" then
            routineGrammar source
            return .operatorObject (← runComplete source operatorObjectCmd false true)
          if PostgresGrammar.TypedTokens.kind second "OWNED" then
            routineGrammar source
            return .ownedCommand (← RoleParser.owned source false rest)
          if conversionHead second rest then
            routineGrammar source
            return .conversionDDL (← runComplete source conversionDDL)
          if PostgresGrammar.TypedTokens.kind second "SUBSCRIPTION" then
            routineGrammar source
            return .replicationDDL (← ReplicationParser.parse source (fun sql => runComplete sql (fun fuel => expression fuel 0)))
          if PostgresGrammar.TypedTokens.kind second "USER" && rest.head?.any (PostgresGrammar.TypedTokens.kind · "MAPPING") then
            routineGrammar source
            return .foreignDDL (← ForeignParser.parse source)
          if PostgresGrammar.TypedTokens.kind second "TABLESPACE" then
            routineGrammar source
            return .tablespaceDDL (← TablespaceParser.parse source)
          if PostgresGrammar.TypedTokens.kind second "DATABASE" then
            return .databaseDDL (← DatabaseParser.parse source head rest)
          if let some alias := RoleParser.alias? second then
            routineGrammar source
            return .roleDDL (← RoleParser.parseAfterAlias source head alias rest)
      let cmd ← runComplete source statement
      if cmd matches .dropRoutine _ | .routineRemoval _ | .objectRemoval _ then routineGrammar source
      return cmd
    else if ["declare", "fetch", "move", "close"].contains head then
      Statement.cursor <$> CursorParser.parse source (fun sql => runComplete sql query)
    else if ["prepare","commit","rollback"].contains head then do
      if let some cmd := TransactionParser.twoPhase? source then return .twoPhase cmd
      if head == "prepare" then runComplete source statement else Statement.transaction <$> TransactionParser.parse source
    else if head == "call" then do
      routineGrammar source
      runComplete source statement
    else if head == "do" then do
      routineGrammar source
      let opts ← PostgresGrammar.TypedTokens.parseWith source doOptions
      if let some body := plOptionBody? opts then
        match parsePLBlock body with
        | .ok block => return .doBlock block
        | .error e =>
          if missingPLBlock body || (plStructureError? body).isSome then return .doOptions opts
          throw {e with message := "in PL/pgSQL body: " ++ e.message}
      return .doOptions opts
    else if head == "lock" then Statement.transactionControl <$> TransactionControlParser.parse source
    else if ["set", "reset", "show"].contains head then do
      if head == "set" then
        let tokens ← (PostgresGrammar.lex source).mapError (PostgresGrammar.TypedTokens.sourceError source)
        if tokens.pieces[1]?.any (PostgresGrammar.TypedTokens.kind · "CONSTRAINTS") then
          return .transactionControl (← TransactionControlParser.parse source)
      return .guc (← GucParser.parse source)
    else if head == "truncate" then Statement.truncate <$> TruncateParser.parse source
    else if TransactionParser.keywords.contains head then Statement.transaction <$> TransactionParser.parse source
    else if UtilityParser.keywords.contains head then Statement.utility <$> UtilityParser.parse source
    else runComplete source statement
  | none => runComplete source statement

/-- Preserve a non-leftmost INTO as part of the child query. Detached
outer targets and ordinary subqueries still use their original paths. -/
private def misplacedInto (fuel : Nat) : Parser Statement := do
  let child := fun (wrapped : Bool) => do
    if wrapped then expect "("
    unless ← isAt "select" do fail "expected SELECT with an INTO target"
    let (q,some t) ← nestedMutationQuery fuel | fail "missing child target"
    unless q.body matches .select _ do fail "expected a simple target-bearing query"
    if wrapped then expect ")"
    pure (q,t)
  alternative (do
    expect "select"
    let (q,t) ← child true
    let alias ← if ← eat "as" then some <$> columnIdentifier else pure none
    return .misplacedInto (.scalar alias) t q) do
    let l ← queryAtom fuel
    let op ← if ← eat "union" then pure SetOp.union
      else if ← eat "except" then pure .except else do expect "intersect"; pure .intersect
    let all ← eat "all"
    unless all do discard (eat "distinct")
    let (q,t) ← child (← isAt "(")
    return .misplacedInto (.right l op all) t q

private def parseInto (source : String) : Except ParseError Statement := do
  match parseBase source with
  | .ok stmt => return stmt
  | .error err =>
    unless source.toLower.contains "into" do throw err
    let some (target,stripped) := SelectIntoParser.detach source | do
      let .ok bad := runComplete source misplacedInto | throw err
      routineGrammar source
      return bad
    match ← parseBase stripped with
    | .query q => return .selectInto target q
    | .queryInto cmd => return .queryInto {cmd with innerInto := some target}
    | .materialization (.create mv guarded sc n aliases q data) =>
      let d : IntoDestination := ⟨⟨n,sc,none⟩,.permanent,guarded,aliases,none,[],false,none,none⟩
      return .queryInto ⟨d,mv,q,data,some target⟩
    | .view (.create ns n aliases q) => return .view (.define ⟨ns,n,aliases,q,false,false,.permanent,[],none,some target⟩)
    | .view (.define d) => return .view (.define {d with into := some target})
    | _ => throw err

private def schemaElement : Statement → Option SchemaElement
  | .createTable c => some (.table c)
  | .createIndex c => some (.index c)
  | .indexDefinition c => some (.indexDefinition c)
  | .sequenceDDL c => if c.create then some (.sequence c) else none
  | .createTrigger c => some (.trigger c)
  | .objectPrivileges c => some (.grant c)
  | .extendedPrivileges c => some (.extendedGrant c)
  | .view (.define d) => some (.view d)
  | .view (.create ns n names q) => some (.view ⟨ns,n,names,q,false,false,.permanent,[],none,none⟩)
  | _ => none

/-- Use the PostgreSQL schema_stmt reductions to delimit adjacent statements,
including nested views and string literals that contain SQL keywords. -/
private def parseSchemaElements (sql : String) (fallback : ParseError) : Except ParseError Statement := do
  let .ok parsed := PostgresGrammar.parse sql | throw fallback
  let some (_,symbol) := PostgresGrammar.Generated.nonterminals.find? (·.1 == "schema_stmt") | throw fallback
  let parts := productionTokens PostgresGrammar.Generated.grammar symbol parsed.grammatical.tree
  let some first := parts.head?.bind List.head? | throw fallback
  let bytes := sql.toUTF8
  let some head := String.fromUTF8? (bytes.extract 0 first.startOffset) | throw fallback
  let .createSchema header ← parseBase head | throw fallback
  let elements ← parts.mapM fun ts => do
    let some start := ts.head? | throw fallback
    let some stop := ts.getLast? | throw fallback
    let some text := String.fromUTF8? (bytes.extract start.startOffset stop.endOffset) | throw fallback
    let some child := schemaElement (← parseInto text) | throw fallback
    return child
  return .schemaElements header elements

private def parseWrittenMutation (source : String) (original : ParseError) : Except ParseError Statement := do
  let head := PostgresGrammar.leadingWord? source
  if head == some "prepare" then
    let .ok cmd := runComplete source (fun fuel => do
      expect "prepare"
      let name ← columnIdentifier
      let (types,written) ← prepareTypes fuel
      expect "as"
      let tree ← mutationTree fuel
      let body := match tree with
        | .selectQuery q (some t) => PreparedBody.selectInto t q
        | .selectQuery q none => .query q
        | other => .mutation other
      pure (PreparedQuery.mk name types body written)) | throw original
    routineGrammar source
    return .prepared (.prepare cmd)
  unless head.any (["insert","update","delete","merge","with"].contains ·) do throw original
  let .ok tree := runComplete source mutationTree | throw original
  routineGrammar source
  return .mutationTree tree

private def derivedStatement? (source : String) : Option Statement := do
  guard (PostgresGrammar.leadingWord? source == some "select")
  let low := source.toLower
  guard (low.contains "into" || low.contains "with")
  let (surrounding,inner) ← SelectIntoParser.derivedInput? source
  let outer ← (runComplete surrounding query).toOption
  let .select core := outer.body | none
  let (alias,columns,lateral) ← match core.source with
    | some (.derived _ n ns lat) => some (some n,ns,lat)
    | some (.derivedAnonymous _ lat) => some (none,[],lat)
    | _ => none
  let child ← (runComplete inner mutationTree).toOption
  match child with
  | .selectQuery _ (some _) | .common .. =>
    let frame := {outer with body := .select {core with source := none}}
    return .mutationTree (.derivedRange frame child alias columns lateral)
  | _ => none

private def parseWithMutations (source : String) : Except ParseError Statement :=
  match parseInto source with
  | .ok s => .ok s
  | .error e => match parseWrittenMutation source e with
    | .ok statement => .ok statement
    | .error reason => match derivedStatement? source with
      | some candidate => .ok candidate
      | none => .error reason

private def parseSingle (source : String) : Except ParseError Statement :=
  if PostgresGrammar.leadingWord? source == some "explain" then parseExplained source parseWithMutations
  else match parseWithMutations source with
    | .error e => if PostgresGrammar.leadingWord? source == some "create" && source.toLower.contains "schema"
      then parseSchemaElements source e else .error e
    | ok => ok

/-- The direct routine_body_stmt children of the outer BEGIN ATOMIC.
An inner function declaration can have its own block, which is a single step
here and gets its own recursive parse. -/
private def atomicPieces (source : String) (fallback : ParseError) :
    Except ParseError (RoutineDeclaration × List (AtomicStep String)) := do
  unless source.toLower.contains "atomic" do throw fallback
  let .ok parsed := PostgresGrammar.parse source | throw fallback
  let some (_,bodySymbol) := PostgresGrammar.Generated.nonterminals.find? (·.1 == "opt_routine_body") | throw fallback
  let [body] := productionTokens PostgresGrammar.Generated.grammar bodySymbol parsed.grammatical.tree | throw fallback
  let first :: _ := body | throw fallback
  let some last := body.getLast? | throw fallback
  let trailing := parsed.lexical.tokens.filter (fun t => t.startOffset ≥ last.endOffset)
  unless first.lexeme.toLower == "begin" && trailing.map (·.lexeme) ∈ [[],[";"]] do throw fallback
  let some header := String.fromUTF8? (source.toUTF8.extract 0 first.startOffset) | throw fallback
  let .ok lexed := PostgresGrammar.lex header | throw fallback
  let some prepared := routineSource? lexed | throw fallback
  let .ok (.routineDeclaration d) := runComplete prepared (routineDefinitionWith true parsePLIn) | throw fallback
  let some (_,commandSymbol) := PostgresGrammar.Generated.nonterminals.find? (·.1 == "routine_body_stmt") | throw fallback
  let mut steps := #[]
  for tokens in productionTokens PostgresGrammar.Generated.grammar commandSymbol parsed.grammatical.tree do
    let first :: rest := tokens | continue  -- an empty stmt between semicolons
    let some last := tokens.getLast? | throw fallback
    let isReturn := first.lexeme.toLower == "return"
    let start := if isReturn then (rest.headD first).startOffset else first.startOffset
    let some text := String.fromUTF8? (source.toUTF8.extract start last.endOffset) | throw fallback
    if isReturn then
      let expr ← runComplete text (fun depth => expression depth 0)
      steps := steps.push (AtomicStep.returnValue expr)
    else steps := steps.push (.command text)
  return (d,steps.toList)

private def parseNested : Nat → String → Except ParseError Statement
  | 0, _ => .error ⟨{},"SQL routine nesting bound exceeded"⟩
  | fuel + 1, source => do
    let stmt ← match parseSingle source with
      | .ok stmt => pure stmt
      | .error original => do
        let (d,steps) ← atomicPieces source original
        let children : List (AtomicStep Statement) ← steps.mapM fun
          | .returnValue e => pure (.returnValue e)
          | .command sql => do pure (.command (← parseNested fuel sql))
        pure (.atomicRoutine d children)
    let .routineDeclaration r := stmt | return stmt
    unless r.languages == ["sql"] && r.parsedBody.isNone do return stmt
    let [⟨text,none⟩] := r.sources | return stmt
    -- An invalid body is a valid raw CREATE. Its language validator owns the error.
    if (PostgresGrammar.routineBodyError? text).isSome then return stmt
    let children ← quotedCommands text
    return .quotedRoutine r (← children.mapM (parseNested fuel))

def parse (source : String) : Except ParseError Statement :=
  parseNested (source.length + 1) source

/-- Parse a scalar expression, including explicit casts and nested queries. -/
def parseExpression (source : String) : Except ParseError Expr :=
  runComplete source (fun fuel => expression fuel 0)
/-- Parse one supported concrete type, preserving its type modifiers. -/
def parseDataType (source : String) : Except ParseError DataType :=
  runComplete source fun fuel => do
    modify fun state => {state with catalogMetadata := true}
    dataType fuel

/-- Parse comma-separated concrete parameter declarations. A trailing `?`
marks a nullable declaration; commas inside type modifiers stay inside the
type. This is metadata syntax, not SQL parameter-value interpolation. -/
def parseParameterDeclarations (source : String) : Except ParseError (List (DataType × Bool)) :=
  runComplete source fun fuel => do
    modify fun state => {state with catalogMetadata := true}
    if (← peek).kind == .eof then return []
    separated (do
      let start ← peek
      let type ← alternative (dataType fuel) (do
        let typeName ← match (← pop).kind.keyword with
          | .word "int32" => pure TypeName.int
          | .word "int64" => pure .bigInt
          | .word "float32" => pure .real
          | .word "float64" | .word "double" => pure .doublePrecision
          | _ => fail "unsupported parameter type"
        pure {name := typeName})
      let type := match start.kind, type.name with
        | .word _, .named none "int32" => {type with name := .int}
        | .word _, .named none "int64" => {type with name := .bigInt}
        | .word _, .named none "float32" => {type with name := .real}
        | .word _, .named none "float64" => {type with name := .doublePrecision}
        | _, _ => type
      let nullable ← match (← peek).kind with
        | .symbol "?" => do let _ ← pop; pure true
        | _ => pure false
      pure (type, nullable)) fuel
/-- Uniform query entry point, independent of legacy SELECT AST dispatch. -/
def parseQuery (source : String) : Except ParseError Query := runComplete source query

/-- SQLite parameter identities, preserved identifier spelling, non-nesting
comments, and left-associative compound/join precedence. Target-profile
coverage is checked separately by the rendering boundary. -/
def parseSQLiteQuery (source : String) : Except ParseError Query := runComplete source query true

def parseSQLite (source : String) : Except ParseError Statement := runComplete source statement true

/-- Decode the Typename AST after a caller has established the type-name entry
grammar. Generic keyword type names remain distinct from SQL-standard types. -/
def parseFragmentType (source : String) : Except ParseError RoutineTargetType :=
  runComplete source (fun fuel => alternative (routineTypeName fuel) (do
    let setOf ← eat "setof"
    let name ← attributeName
    let path := name :: (← nameTail fuel)
    let modifiers ← if ← eat "(" then do
      let xs ← separated (expression fuel 0) fuel
      expect ")"; pure xs
      else pure []
    let leaf := path.getLastD name
    let ns := path.dropLast.getLast?
    let t ← objectTypeBounds fuel setOf ⟨.named ns leaf,[]⟩
    if path.length > 2 || !modifiers.isEmpty then return .modified t modifiers path.dropLast.dropLast
    return .named t)) false true

/-- The grammar already separated the assignment operator from SQL expressions
inside subscripts. Parameter and identifier targets have distinct constructors. -/
def parseFragmentTarget (source : String) : Except ParseError ((Name ⊕ Nat) × List RoutineNameStep) :=
  runComplete source (fun fuel => do
    let target ← match (← peek).kind with
      | .parameter (.numbered n) => do let _ ← pop; pure (Sum.inr n)
      | _ => Sum.inl <$> columnIdentifier
    let steps ← assignmentSteps fuel
    if steps.dropLast.any (fun s => s matches .star) then fail "improper use of *"
    return (target,steps)) false true

end SQLean.Advanced
