/-! Bounded SQL/JSON path input rules for PostgreSQL 16.15. The input is the
decoded SQL string. Only the grammar and input-time checks in jsonpath_gram.y,
jsonpath_scan.l and jsonpath.c are in scope. Evaluating the path, resolving
variables and interpreting datetime templates occur later. A false result
leaves the static judgment open. -/
namespace SQLean.SelectContract.JsonPathInput

private inductive Token where
  | word (value : String)
  | string (value : String)
  | number (value : String)
  | symbol (value : String)
  | variable
  deriving BEq

private abbrev Tokens := List Token

private def quoted : List Char → List Char → Option (String × List Char)
  | [], _ => none
  | '"' :: tail, acc => some (String.ofList acc.reverse, tail)
  | '\\' :: c :: tail, acc => do
    let decoded ← match c with
      | '"' | '\\' | '/' => some c
      | 'n' => some '\n'
      | 'r' => some '\r'
      | 't' => some '\t'
      | _ => none
    quoted tail (decoded :: acc)
  | c :: tail, acc => do
    guard (c.toNat ≥ 32 && c != '\\')
    quoted tail (c :: acc)

private def nameChar (c : Char) := c.isAlphanum || c == '_'

private def numeric (chars : List Char) : Option (Token × List Char) := do
  let whole := chars.takeWhile Char.isDigit
  guard (whole.length ≤ 64 && (whole.length == 1 || whole.head? != some '0'))
  let mut rest := chars.drop whole.length
  let mut text := String.ofList whole
  if let '.' :: tail := rest then
    -- A trailing decimal point belongs to the number. It cannot start
    -- a key accessor, even if followed immediately by an identifier.
    let digits := tail.takeWhile Char.isDigit
    guard (!digits.isEmpty && digits.length ≤ 64)
    text := text ++ "." ++ String.ofList digits
    rest := tail.drop digits.length
  guard (!rest.head?.any nameChar)
  return (.number text, rest)

private def token (chars : List Char) : Option (Token × List Char) := do
  let c :: tail := chars | none
  if c == '"' then
    let (text, rest) ← quoted tail []
    return (.string text, rest)
  if c == '$' then
    if let '"' :: xs := tail then
      let (_, rest) ← quoted xs []
      return (.variable, rest)
    let name := tail.takeWhile nameChar
    if !name.isEmpty then return (.variable, tail.drop name.length)
  if c.isDigit then return ← numeric chars
  if nameChar c then
    let word := chars.takeWhile nameChar
    let value := String.ofList word
    -- null, true, false alone are case sensitive. The other keywords
    -- are case insensitive. Any keyword can still be a member name.
    let key := value.toLower
    let name := if ["true","false","null"].contains key then value else key
    return (.word name, chars.drop word.length)
  if let d :: ds := tail then
    let op := String.ofList [c,d]
    guard (op != "/*")
    if ["&&","||","**","==","!=","<>","<=",">="].contains op then return (.symbol op, ds)
  guard ("$@.[]{}(),?+-*/%<>!".toList.contains c)
  return (.symbol (String.singleton c), tail)

private def lex (s : String) : Option Tokens := do
  guard (s.utf8ByteSize ≤ 2048)
  let mut rest := s.toList
  let mut result := []
  for _ in [:256] do
    rest := rest.dropWhile fun c => [' ','\t','\r','\n','\x0c'].contains c
    if rest.isEmpty then return result.reverse
    let (t, tail) ← token rest
    result := t :: result
    rest := tail
  none

private def bound : Tokens → Option Tokens
  | .word "last" :: ts => some ts
  | .number n :: ts => if n.toNat?.any (· ≤ 2147483647) then some ts else none
  | _ => none

private def memberStep : Tokens → Option Tokens
  | .symbol "**" :: .symbol "{" :: ts => do
    let single ← bound ts
    let rest ← match single with
      | .word "to" :: tail => bound tail
      | _ => some single
    let .symbol "}" :: tail := rest | none
    return tail
  | .symbol "*" :: ts | .symbol "**" :: ts | .string _ :: ts => some ts
  | .word "datetime" :: .symbol "(" :: .string _ :: .symbol ")" :: ts => some ts
  | .word method :: .symbol "(" :: .symbol ")" :: ts => do
    guard (["abs","size","type","floor","double","ceiling","datetime","keyvalue"].contains method)
    return ts
  | .word _ :: ts => some ts
  | _ => none

/-- The regex compiler is called during path input. Cover quoted patterns,
plain literals, start/end anchors, dot-star and simple backspace escapes.
Leave general AREs and the extended flag to a larger regex judgment. -/
private def simplePattern : List Char → Bool
  | [] | ['$'] => true
  | '.' :: '*' :: cs | '\\' :: 'b' :: cs => simplePattern cs
  | c :: cs => (nameChar c || c == ' ' || c == '.') && simplePattern cs

private def regexStep (pattern : String) (ts : Tokens) : Option Tokens := do
  let (flags,rest) := match ts with
    | .word "flag" :: .string value :: tail => (value,tail)
    | other => ("",other)
  guard (flags.toList.all (fun c => ['i','s','m','q'].contains c))
  guard (pattern.length ≤ 128 && (flags.contains 'q' ||
    simplePattern (pattern.dropPrefix "^").toString.toList))
  return rest

private structure Scope where
  inFilter : Bool := false
  inIndex : Bool := false

private inductive Level where
  | factor | arithmetic | comparison | full
  deriving BEq

/-- The Boolean marks a predicate, as distinct from a path value. The grammar
allows a predicate as a value only with parentheses and a following accessor.
The operator precedence within each class does not affect input validity. -/
private def parse : Nat → Level → Scope → Tokens → Option (Bool × Tokens)
  | 0, _, _, _ => none
  | depth + 1, level, ctx, input => do
    let negate := input.head? == some (.symbol "!")
    let start := if negate then input.drop 1 else input
    let head :: ts := start | none
    let mut rest := ts
    let mut predicate := false
    let mut grouped := false
    match head with
    | .word "exists" =>
      let .symbol "(" :: args := ts | none
      let (false, .symbol ")" :: tail) ← parse depth .arithmetic ctx args | none
      predicate := true
      rest := tail
    | .symbol "(" =>
      let (p, .symbol ")" :: tail) ← parse depth .full ctx ts | none
      grouped := true
      predicate := p
      rest := tail
    | .symbol "+" | .symbol "-" =>
      let (false, tail) ← parse depth .factor ctx ts | none
      rest := tail
    | .symbol "@" => guard ctx.inFilter
    | .word "last" => guard ctx.inIndex
    | .symbol "$" | .number _ | .string _ | .variable
    | .word "true" | .word "false" | .word "null" => pure ()
    | _ => none
    if negate then
      guard predicate
    else if !predicate || grouped then
      for _ in [:rest.length] do
        match rest with
        | .symbol "." :: tail => rest ← memberStep tail
        | .symbol "[" :: .symbol "*" :: .symbol "]" :: tail => rest := tail
        | .symbol "[" :: tail =>
          let scope := {ctx with inIndex := true}
          let mut indices := tail
          for _ in [:tail.length] do
            let (false, after) ← parse depth .arithmetic scope indices | none
            indices := after
            if let .word "to" :: last := after then
              let (false, stop) ← parse depth .arithmetic scope last | none
              indices := stop
            let .symbol "," :: next := indices | break
            indices := next
          let .symbol "]" :: next := indices | none
          rest := next
        | .symbol "?" :: .symbol "(" :: tail =>
          let (true, .symbol ")" :: next) ← parse depth .full {ctx with inFilter := true} tail | none
          rest := next
        | _ => break
        predicate := false
      if predicate then
        if let .word "is" :: .word "unknown" :: tail := rest then rest := tail
    if level != .factor && !predicate then
      for _ in [:rest.length] do
        let .symbol op :: tail := rest | break
        if !["+","-","*","/","%"].contains op then break
        let (false, next) ← parse depth .factor ctx tail | none
        rest := next
    if (level == .comparison || level == .full) && !predicate then
      match rest with
      | .symbol op :: tail =>
        if ["==","!=","<>","<",">","<=",">="].contains op then
          let (false, next) ← parse depth .arithmetic ctx tail | none
          rest := next
          predicate := true
      | .word "starts" :: .word "with" :: (.string _ :: tail)
      | .word "starts" :: .word "with" :: (.variable :: tail) =>
        rest := tail
        predicate := true
      | .word "like_regex" :: .string pattern :: tail =>
        rest ← regexStep pattern tail
        predicate := true
      | _ => pure ()
    if level == .full && predicate then
      for _ in [:rest.length] do
        let .symbol op :: tail := rest | break
        if op != "&&" && op != "||" then break
        let (true, next) ← parse depth .comparison ctx tail | none
        rest := next
    return (predicate, rest)

def accepted (s : String) : Bool :=
  match lex s with
  | none => false
  | some ts =>
    let body := match ts with
      | .word "strict" :: rest | .word "lax" :: rest => rest
      | _ => ts
    (parse 48 .full {} body).any (·.2.isEmpty)

end SQLean.SelectContract.JsonPathInput
