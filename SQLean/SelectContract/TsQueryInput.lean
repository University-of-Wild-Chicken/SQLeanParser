/-! Input-time acceptance of PostgreSQL 16.15 tsquery and tsvector literals.
The SQL lexer has already decoded the outer string. The shared scanner
tracks the byte count of the decoded lexeme, including quoted characters
and escapes. Query reduction needs the pending operator stack for the
complexity check, but neither the lexeme values nor document positions
affect the result type. -/
namespace SQLean.SelectContract.TsQueryInput

private abbrev Parse (α : Type) := Except (Option String) α

private def syntaxError : Parse α := .error (some "42601")

private def space (c : Char) : Bool :=
  c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)

/-- Exclude non-ASCII space characters whose classification can depend
on LC_CTYPE. The input is UTF8 and a lexeme can span multiple bytes. -/
private def stable (c : Char) : Bool :=
  let n := c.toNat
  n != 0 && (n < 128 || (!([0x85, 0xa0, 0x1680, 0x180e, 0x2028, 0x2029,
    0x202f, 0x205f, 0x3000, 0xfeff].contains n) && (n < 0x2000 || n > 0x200b)))

private def operatorChar : Char → Bool
  | '!' | '&' | '|' | '(' | ')' | '<' => true
  | _ => false

private def weight : Char → Bool
  | 'a' | 'A' | 'b' | 'B' | 'c' | 'C' | 'd' | 'D' | '*' => true
  | _ => false

/-- A quote starts a complex lexeme only at the start of a word.
A leading colon in vector mode belongs to the word. Subsequent colons
introduce positions, or query modifiers when operators are delimiters. -/
private def word (query quoted : Bool) : List Char → Nat → Parse (Nat × List Char)
  | [], n => if quoted || n == 0 then syntaxError else .ok (n, [])
  | ['\\'], _ => syntaxError
  | '\\' :: c :: cs, n => word query quoted cs (n + c.utf8Size)
  | c :: cs, n =>
    if quoted && c == '\'' then
      match cs with
      | '\'' :: tail => word query quoted tail (n + 1)
      | _ => if n == 0 then syntaxError else .ok (n, cs)
    else if !quoted && (space c || (query && operatorChar c) || (c == ':' && (query || n != 0))) then
      if n == 0 then syntaxError else .ok (n, c :: cs)
    else word query quoted cs (n + c.utf8Size)

private def lexeme (query : Bool) (chars : List Char) : Parse (Nat × List Char) :=
  match chars with
  | '\'' :: tail => word query true tail 0
  | _ => word query false chars 0

private def modifiers : List Char → List Char
  | ':' :: tail => tail.dropWhile weight
  | cs => cs

private def phrase : List Char → Parse (List Char)
  | '-' :: '>' :: cs => .ok cs
  | cs => do
    let digits := cs.takeWhile Char.isDigit
    if digits.isEmpty then return ← syntaxError
    let mut distance := 0
    for c in digits do
      distance := distance * 10 + (c.toNat - '0'.toNat)
      if distance > 16384 then throw (some "22023")
    let '>' :: rest := cs.drop digits.length | return ← syntaxError
    return rest

/-- A parenthesized group has its own operator stack. NOT associates to
the right. Binary operators reduce all pending operators of equal or
greater precedence before checking the 32-slot limit in tsquery.c.
REL_16_15 uses elog(ERROR) for stack exhaustion, producing XX000. -/
private def push (priority : Nat) (ops : List Nat) : Parse (List Nat) :=
  let pending := if priority == 4 then ops else ops.dropWhile (· ≥ priority)
  if pending.length ≥ 32 then .error (some "XX000") else .ok (priority :: pending)

private def query : Nat → List Char → List (List Nat) → List Nat → Bool → Parse Unit
  | 0, _, _, _, _ => .error none
  | fuel+1, chars, parents, ops, operand => do
    let cs := chars.dropWhile space
    if operand then
      match cs with
      | '!' :: tail => query fuel tail parents (← push 4 ops) true
      | '(' :: tail =>
        if parents.length ≥ 64 then throw none
        query fuel tail (ops :: parents) [] true
      | _ =>
        let (n, rest) ← lexeme true cs
        if n ≥ 2047 then throw (some "54000")
        query fuel (modifiers rest) parents ops false
    else
      match cs with
      | [] => if parents.isEmpty then pure () else syntaxError
      | ')' :: tail =>
        let saved :: outer := parents | return ← syntaxError
        query fuel tail outer saved false
      | '&' :: tail => query fuel tail parents (← push 2 ops) true
      | '|' :: tail => query fuel tail parents (← push 1 ops) true
      | '<' :: tail => query fuel (← phrase tail) parents (← push 3 ops) true
      | _ => syntaxError

/-- The tsvector scanner reads a decimal position at the start of each
comma-separated item. It clips large positive values. Stay outside the
rule when conversion to a C int would overflow. Weight D is represented
by zero, so another weight may follow it. Digits after a weight are
skipped by the scanner without changing the position. -/
private def positions : List Char → Nat → Bool → Bool → Parse (List Char)
  | [], n, _, _ => if n == 0 then syntaxError else .ok []
  | c :: cs, n, afterWeight, nonzeroWeight => do
    if c.isDigit then
      if afterWeight then return ← positions cs n true nonzeroWeight
      let next := n * 10 + (c.toNat - '0'.toNat)
      if next > 2147483647 then throw none
      positions cs next false false
    else
      if n == 0 then return ← syntaxError
      if space c then return cs
      if c == ',' then return ← positions cs 0 false false
      if !weight c || nonzeroWeight then return ← syntaxError
      positions cs n true (c != 'D' && c != 'd')

private def document : Nat → List Char → Parse Unit
  | 0, _ => .error none
  | fuel+1, chars => do
    let cs := chars.dropWhile space
    if cs.isEmpty then return ()
    let (n, rest) ← lexeme false cs
    let tail ← match rest with
      | ':' :: data => positions data 0 false false
      | _ => pure rest
    if n ≥ 2047 then throw (some "54000")
    document fuel tail

private def run (s : String) (parse : List Char → Parse Unit) : Option (Except String Unit) := do
  guard (s.utf8ByteSize ≤ 8192)
  let chars := s.toList
  guard (chars.all stable)
  match parse chars with
  | .ok _ => return .ok ()
  | .error (some code) => return .error code
  | .error none => none

/-- Parse a tsquery input string. Empty input has an empty query value. -/
def check (s : String) : Option (Except String Unit) :=
  run s fun chars => if chars.all space then .ok () else query 1024 chars [] [] true

/-- Parse a tsvector input string without applying a dictionary. -/
def vector (s : String) : Option (Except String Unit) :=
  run s (document 4096)

end SQLean.SelectContract.TsQueryInput
