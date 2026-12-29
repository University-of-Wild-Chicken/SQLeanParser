/-! Lexical fields consumed by PostgreSQL 16.15 date and timestamp input.
The field type records how the scanner split the text. Its interpretation
depends on previously decoded fields (a date field can even be a zone). -/
namespace SQLean.SelectContract.DateTimeFields

inductive Field where
  | number (value : String)
  | date (value : String)
  | time (value : String)
  | string (value : String)
  | zone (value : String)
  | special (value : String)
  deriving Repr, BEq

def Field.text : Field → String
  | .number s | .date s | .time s | .string s | .zone s | .special s => s

private abbrev Check (α : Type) := Except (Option String) α

private def malformed : Check α := .error (some "22007")

private def space (c : Char) : Bool :=
  c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)

/-- Alphabetic entries in datetktbl. When followed immediately by a
digit or '+', a core keyword ends a field even without a separator.
Zone abbreviations installed by configuration do not have this effect. -/
private def core (s : String) : Bool :=
  ["ad", "allballs", "am", "apr", "april", "at", "aug", "august", "bc", "d",
   "dec", "december", "dow", "doy", "dst", "epoch", "feb", "february", "fri",
   "friday", "h", "infinity", "isodow", "isoyear", "j", "jan", "january",
   "jd", "jul", "julian", "july", "jun", "june", "m", "mar", "march", "may",
   "mm", "mon", "monday", "nov", "november", "now", "oct", "october", "on",
   "pm", "s", "sat", "saturday", "sep", "sept", "september", "sun", "sunday",
   "t", "thu", "thur", "thurs", "thursday", "today", "tomorrow", "tue", "tues",
   "tuesday", "wed", "wednesday", "weds", "y", "yesterday"].contains s

private def separator (c : Char) : Bool := c == '-' || c == '/' || c == '.'

private def clock (c : Char) : Bool := c.isDigit || c == ':' || c == '.'

/-- A decimal point between digits becomes a date separator on seeing
a second point. Hyphens and slashes start a date immediately. -/
private def numeric (cs : List Char) : Field × List Char := Id.run do
  let (head, rest) := cs.span Char.isDigit
  let delim :: after := rest | return (.number (String.ofList head), [])
  if delim == ':' then
    let (time, tail) := rest.span clock
    return (.time (String.ofList (head ++ time)), tail)
  unless separator delim do return (.number (String.ofList head), rest)
  unless after.head?.any Char.isDigit do
    let (mixed, tail) := after.span (fun c => c.isAlphanum || c == delim)
    return (.date (String.ofList (head ++ delim :: mixed)), tail)
  let (second, tail) := after.span Char.isDigit
  let two := head ++ delim :: second
  if tail.head? == some delim then
    let (more, last) := tail.span (fun c => c.isDigit || c == delim)
    return (.date (String.ofList (two ++ more)), last)
  return ((if delim == '.' then Field.number else Field.date) (String.ofList two), tail)

private def letters (cs : List Char) : Field × List Char := Id.run do
  let (head, rest) := cs.span Char.isAlpha
  let word := String.ofList head
  if rest.head?.any (fun c => separator c || ((c == '+' || c.isDigit) && !core word)) then
    let (more, tail) := rest.span (fun c =>
      c.isAlphanum || separator c || c == '+' || c == '_' || c == ':')
    return (.date (String.ofList (head ++ more)), tail)
  return (.string word, rest)

private def signed (sign : Char) (cs : List Char) : Check (Field × List Char) := do
  let rest := cs.dropWhile space
  if rest.head?.any Char.isDigit then
    let (zone, tail) := rest.span (fun c => clock c || c == '-')
    return (.zone (String.ofList (sign :: zone)), tail)
  if rest.head?.any Char.isAlpha then
    let (word, tail) := rest.span Char.isAlpha
    return (.special (String.ofList (sign :: word)), tail)
  malformed

private def fields : Nat → List Char → Nat → List Field → Check (List Field)
  | 0, _, _, _ => .error none
  | n+1, chars, room, acc => do
    let input := chars.dropWhile space
    let c :: tail := input | return acc.reverse
    if acc.length ≥ 25 then return ← malformed
    let (field, rest) ← if c.isDigit then pure (numeric input)
      else if c == '.' then
        let (digits, rest) := tail.span Char.isDigit
        pure (.number (String.ofList (c :: digits)), rest)
      else if c.isAlpha then pure (letters input)
      else if c == '+' || c == '-' then signed c tail
      else if 33 ≤ c.toNat && c.toNat ≤ 126 then
        return ← fields n tail room acc
      else return ← malformed
    let size := field.text.utf8ByteSize + 1
    if size > room then return ← malformed
    fields n rest (room - size) (field :: acc)

/-- Every field needs a terminating byte. date_in supplies 129 bytes,
timestamp_in and timestamptz_in supply 153. Limit this judgment to ASCII
and bounded input so that locale and memory constraints stay external. -/
def scanFor (timestamp : Bool) (s : String) : Check (List Field) := do
  if s.utf8ByteSize > 4096 || s.toList.any (fun c => c.toNat == 0 || c.toNat ≥ 128) then throw none
  fields (s.utf8ByteSize + 1) s.toLower.toList (if timestamp then 153 else 129) []

/-- Common scanner for callers that have not selected the input type. -/
def scan (s : String) : Check (List Field) := do
  let result ← scanFor true s
  if (result.map (fun field => field.text.utf8ByteSize + 1)).sum > 129 then throw none
  return result

end SQLean.SelectContract.DateTimeFields
