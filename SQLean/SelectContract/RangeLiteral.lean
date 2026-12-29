/-! The external range grammar and the order of its input checks in
PostgreSQL 16.15. A multirange invokes the element input routine at the end
of each member, before checking the separator that follows it. -/
namespace SQLean.SelectContract.RangeLiteral

/-- A missing error code denotes an endpoint format outside the profile. -/
abbrev Check (α : Type) := Except (Option String) α

private def malformed : Check α := throw (some "22P02")

private def space (c : Char) : Bool :=
  c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)

structure Bounds where
  lower : Option String
  upper : Option String
  leftInclusive : Bool
  rightInclusive : Bool
  deriving Repr, BEq

private def delimiter (c : Char) : Bool := c == ',' || c == ')' || c == ']'

/-- Backslash escapes the next character. A pair of double quotes inside a
quoted segment denotes one double quote. Quoted and bare segments may mix. -/
private def boundText : List Char → Bool → List Char → Check (String × List Char)
  | [], _, _ => malformed
  | '\\' :: c :: cs, quoted, acc => boundText cs quoted (c :: acc)
  | '"' :: '"' :: cs, true, acc => boundText cs true ('"' :: acc)
  | '"' :: cs, quoted, acc => boundText cs (!quoted) acc
  | c :: cs, quoted, acc =>
    if !quoted && delimiter c then .ok (String.ofList acc.reverse, c :: cs)
    else boundText cs quoted (c :: acc)

/-- An omitted endpoint is unbounded. Even an empty quoted endpoint has
to go through the subtype input function. -/
private def bound (xs : List Char) : Check (Option String × List Char) := do
  if xs.head?.any delimiter then return (none, xs)
  let (text, rest) ← boundText xs false []
  return (some text, rest)

/-- Finish the syntax check, including trailing input, before coercion. -/
def parse (source : List Char) : Check (Option Bounds) := do
  let xs := source.dropWhile space
  if (String.ofList (xs.take 5)).toLower == "empty" then
    unless (xs.drop 5).all space do malformed
    return none
  let left :: rest := xs | malformed
  unless left == '[' || left == '(' do malformed
  let (lo, ',' :: more) ← bound rest | malformed
  let (hi, right :: tail) ← bound more | malformed
  unless (right == ']' || right == ')') && tail.all space do malformed
  return some ⟨lo, hi, left == '[', right == ']'⟩

/-- The multirange scanner finds a complete member without decoding it.
Whitespace still appears in the substring sent to the range parser. The
outer scanner skips it even in the two backslash escape states. -/
private def member : List Char → Bool → Bool → List Char → Check (List Char × List Char)
  | [], _, _, _ => malformed
  | c :: cs, quoted, escaped, acc =>
    let seen := c :: acc
    if space c then member cs quoted escaped seen
    else if escaped then member cs quoted false seen
    else if c == '\\' then member cs quoted true seen
    else if c == '"' then member cs (!quoted) false seen
    else if !quoted && (c == ']' || c == ')') then .ok (seen.reverse, cs)
    else member cs quoted false seen

private def single (check : Bounds → Check Unit) (xs : List Char) : Check Unit := do
  if let some span ← parse xs then check span

private def members (check : Bounds → Check Unit) : Nat → List Char → Check Unit
  | 0, _ => malformed
  | n+1, xs => do
    let input := xs.dropWhile space
    let tail ← if (String.ofList (input.take 5)).toLower == "empty" then
        pure (input.drop 5)
      else do
        unless input.head?.any (fun c => c == '[' || c == '(') do malformed
        let (item, rest) ← member input false false []
        single check item
        pure rest
    match tail.dropWhile space with
    | ',' :: more => members check n more
    | '}' :: rest => unless rest.all space do malformed
    | _ => malformed

def run (multi : Bool) (text : String) (check : Bounds → Check Unit) : Check Unit := do
  if !multi then return ← single check text.toList
  let '{' :: tail := text.toList.dropWhile space | malformed
  let body := tail.dropWhile space
  if let '}' :: rest := body then
    unless rest.all space do malformed
    return ()
  members check (body.length + 1) body

/-- Compare the original endpoint values *before* making a discrete
interval half open. Equal bounds denote the empty range if either bound
is exclusive. In that case the canonicalizer never computes a successor. -/
def validate (order : Ordering) (left right : Bool)
    (loError hiError : Option String) : Check Unit := do
  if order == .gt then throw (some "22000")
  if order == .eq && !(left && right) then return ()
  if !left then
    if let some code := loError then throw (some code)
  if right then
    if let some code := hiError then throw (some code)

theorem reversed (left right : Bool) (lo hi : Option String) :
    validate .gt left right lo hi = .error (some "22000") := by rfl

theorem openSingleton (left right : Bool) (lo hi : Option String)
    (h : (left && right) = false) : validate .eq left right lo hi = .ok () := by
  cases left <;> cases right <;> first | rfl | contradiction

theorem closedMaximum (code : String) :
    validate .eq true true (some code) (some code) = .error (some code) := by rfl

def evaluate (read : String → Check α) (cmp : α → α → Ordering)
    (successorError : α → Option String) (span : Bounds) : Check Unit := do
  let lo ← span.lower.mapM read
  let hi ← span.upper.mapM read
  let order := match lo, hi with
    | some x, some y => cmp x y
    | _, _ => Ordering.lt
  validate order span.leftInclusive span.rightInclusive
    (lo.bind successorError) (hi.bind successorError)

end SQLean.SelectContract.RangeLiteral
