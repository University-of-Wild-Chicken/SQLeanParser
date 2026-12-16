import SQLean.InitialCatalog.Query
import SQLean.PostgresGrammar.Generated.Symbols
import SQLean.SelectContract.LiteralInput

/-! Closed scalar casts and operators under the initial PostgreSQL 16.15
catalog. Resolve the operator before converting any bare unknown constant.
Typed operands, including explicit literal casts, transform before lookup.
Only the represented candidate families can establish a missing overload. -/
namespace SQLean.InitialCatalog.ScalarOperators
open Advanced SelectContract

def profileName := "sqlean-pg16-initial-scalar-operators-v0.1"

def conditions : List String := [
  "PostgreSQL 16.15 on 64-bit Linux, UTF8, C monetary locale, stock pg_catalog and default search_path",
  "Stock types, casts, operators and pg_current_xact_id signature, no masking objects",
  "Parse analysis and output metadata only. No function, operator or run-time cast is evaluated."]

private inductive Issue where
  | outside
  | sql (code : String)

private abbrev Result := Except Issue

private def within (test : Bool) : Result Unit := do
  unless test do throw .outside

private def reject (code : String) : Result α := throw (.sql code)

private def digits (s : String) := !s.isEmpty && s.toList.all Char.isDigit
private def word (s : String) := !s.isEmpty && s.toList.all Char.isAlpha
private def hex (s : String) :=
  !s.isEmpty && s.toLower.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

private def unsigned (s : String) := if s.startsWith "-" then (s.drop 1).toString else s

private def spacedNumbers (s : String) :=
  match s.splitOn " " with
  | [a,b] => digits a && digits (unsigned b)
  | _ => false

private def dotted (s : String) :=
  match s.splitOn "." with
  | [a,b] => digits a && digits b
  | _ => false

private def numericPunctuation (s : String) :=
  s.toList.all (fun c => c.isDigit || ['/',':','.'].contains c)

private def smallGroups (s : String) :=
  let fields := s.splitOn ":"
  fields.length == 6 && fields.all (fun f => f.length ≤ 2 && hex f)

/-- inet_net_pton accepts a shorter dotted address with an explicit mask
whose integer count of full octets fits the supplied address. Unmasked IPv4 requires all four. -/
private def network (s : String) : Result Unit := do
  if s.isEmpty || word s || digits (unsigned s) || spacedNumbers s || smallGroups s then
    return ← reject "22P02"
  let base :: suffix := s.splitOn "/" | throw .outside
  let octets := base.splitOn "."
  within (octets.length ≤ 4 && octets.all (fun p => p.length ≤ 3 && digits p))
  unless octets.all (fun p => p.toNat?.any (· ≤ 255)) do return ← reject "22P02"
  match suffix with
  | [] => unless octets.length == 4 do reject "22P02"
  | [mask] =>
    within (digits mask && mask.length ≤ 8)
    unless mask.toNat?.any (fun n => n ≤ 32 && n / 8 ≤ octets.length) do reject "22P02"
  | _ => throw .outside

/-- Of the macaddr scanf forms, six unpadded octets and the compact
hex spelling differ from macaddr8in. A minus sign consumes one position
in the first width-two conversion of the compact macaddr form. -/
private def address (extended : Bool) (s : String) : Result Unit := do
  if hex s then
    -- macaddr8_in loops over complete pairs only.
    if s.length == 12 || (if extended then [13,16,17].contains s.length else s.length == 11) then return ()
    return ← reject "22P02"
  if smallGroups s then
    if extended then return ← reject "22P02"
    return ()
  if s.startsWith "-" && digits (unsigned s) then
    if !extended && (s.length == 11 || s.length == 12) then
      if s.startsWith "-0" then return ()
      return ← reject "22003"
    within (s.length < 11 || (extended && s.length ≤ 12))
    return ← reject "22P02"
  within (s.isEmpty || (word s && s.length ≤ 10) || (numericPunctuation s && s.contains '/' && s.length ≤ 10) ||
    ((spacedNumbers s || dotted s) && s.length < 6))
  reject "22P02"

/-- uint32in_subr uses base zero. Restrict this conversion to a sign
and digits. A leading zero selects octal. Signed negatives are allowed
when they fit int32 on the target 64-bit platform. -/
private def oidDigits (s : String) : Result Unit := do
  let neg := s.startsWith "-"
  let mag := if neg || s.startsWith "+" then (s.drop 1).toString else s
  within (digits mag && mag.length ≤ 100)
  let radix := if mag.startsWith "0" then 8 else 10
  let mut n := 0
  for c in mag.toList do
    let d := c.toNat - '0'.toNat
    if d ≥ radix then return ← reject "22P02"
    n := n * radix + d
    if n > 18446744073709551615 then return ← reject "22003"
  if !neg && n ≤ 18446744073709551615 && n ≥ 18446744071562067968 then return ()
  within (!neg || n ≤ 9223372036854775807)
  if n > (if neg then 2147483648 else 4294967295) then reject "22003"

private def registry (s : String) : Result Unit := do
  if digits s then return ← oidDigits s
  if word s then
    let n := s.toLower
    within (n.length ≤ 63 && !catalogNames.contains n && (PostgresGrammar.Generated.keyword n).isNone)
    return ← reject "42704"
  within (s.isEmpty || digits (unsigned s) || spacedNumbers s ||
    (numericPunctuation s && s.toList.head?.any Char.isDigit))
  reject "42601"

/-- Further disjoint input classes. Preserve outside for alternative
numeric bases, unmodelled address layouts and locale-dependent amounts. -/
private def supplemental (t : ScalarType) (s : String) : Result Unit := do
  within (s.utf8ByteSize ≤ 100)
  match t with
  | .catalogAtom .regtype => registry s
  | .catalogAtom .inet => network s
  | .catalogAtom .macaddr => address false s
  | .catalogAtom .macaddr8 => address true s
  | .catalogAtom .money =>
    if s.isEmpty then return ()
    if digits s then
      if s.toNat?.any (· ≤ 92233720368547758) then return ()
      return ← reject "22003"
    within (word s || (s.length ≤ 16 && (spacedNumbers s || s.contains '/' || smallGroups s)))
    reject "22P02"
  | .catalogAtom .pgLsn =>
    within (numericPunctuation s || word s || digits (unsigned s) || spacedNumbers s)
    reject "22P02"
  | .catalogAtom .int2vector | .catalogAtom .oidvector =>
    within (word s || (numericPunctuation s && !digits s &&
      (s.toList.takeWhile Char.isDigit).length ≤ 4))
    reject "22P02"
  | .catalogAtom .oid | .catalogAtom .xid8 =>
    within (word s || s == "{}" || (dotted s && s.length ≤ 10))
    reject "22P02"
  | _ => throw .outside

private def validate (t : ScalarType) (s : String) : Result Unit := do
  within (!s.contains '_' || t == .catalogAtom .internalChar)
  -- A malformed exponent can overflow before the input routine
  -- examines trailing junk. Restrict contextual numeric conversions.
  if t == .doublePrecision || t == .numeric [] || t == .int64 then
    within (s.length ≤ 100 && (s.isEmpty || word s || digits (unsigned s) ||
      (dotted (unsigned s) && (t != .int64 || s.length ≤ 16))))
  if t == .catalogAtom .money && s.contains '/' then within (numericPunctuation s)
  if t == .catalogAtom .oid && (digits (unsigned s) || s.startsWith "+") then return ← oidDigits s
  if t == .catalogAtom .oidvector then
    let words := (s.splitOn " ").filter (!·.isEmpty)
    if words.all (fun x => digits (unsigned x)) then
      within (s.utf8ByteSize ≤ 4096)
      -- oidvectorin passes an end pointer, so the first non-octal
      -- digit starts another element rather than trailing junk.
      for w in words do
        let mag := unsigned w
        if mag.startsWith "0" then
          let octal := mag.toList.takeWhile (· ≤ '7')
          oidDigits ((if w.startsWith "-" then "-" else "") ++ String.ofList octal)
          if octal.length < mag.length then oidDigits (mag.drop octal.length).toString
        else oidDigits w
      return ()
    within (words.length ≤ 1 && !s.startsWith "+")
  match LiteralInput.classify t s with
  | .accepted => pure ()
  | .refused code => reject code
  | .outside => supplemental t s

private def oid : ScalarType := .catalogAtom .oid
private def xid : ScalarType := .catalogAtom .xid8
private def reg : ScalarType := .catalogAtom .regtype
private def cash : ScalarType := .catalogAtom .money

private def family : ScalarType → Bool
  | .catalogAtom .int2vector | .catalogAtom .oidvector | .catalogAtom .inet
  | .catalogAtom .macaddr | .catalogAtom .macaddr8 | .catalogAtom .pgLsn
  | .catalogAtom .money | .catalogAtom .regtype | .catalogAtom .internalChar => true
  | _ => false

private def target (t : Advanced.DataType) : Result ScalarType := do
  within t.modifiers.isEmpty
  match t.name with
  | .named none "oid" => return oid
  | .named none "bpchar" => return .char []
  | .array (.named none "oid") => return .array oid
  | _ =>
    let some ty := concreteType t | throw .outside
    return ty

private inductive Input where
  | typed (t : ScalarType) (nullable : Bool)
  | unknown (raw : Option String)

private def atom (e : Advanced.Expr) : Result Input := do
  match e with
  | .null => return .unknown none
  | .literal (.text s) => return .unknown (some s)
  | .literal (.int n) =>
    within (n ≤ 2147483647)
    return .typed .int32 false
  | .decimal s =>
    within (s.length ≤ 100 && dotted s)
    return .typed (.numeric []) false
  | .literal (.bool _) => return .typed .bool false
  | .call ["pg_current_xact_id"] [] | .call ["pg_catalog","pg_current_xact_id"] [] =>
    return .typed xid false
  | .cast arg t =>
    let ty ← target t
    match arg with
    | .null => return .typed ty true
    | .literal (.text s) =>
      within (family ty || ty == oid || ty == xid)
      validate ty s
      return .typed ty false
    | .literal (.int n) =>
      within (n ≤ 2147483647 && (ty == .int64 || ty == .doublePrecision))
      return .typed ty false
    | _ => throw .outside
  | _ => throw .outside

private def column (t : ScalarType) (nulls : Bool) (label := "?column?") : OutputColumn :=
  ⟨label,⟨t,nulls⟩,t.defaultCollation⟩

private def integral (t : ScalarType) := t == .smallInt || t == .int32 || t == .int64
private def number (t : ScalarType) := integral t || t == .numeric [] || t == .doublePrecision

private def compareTypes (a b : ScalarType) : Result Unit := do
  within (family a || a == xid)
  if b == a || (a == reg && b == oid) then return ()
  within (b == oid || (a == xid && b == .char []))
  reject "42883"

private def comparison (l r : Advanced.Expr) (distinct := false) : Result OutputColumn := do
  let .typed a ln ← atom l | throw .outside
  within (family a || a == xid)
  match ← atom r with
  | .typed b rn =>
    compareTypes a b
    return column .bool (!distinct && (ln || rn))
  | .unknown raw =>
    -- regtype comparisons are resolved by the oid operators.
    if let some s := raw then validate (if a == reg then oid else a) s
    return column .bool (!distinct && (ln || raw.isNone))

/-- Resolve same-operand exact matches first, then the preferred numeric
type for a bare unknown right argument. -/
private def inferredRight (op : BinOp) (a : ScalarType) : Result ScalarType := do
  within (family a)
  match a, op with
  | .catalogAtom .inet, .add => return .int64
  | .catalogAtom .pgLsn, .add => return .numeric []
  | .catalogAtom .inet, .sub | .catalogAtom .pgLsn, .sub => return a
  | .catalogAtom .money, .mul => return .doublePrecision
  | .catalogAtom .money, .add | .catalogAtom .money, .sub | .catalogAtom .money, .div => return a
  | _, _ => reject "42883"

private def arithmeticType (op : BinOp) (a b : ScalarType) : Result ScalarType := do
  if a == .int32 && op == .add && [reg,xid,oid,.char []].contains b then return ← reject "42883"
  within ((family a && (a == b || number b || [oid,.bool,.text].contains b)) ||
    ([xid,oid,.char []].contains a && number b))
  match a, op with
  | .catalogAtom .inet, .add | .catalogAtom .inet, .sub =>
    if integral b then return a
    if op == .sub && b == a then return .int64
  | .catalogAtom .pgLsn, .add | .catalogAtom .pgLsn, .sub =>
    if integral b || b == .numeric [] then return a
    if op == .sub && b == a then return .numeric []
  | .catalogAtom .money, .add | .catalogAtom .money, .sub =>
    if b == a then return a
  | .catalogAtom .money, .mul | .catalogAtom .money, .div =>
    if number b then return cash
    if op == .div && b == a then return .doublePrecision
  | _, _ => pure ()
  reject "42883"

private def arithmetic (op : BinOp) (l r : Advanced.Expr) : Result OutputColumn := do
  let .typed a ln ← atom l | throw .outside
  match ← atom r with
  | .typed b rn => return column (← arithmeticType op a b) (ln || rn)
  | .unknown raw =>
    let b ← inferredRight op a
    if let some s := raw then validate b s
    return column (← arithmeticType op a b) (ln || raw.isNone)

/-- anycompatiblearray absorbs both vectors. The vector's element type
determines whether the common type can be widened to an appended scalar. -/
private def concatenate (l r : Advanced.Expr) : Result OutputColumn := do
  let .typed a ln ← atom l | throw .outside
  within (family a)
  let rhs ← atom r
  if a == .catalogAtom .internalChar then
    match rhs with
    | .unknown _ => return ← reject "42725"
    | .typed b rn =>
      if b == a || b == .text then return ← reject "42725"
      within (number b || b == oid || b == .bool)
      return column .text (ln || rn)
  if a == .catalogAtom .int2vector || a == .catalogAtom .oidvector then
    let base := if a == .catalogAtom .int2vector then ScalarType.smallInt else oid
    match rhs with
    | .unknown raw =>
      if let some s := raw then
        within (word s || s == "{}" || (base == .smallInt && s.startsWith "{" && s.endsWith "}" &&
          (((s.drop 1).dropEnd 1).toString.splitOn ",").all (fun part => digits part && part.length ≤ 4)))
        validate (.array base) s
      return column (.array base) (ln && raw.isNone)
    | .typed b rn =>
      if b == a then return column (.array base) (ln && rn)
      within (number b || b == oid || b == .bool || b == .text)
      if base == oid && integral b then return column (.array oid) false
      if b == oid || (base == .smallInt && number b) then return column (.array b) false
      return ← reject "42883"
  let .typed b _ := rhs | throw .outside
  within (b == oid)
  reject "42883"

private def common (l r : Advanced.Expr) (asArray : Bool) : Result OutputColumn := do
  let .typed a ln ← atom l | throw .outside
  within (family a)
  let rn ← match ← atom r with
    | .unknown raw => do
      if let some s := raw then validate a s
      pure raw.isNone
    | .typed b rn => do
      within (b == oid)
      if a == cash then reject "42846"
      if a != reg then reject "42804"
      pure rn
  if asArray then return column (.array a) false "array"
  return column a (ln && rn) "coalesce"

private def castExpr (arg : Advanced.Expr) (t : Advanced.DataType) : Result OutputColumn := do
  let ty ← target t
  let label := typeNameLabel t.name
  if ty == oid || ty == .array oid then
    let .typed a ln ← atom arg | throw .outside
    within (family a)
    if (ty == oid && a == reg) || (ty == .array oid &&
        (a == .catalogAtom .int2vector || a == .catalogAtom .oidvector)) then
      return column ty ln label
    return ← reject "42846"
  within (family ty)
  let .typed _ ln ← atom (.cast arg t) | throw .outside
  return column ty ln label

private def expression (e : Advanced.Expr) : Result OutputColumn := do
  match e with
  | .cast arg t => castExpr arg t
  | .binary op l r =>
    if [.eq,.ne,.lt,.le,.gt,.ge].contains op then comparison l r
    else if [.add,.sub,.mul,.div,.mod].contains op then arithmetic op l r
    else throw .outside
  | .distinctFrom l r _ => comparison l r true
  | .inList l [r] => comparison l r
  | .concat l r => concatenate l r
  | .array [l,r] => common l r true
  | .coalesce [l,r] => common l r false
  | _ => throw .outside

private def analyze (q : Advanced.Query) : Result (List OutputColumn) := do
  let .select s := q.body | throw .outside
  within (q.ctes.isEmpty && !q.recursive && q.locking.isEmpty && q.orderBy.isEmpty &&
    q.limit.isNone && q.offset.isNone && s.groupBy.isEmpty && s.having.isNone &&
    !s.distinct && s.distinctOn.isEmpty && s.source.isNone && s.whereClause.isNone)
  let [.expression e alias] := s.items | throw .outside
  within (alias.all TableNamespace.idOK)
  let c ← expression e
  return [{c with name := alias.getD c.name}]

def evaluate (q : Advanced.Query) : Option (Except String (List OutputColumn)) :=
  match analyze q with
  | .ok cols => some (.ok cols)
  | .error (.sql code) => some (.error code)
  | .error .outside => none

end SQLean.InitialCatalog.ScalarOperators
