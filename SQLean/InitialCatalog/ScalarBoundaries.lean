import SQLean.RoutinePropertyContract.Estimate
import SQLean.BackendEffectContract.Checker
import SQLean.PostgresGrammar.Generated.Symbols
import SQLean.BoundaryContract
import SQLean.InitialCatalog.Collations
import SQLean.TypeModifierContract.Spec

/-!
Initial, source-free Parse and Describe rules for scalar expressions.
Target and input lookup, operand transformation, and final collation and
parameter checks are distinct phases. None of these rules executes a
query. A supplied catalog or supplied parameter types require a separate
judgment.
-/
namespace SQLean.InitialCatalog.ScalarBoundaries
open Advanced SelectContract

def profileName := "sqlean-pg16-initial-scalar-boundaries-v0.1"

private abbrev E := Advanced.Expr
private abbrev Q := Advanced.Query
private abbrev Item := Advanced.SelectItem

inductive Verdict where
  | projection (output : List OutputColumn) (parameters : List ScalarType := [])
  | failure (code detail : String)

private def item (e : E) (alias : Option Name) (t : ScalarType) (nullable := true) : OutputColumn :=
  ⟨alias.getD (outputLabel e).2,⟨t,nullable⟩,t.defaultCollation⟩

private def projected (e : E) (alias : Option Name) (t : ScalarType)
    (nullable := true) (params : List ScalarType := []) : Verdict :=
  .projection [item e alias t nullable] params

private def integer : E → Bool
  | .literal (.int n) => n ≤ 2147483647
  | _ => false

private def builtin (n : Name) (path : List Name) : Bool :=
  path == [n] || path == ["pg_catalog",n]

private def named (t : DataType) (n : Name) : Bool :=
  t.modifiers.isEmpty && match t.name with
  | .named ns k => ns.all (· == "pg_catalog") && n == k
  | _ => false

/-- JSONB has its own subscripting handler. Integer indexes are checked
individually. The SQL array dimension limit does not apply to JSONB. -/
inductive JSONPath : List Advanced.Subscript → Prop where
  | nil : JSONPath []
  | step (small : n ≤ 2147483647) (tail : JSONPath rest) :
      JSONPath (.index (.literal (.int n)) :: rest)

private def jsonPath? : (xs : List Advanced.Subscript) → Option (PLift (JSONPath xs))
  | [] => some ⟨.nil⟩
  | .index (.literal (.int n)) :: xs => do
    if h : n ≤ 2147483647 then return ⟨.step h (← jsonPath? xs).down⟩
    none
  | _ => none

/-- The array handler transforms each index before it can report too
many dimensions. Stop at the first unresolvable or ill-typed bound. -/
inductive IndexError : List Advanced.Subscript → String → Prop where
  | bool : IndexError (.index (.literal (.bool b)) :: xs) "42804"
  | call (absent : QueryLookup.callFailure path [] false = some (.noRoutine n)) :
      IndexError (.index (.call path []) :: xs) "42883"
  | next (small : n ≤ 2147483647) (error : IndexError xs state) :
      IndexError (.index (.literal (.int n)) :: xs) state

private def indexError? : (xs : List Advanced.Subscript) → Option {s // IndexError xs s}
  | .index (.literal (.bool _)) :: _ => some ⟨_,.bool⟩
  | .index (.call path []) :: _ =>
    match h : QueryLookup.callFailure path [] false with
    | some (.noRoutine _) => some ⟨_,.call h⟩
    | _ => none
  | .index (.literal (.int n)) :: xs => do
    if small : n ≤ 2147483647 then
      let tail ← indexError? xs
      return ⟨_,.next small tail.property⟩
    none
  | _ => none

theorem valid_prefix (xs : List Advanced.Subscript) (ok : JSONPath xs)
    {ys s} (err : IndexError ys s) : IndexError (xs ++ ys) s := by
  induction ok with
  | nil => exact err
  | step small _ ih => exact .next small ih

inductive SubscriptJudgment (alias : Option Name) : E → Verdict → Prop where
  | contents (failure : LiteralInput.classify (.array .int32) raw = .refused state) :
      SubscriptJudgment alias (.subscript (.cast (.literal (.text raw)) ⟨.array .int,[]⟩) indices)
        (.failure state "Invalid integer array input before subscript transformation")
  | json (typed : ExprValid [] .empty base (some ⟨.jsonb,nul⟩) [])
      (nonempty : indices ≠ []) (indexes : JSONPath indices) :
      SubscriptJudgment alias (.subscript base indices)
        (projected (.subscript base indices) alias .jsonb)
  | array (typed : ExprValid [] .empty base (some ⟨.array .int32,nul⟩) [])
      (first : IndexError indices state) :
      SubscriptJudgment alias (.subscript base indices)
        (.failure state "Invalid SQL array index before checking the dimension limit")

private def subscript? (e : E) (alias : Option Name) : Option {r // SubscriptJudgment alias e r} := do
  match h : e with
  | .subscript (.cast (.literal (.text raw)) ⟨.array .int,[]⟩) _ =>
    match err : LiteralInput.classify (.array .int32) raw with
    | .refused _ => return ⟨_,h.symm ▸ SubscriptJudgment.contents err⟩
    | _ => none
  | .subscript base indices =>
    let .ok cert := checkCompleteExpr 1024 .basicV37 [] .empty base | none
    if clean : cert.uses = [] then
      match ty : cert.type with
      | some ⟨.jsonb,_⟩ =>
        let .cast (.literal (.text _)) ⟨.jsonb,[]⟩ := base | none
        if nonempty : indices ≠ [] then
          return ⟨_,h.symm ▸ SubscriptJudgment.json (ty ▸ clean ▸ cert.valid) nonempty (← jsonPath? indices).down⟩
        none
      | some ⟨.array .int32,_⟩ =>
        let .array xs := base | none
        guard (!xs.isEmpty && xs.all integer)
        let fail ← indexError? indices
        return ⟨_,h.symm ▸ SubscriptJudgment.array (ty ▸ clean ▸ cert.valid) fail.property⟩
      | _ => none
    none
  | _ => none

/-- A flat three-coordinate tuple lacks one coordinate for the second
point. Valid point and box inputs use the ordinary geometry judgment. -/
private def incompleteBox (raw : String) : Bool := Id.run do
  let s := raw.trimAscii.toString
  if !(s.startsWith "(" && s.endsWith ")") then return false
  let parts := ((s.drop 1).dropEnd 1).toString.splitOn ","
  return parts.length == 3 && parts.all (fun v => v.trimAscii.toString.toInt?.any (fun n => n.natAbs < 2147483648))

private def geometry? (e : E) : Option Verdict := do
  let .inList (.cast (.literal (.text point)) t) (.cast (.literal (.text raw)) b :: _) := e | none
  guard (named t "point" && pointLiteral point && named b "box" && incompleteBox raw)
  return .failure "22P02" "A box input requires two complete points"

/-- Money multiplication resolves an unknown right operand to float8.
A range error from strtod can precede trailing junk. Restrict the
decimal prefix to finite nonzero values, including 1e308 but excluding
the overflow boundary within exponent 308. -/
private def trailingJunk (raw : String) : Bool := Id.run do
  let [mantissa,rest] := raw.toLower.splitOn "e" | return false
  if !(mantissa.length == 1 && mantissa.toNat?.any (· > 0)) then return false
  let digits := rest.toList.takeWhile Char.isDigit
  let tail := rest.toList.drop digits.length
  let some exp := (String.ofList digits).toNat? | return false
  return digits.length ≤ 3 && (exp ≤ 307 || (exp == 308 && mantissa == "1")) &&
    !tail.isEmpty && tail.all Char.isAlpha

private def money? (e : E) : Option Verdict := do
  let .binary .mul (.cast (.literal (.text amount)) t) (.literal (.text raw)) := e | none
  guard (named t "money" && amount.length ≤ 8 && !amount.isEmpty && amount.toList.all Char.isDigit)
  guard (trailingJunk raw && LiteralInput.classify .doublePrecision raw == .refused "22P02")
  return .failure "22P02" "Invalid trailing text in the inferred double precision operand"

/-- The pg_catalog interval typmod input function clamps the final
SECOND precision before analyzing its argument. -/
def clamped (precision : Nat) := min 6 precision

theorem clamped_excess (p : Nat) (h : 6 < p) : clamped p = 6 :=
  Nat.min_eq_left (Nat.le_of_lt h)

private def interval? (e : E) (alias : Option Name) : Option Verdict := do
  match e with
  | .cast arg ⟨typeHead,[p]⟩ =>
    guard (6 < p && p ≤ 2147483647)
    let f ← match typeHead with
      | .intervalRange f | .array (.intervalRange f) => some f
      | _ => none
    guard f.allowsPrecision
    let ty := ScalarType.intervalRange f [clamped p]
    let result := if typeHead.isArray then ScalarType.array ty else ty
    match arg with
    | .null => return projected e alias result
    | .literal (.text raw) =>
      guard (!typeHead.isArray && LiteralInput.classify ty raw == .accepted)
      return projected e alias result false
    | _ => none
  | .binary .add (.cast (.literal (.text raw)) ⟨.intervalRange f,[]⟩) (.literal (.bool _)) =>
    guard (LiteralInput.classify (.intervalRange f []) raw == .accepted)
    return .failure "42883" "No addition operator for interval and boolean"
  | _ => none

/-- Validate written modifiers first. Input errors apply to the
normalized type, including time precision clamping. TREAT is a
pg_catalog function lookup. Its modifier names are not column reads. -/
private def written? (e : E) : Option Verdict := do
  match e with
  | .pgScalar (.modifiedCast t n) (.literal (.text raw) :: mods) =>
    guard (!t.setOf && !t.arrayKeyword && t.bounds.isEmpty && n == mods.length &&
      (t.base.name == .time || t.base.name == .numeric))
    let .ok normalized := TypeModifierContract.declaration none t mods | none
    let ty ← concreteType normalized
    let .refused state := LiteralInput.classify ty raw | none
    guard (state == "22007" || state == "22P02")
    return .failure state "Invalid input after type modifier resolution"
  | .pgScalar (.modifiedCast t 0) [.setToDefault] =>
    guard (t.setOf && t.base == ⟨.int,[]⟩ && !t.arrayKeyword && t.bounds.isEmpty)
    return .failure "42601" "DEFAULT is not allowed in a SELECT expression"
  | .pgScalar (.modifiedTreat t 1) [arg,.column none modifier none] =>
    let .named none fn := t.base.name | none
    guard (integer arg && TableNamespace.idOK modifier && !t.setOf && !t.arrayKeyword && t.bounds.isEmpty)
    let some (.noRoutine _) := QueryLookup.callFailure ["pg_catalog",fn] [arg] false | none
    return .failure "42883" "No matching pg_catalog conversion function for TREAT"
  | _ => none

/-- A plain positive decimal token within the normal numeric domain. -/
private def decimalArg : E → Bool
  | .decimal s => match s.splitOn "." with
    | [a,b] => !a.isEmpty && !b.isEmpty && s.length ≤ 20 && (a ++ b).toList.all Char.isDigit
    | _ => false
  | _ => false

private def xml? (q : Q) : Option Verdict := do
  let .select s := q.body | none
  let some (.xmlTable spec [path,doc] none [] false) := s.source | none
  guard (q == {body := .select {items := [],source := s.source}} && spec.namespaces.isEmpty &&
    spec.beforeDoc.isNone && spec.afterDoc.isNone && decimalArg path && decimalArg doc)
  let [.modified n target 0 _] := spec.columns | none
  guard (TableNamespace.idOK n && target.setOf && spec.arity == 2)
  return .failure "42804" "The XMLTABLE document must coerce to xml before its column declarations are analyzed"

/-! Registry types and catalog-dependent calls. -/

/-- A decimal OID is resolved directly. No relation lookup is involved.
Leading zeros and nondecimal forms have a separate input grammar. -/
private def regclass? (e : E) (alias : Option Name) : Option Verdict := do
  let .cast arg t := e | none
  guard (named t "regclass")
  let ty := ScalarType.catalogAtom .regclass
  match arg with
  | .parameter (.numbered 1) => return projected e alias ty true [ty]
  | .literal (.text raw) =>
    guard (raw.length ≤ 10 && !raw.startsWith "0" && raw.toList.all Char.isDigit)
    let n ← raw.toNat?
    guard (0 < n && n ≤ 4294967295)
    return projected e alias ty false
  | _ => none

/-- Describe does not execute either event-trigger inspection function.
In particular it cannot certify that a table rewrite is in progress. -/
private def eventField (e : E) (alias : Option Name) : Option OutputColumn := do
  match e with
  | .cast (.call path []) target =>
    guard (builtin "pg_event_trigger_table_rewrite_oid" path && named target "regclass")
    return item e alias (.catalogAtom .regclass)
  | .call path [] =>
    guard (builtin "pg_event_trigger_table_rewrite_reason" path)
    return item e alias .int32
  | _ => none

private def eventFields? (items : List Item) : Option Verdict := do
  guard (!items.isEmpty && items.length ≤ 1664)
  let cols ← items.mapM fun i => do
    let .expression e a := i | none
    eventField e a
  return .projection cols

private def routine? (e : E) : Option Verdict := do
  match e with
  | .call path [.literal (.text rel),.literal (.text _)] =>
    guard (builtin "pg_extension_config_dump" path)
    let first := Advanced.Expr.cast (.literal (.text rel)) ⟨.named none "regclass",[]⟩
    let some (.noRelation n) := QueryLookup.expression 2 first | none
    return .failure "42P01" (QueryLookup.Error.noRelation n).detail
  | .call path [.cast (.literal (.text _)) t,a,b] =>
    guard (named t "bpchar" && integer a && integer b)
    let .call _ args := e | none
    let some (.noRoutine n) := QueryLookup.callFailure path args false | none
    return .failure "42883" (QueryLookup.Error.noRoutine n).detail
  | _ => none

private def plain (n : Name) : Bool :=
  TableNamespace.idOK n && n.toLower == n && n.toList.head?.any (fun c => c.isAlpha || c == '_') &&
    n.toList.all (fun c => c.isAlphanum || c == '_') &&
    (PostgresGrammar.Generated.keyword n).isNone

/-- Resolve the known input before converting a qualified registry
literal. A name shadow in an explicitly supplied schema is out of scope. -/
private def absentRegtype? (e : E) : Option Verdict := do
  let .binary .eq (.cast (.call path [.cast (.literal (.text raw)) input]) oid)
    (.cast (.literal (.text ref)) reg) := e | none
  guard (builtin "pg_typeof" path && named oid "oid" && named reg "regtype")
  let ty ← if named input "bool" then some ScalarType.bool
    else if named input "int4" then some .int32 else none
  guard (LiteralInput.classify ty raw == .accepted)
  let [ns,n] := ref.splitOn "." | none
  guard (plain ns && plain n && unknownSchema ns)
  return .failure "3F000" (QueryLookup.Error.noSchema ns).detail

/-- A call to to_regtype accepts text, unlike regtypein on an unknown
literal. Its conversion is deferred until execution and may yield NULL.
The cast to oid and subsequent equality are typeable either way. -/
inductive OidPredicate : E → Prop where
  | compare (call : builtin "to_regtype" path = true) (ctor : named t "oid" = true)
      (equality : op = BinOp.eq ∨ op = .ne) (small : i ≤ 2147483647) :
      OidPredicate (.binary op (.cast (.call path [.literal (.text raw)]) t) (.literal (.int i)))
  | both (left : OidPredicate a) (right : OidPredicate b) : OidPredicate (.binary .and a b)

private def predicate? : (e : E) → Option (PLift (OidPredicate e))
  | .binary .and a b => do return ⟨.both (← predicate? a).down (← predicate? b).down⟩
  | .binary op (.cast (.call path [.literal (.text _)]) t) (.literal (.int n)) => do
    if call : builtin "to_regtype" path then
      if ctor : named t "oid" then
        if eq : op = .eq ∨ op = .ne then
          if small : n ≤ 2147483647 then return ⟨.compare call ctor eq small⟩
    none
  | _ => none

private def registry? (e : E) (alias : Option Name) : Option Verdict := do
  if let some r := absentRegtype? e then return r
  let _ ← predicate? e
  return projected e alias .bool

/-- Transform a simple VALUES CTE before entering its sole derived
range. Each row has one valid hex bit string. Cast target lookup then
runs from the outside inward, before resolving the innermost column. -/
private def cteCast? (q : Q) : Option Verdict := do
  let [c] := q.ctes | none
  let [col] := c.columns | none
  let .values rows := c.query.body | none
  guard (c == ⟨c.name,{body := .values rows},[col],{}⟩ && !rows.isEmpty &&
    rows.all (fun row => match row with
      | [.pgScalar (.bitLiteral true digits) []] =>
        digits.length ≤ 256 && LiteralInput.bitDigits ("x" ++ digits)
      | _ => false))
  let .select parent := q.body | none
  let some (.derived child alias [] false) := parent.source | none
  guard (q == {body := .select {items := [.all],source := parent.source},ctes := [c]})
  let .select s := child.body | none
  let [.expression e a] := s.items | none
  guard (child == {body := .select {items := s.items,source := some (.table c.name)},offset := child.offset}
    && child.offset.all integer && [col,c.name,alias].all TableNamespace.idOK && a.all TableNamespace.idOK)
  let .cast (.cast _ _) outer := e | none
  guard (named outer "float4")
  let some (.noType n) := QueryLookup.expression 3 e | none
  return .failure "42704" (QueryLookup.Error.noType n).detail

private def sort? (q : Q) : Option Verdict := do
  let [⟨.literal (.int 1),.usingOperator op,_⟩] := q.orderBy | none
  let .select s := q.body | none
  let [.expression e alias] := s.items | none
  guard (q == {body := .select {items := s.items},orderBy := q.orderBy} &&
    integer e && alias.all TableNamespace.idOK && op.qualifiers == ["public"])
  let some (.noOperator sym) := QueryLookup.expression 2 (.pgScalar (.operatorCall op false) [e,e]) | none
  return .failure "42883" (QueryLookup.Error.noOperator sym).detail

/-- Every explicit COLLATE name in the target list is resolved during
transformation. A conflict between two known explicit collations is
detected later, in assign_query_collations. -/
private def collated? (e : E) : Option Name := do
  let .collate (.literal (.text _)) path := e | none
  let n ← path.getLast?
  guard (builtin n path && TableNamespace.idOK n)
  return n

private def collations? (items : List Item) : Option Verdict := do
  let .expression (.binary .eq left right) _ :: rest := items | none
  let a ← collated? left
  let b ← collated? right
  guard (a != b && [a,b].all (fun n => n.endsWith "-x-icu" && collationNames.contains n))
  guard (rest.length ≤ 1663)
  for x in rest do
    let .expression e _ := x | none
    let n ← collated? e
    if !collationNames.contains n then return .failure "42704" s!"No visible collation '{n}' for UTF8"
  return .failure "42P21" "Incompatible explicit collations for text equality"

/-! Backend calls use extended Parse with unspecified parameter OIDs.
Check the transformed prefix at the parameter types forced by its
signature, separately from the remaining targets and clauses. -/
private def lockEnv (i : Nat) : SelectContract.ParameterEnv :=
  [⟨i,⟨.bigInt,[]⟩,true⟩]

private def textEnv (i j k : Nat) : SelectContract.ParameterEnv :=
  [i,j,k].eraseDups.map (fun n => ⟨n,⟨.text,[]⟩,true⟩)

private def asText (i : Nat) : E := .cast (.parameter (.numbered i)) ⟨.text,[]⟩

private def plainQuery (items : List Item) (cond : Option E := none) : Q :=
  {body := .select {items,whereClause := cond}}

/-- An unknown string can carry a syntactic COLLATE. The name must be
resolved before the surrounding operator chooses an input type. During
coercion PostgreSQL strips a CollateExpr for noncollatable target types. -/
private def untypedString? : E → Option (String × Option (List Name))
  | .literal (.text raw) => some (raw,none)
  | .collate (.literal (.text raw)) ns => some (raw,some ns)
  | _ => none

private abbrev Resolved (α : Type) := Except (String × String) α

private def resolveCollation? (path : List Name) : Option (Resolved CollationId) := do
  guard (path.all TableNamespace.idOK)
  let (db,ns,n) ← match path with
    | [n] => some ("postgres","pg_catalog",n)
    | [ns,n] => some ("postgres",ns,n)
    | [db,ns,n] => some (db,ns,n)
    | _ => none
  if db != "postgres" then
    return .error ("0A000",s!"Cross-database reference to '{db}'")
  if ns == "pg_temp" then return .error ("3F000","No temporary namespace has been allocated")
  if unknownSchema ns then return .error ("3F000",s!"Schema '{ns}' does not exist")
  guard (schemas.contains ns)
  if ns != "pg_catalog" || !collationNames.contains n then
    return .error ("42704",s!"No matching collation '{n}' for UTF8")
  if let some builtin := CollationEnv.builtin.lookup [n] then return .ok builtin.id
  return .ok (.custom ("pg_catalog." ++ n))

/-- pg_strtoint32_safe tests the accumulator before multiplying by
ten. A valid prefix can cross INT_MAX on its last digit without failing
until after the trailing-character check. Preserve this ordering for
ordinary decimal junk. Mixed radix and separator cases need their own
accumulation bounds. -/
private def integerRangeFailure? (raw : String) : Option String := do
  let signed := raw.trimAscii.toString
  let body := if signed.startsWith "+" || signed.startsWith "-" then
      (signed.drop 1).toString else signed
  let digits := body.toList.takeWhile Char.isDigit
  if digits.length == body.length then return "22003"
  guard (digits.length ≤ 128 && !body.contains '_' &&
    !["0x","0o","0b"].any (body.toLower.startsWith ·))
  let before ← (String.ofList digits.dropLast).toNat?
  return if before > 214748364 then "22003" else "22P02"

/-- float8in accepts nonzero subnormals. Compare a decimal input exactly
with the two binary64 midpoints that round to zero and infinity. Unlike
a real GUC, a tiny inexact value is allowed if its rounded value is nonzero. -/
private def floatEdge? (raw : String) : Option Bool := do
  let text := raw.trimAscii.toString
  let token := if text.startsWith "+" || text.startsWith "-" then (text.drop 1).toString else text
  let (n,d) ← RoutinePropertyContract.Estimate.decimal token
  return n == 0 || (d < n * 2^1075 && n < d * (2^54 - 1) * 2^970)

private def coerceString? (e : E) (input output : ScalarType) : Option (Resolved ScalarType) := do
  let (raw,path) ← untypedString? e
  if let some ns := path then
    if let .error err ← resolveCollation? ns then return .error err
  match LiteralInput.classify input raw with
  | .accepted => return .ok output
  | .refused state =>
    -- float8in can diagnose overflow before invalid trailing characters.
    if input == .doublePrecision && state == "22P02" then
      guard (raw.length ≤ 32 && !raw.toLower.contains "e")
    let first ← if input == .int32 && state == "22003" then integerRangeFailure? raw
      else some state
    return .error (first,"Invalid literal input for the inferred operand type")
  | .outside =>
    guard (input == .doublePrecision)
    if ← floatEdge? raw then return .ok output
    return .error ("22003","The input rounds to zero or overflows double precision")

/-- A derivation records which sign reaches the untyped literal first.
All surrounding operators must themselves be unary signs. -/
private inductive SignedLiteral : E → UnOp → E → Prop where
  | base (sign : op = .pos ∨ op = .neg) (literal : untypedString? arg = some input) :
      SignedLiteral (.unary op arg) op arg
  | wrap (sign : op = .pos ∨ op = .neg) (inside : SignedLiteral e first arg) :
      SignedLiteral (.unary op e) first arg

private def signedLiteral? :
    (e : E) → Option (Σ op arg, PLift (SignedLiteral e op arg))
  | .unary op arg => do
    if sign : op = .pos ∨ op = .neg then
      if h : (untypedString? arg).isSome then
        return ⟨op,arg,⟨.base sign (Option.some_get h).symm⟩⟩
      let ⟨first,lit,proof⟩ ← signedLiteral? arg
      return ⟨first,lit,⟨.wrap sign proof.down⟩⟩
    none
  | _ => none

/-- For unary minus both numeric and interval candidates survive, so no
preferred category can be selected. Unary plus has only numeric candidates
and the preferred double precision input wins. Higher signs then have an
exact double precision match. -/
private def signedValue? (e : E) : Option (Resolved ScalarType) := do
  let ⟨op,arg,_⟩ ← signedLiteral? e
  if op == .pos then return ← coerceString? arg .doublePrecision .doublePrecision
  let (_,path) ← untypedString? arg
  if let some ns := path then
    if let .error err ← resolveCollation? ns then return .error err
  return .error ("42725","Operator is not unique for unary minus on an unknown literal")

private def contextual? (e : E) : Option (Resolved ScalarType) := do
  match e with
  | .unary .not (arg@(.collate ..)) => coerceString? arg .bool .bool
  | .unary .. => signedValue? e
  | .binary op left right =>
    let (arg,other) ← match left,right with
      | .collate ..,_ => some (left,right)
      | _,.collate .. => some (right,left)
      | _,_ => none
    match op with
    | .and | .or =>
      guard (other matches .literal (.bool _))
      coerceString? arg .bool .bool
    | .eq | .ne | .lt | .le | .gt | .ge =>
      if integer other then return ← coerceString? arg .int32 .bool
      guard (other matches .literal (.bool _))
      coerceString? arg .bool .bool
    | .add | .sub | .mul | .div | .mod =>
      guard (integer other)
      coerceString? arg .int32 .int32
  | _ => none

/-- Check literals in target order, then transform ordinary signed sort
keys as expressions, never as SQL92 ordinal constants. Restrict the
projection to scalar literals and the contextual cases above. -/
private def contextualLiterals? (q : Q) : Option Verdict := do
  let .select s := q.body | none
  guard (q == {plainQuery s.items s.whereClause with orderBy := q.orderBy} &&
    !s.items.isEmpty && s.items.length ≤ 1664)
  if let some predicate := s.whereClause then
    let .column none n none := predicate | none
    guard (plain n)
  let mut extended := !q.orderBy.isEmpty
  let mut output := []
  for i in s.items do
    let .expression e a := i | none
    guard (a.all TableNamespace.idOK)
    match e with
    | .literal (.text _) => output := item e a .text false :: output
    | .literal (.bool _) => output := item e a .bool false :: output
    | .literal (.int _) =>
      guard (integer e)
      output := item e a .int32 false :: output
    | .collate (.literal (.text _)) path =>
      let n ← path.getLast?
      extended := extended || !builtin n path
      -- Preserve the ordinary literal-collation profile for a missing
      -- visible name encountered before any contextual operand.
      guard (extended || collationNames.contains n)
      match ← resolveCollation? path with
      | .error (state,detail) => return .failure state detail
      | .ok id => output := {item e a .text false with collation := some id} :: output
    | _ =>
      extended := true
      match ← contextual? e with
      | .error (state,detail) => return .failure state detail
      | .ok t => output := item e a t :: output
  -- WHERE cannot bind a select-list alias. Analyze the entire target
  -- list first so an earlier input error wins over an absent column.
  if s.whereClause.isSome then
    guard extended
    return .failure "42703" "The source-free WHERE clause cannot bind a column"
  for key in q.orderBy do
    let .basic _ := key.direction | none
    if let .error (state,detail) ← signedValue? key.expr then return .failure state detail
  guard extended
  return .projection output.reverse

/-- The JSONB handler coerces an unknown subscript to text and has a
separate integer case. This is distinct from SQL array subscripting.
No container shape or element existence is required at Parse time. -/
private inductive DocumentIndex : E → Prop where
  | text : DocumentIndex (.literal (.text _))
  | null : DocumentIndex .null
  | index (small : n ≤ 2147483647) : DocumentIndex (.literal (.int n))
  | signed (small : n ≤ 2147483647) (sign : op = .neg ∨ op = .pos) :
      DocumentIndex (.unary op (.literal (.int n)))

private def documentIndex? : (e : E) → Option (PLift (DocumentIndex e))
  | .literal (.text _) => some ⟨.text⟩
  | .null => some ⟨.null⟩
  | .literal (.int n) => if h : n ≤ 2147483647 then some ⟨.index h⟩ else none
  | .unary op (.literal (.int n)) =>
    if h : n ≤ 2147483647 ∧ (op = .neg ∨ op = .pos) then some ⟨.signed h.1 h.2⟩ else none
  | _ => none

private def documentPath? (indices : List Advanced.Subscript) : Option (Resolved ScalarType) := do
  guard (!indices.isEmpty && (jsonPath? indices).isNone)
  for index in indices do
    match index with
    | .slice .. => return .error ("42804","The JSONB handler does not accept a slice")
    | .index (.literal (.bool _)) => return .error ("42804","A boolean cannot index JSONB")
    | .index (e@(.literal (.int n))) =>
      if n > 2147483647 then
        guard (n ≤ 9223372036854775807)
        return .error ("42804","A bigint does not implicitly coerce to a JSONB index")
      let _ ← documentIndex? e
    | .index (.decimal raw) =>
      guard (raw.contains '.' && raw.length ≤ 64 &&
        raw.toList.all fun c => c.isDigit || c == '.')
      return .error ("42804","A numeric literal does not implicitly coerce to an integer JSONB index")
    | .index e => let _ ← documentIndex? e
  return .ok .jsonb

private def document (e : E) : Bool :=
  match e with
  | .cast (.literal (.text raw)) ⟨.jsonb,[]⟩ => LiteralInput.classify .jsonb raw == .accepted
  | _ => false

private def jsonKeyArray? (raw : String) : Option (Resolved ScalarType) := do
  match LiteralInput.classify (.array .text) raw with
  | .accepted => return .ok .jsonb
  | .refused state => return .error (state,"Invalid text array input for the JSONB path")
  | .outside => none

/-- Both subtraction and jsonb_delete resolve an untyped key to text.
Subtraction also has a text[] overload. In the function form that overload
is variadic, so passing a single array without VARIADIC does not match.
The path operator has a single text[] right operand. -/
private def deletion? (e : E) : Option (Resolved ScalarType) := do
  let (base,key,asPath,asCall) ← match e with
    | .binary .sub x y => some (x,y,false,false)
    | .call ns [x,y] => do
      guard (builtin "jsonb_delete" ns)
      pure (x,y,false,true)
    | .pgScalar (.operatorCall op false) [x,y] => do
      guard (op.symbol == "#-" && (op.qualifiers.isEmpty || op.qualifiers == ["pg_catalog"]))
      pure (x,y,true,false)
    | _ => none
  guard (document base)
  match key with
  | .cast (.literal (.text _)) ⟨.text,[]⟩ =>
    guard (!asPath)
    return .ok .jsonb
  | .cast (.literal (.text raw)) ⟨.array .text,[]⟩ =>
    guard (LiteralInput.classify (.array .text) raw == .accepted)
    if asCall then return .error ("42883","jsonb_delete has no nonvariadic text array key")
    return .ok .jsonb
  | .literal (.text raw) =>
    if asPath then return ← jsonKeyArray? raw
    return .ok .jsonb
  | _ =>
    guard (!asPath && (integer key || match key with
      | .unary .neg arg | .unary .pos arg => integer arg
      | _ => false))
    return .ok .jsonb

private def documentExpression? (e : E) : Option (Resolved ScalarType) := do
  match e with
  | .subscript base indices =>
    guard (document base)
    documentPath? indices
  | .binary .eq (.call left [x]) (.call right [y]) =>
    guard (builtin "pg_column_size" left && builtin "pg_column_size" right &&
      !(document x && document y))
    for arg in [x,y] do
      if !document arg then
        if let .error err ← deletion? arg then return .error err
    return .ok .bool
  | _ => deletion? e

private def documentProjection? (e : E) (a : Option Name) : Option Verdict := do
  if let some result := documentExpression? e then
    match result with
    | .error (state,detail) => return .failure state detail
    | .ok t => return projected e a t
  -- The aggregate's inputs are "any", not a linked anyelement family.
  -- Its NULL key restriction is enforced by the transition function.
  let (ns,args) ← match e with
    | .call ns args => some (ns,args)
    | .pgScalar (.quantifiedCall .distinct ns [none,none] []) args => some (ns,args)
    | _ => none
  guard (builtin "jsonb_object_agg" ns && args.length == 2 &&
    args.all fun arg => arg matches .literal (.text _) | .null)
  return projected e (some (a.getD "jsonb_object_agg")) .jsonb

/-- For jsonb_set_lax, type the VALUES source and bind each column before
the array input function runs. The last two formals have defaults. The
null-value treatment is a text input, with its meaning deferred to runtime. -/
private def setLax? (s : Advanced.Select) : Option Verdict := do
  let [.expression e a] := s.items | none
  let .call ns args := e | none
  guard (builtin "jsonb_set_lax" ns && a.all TableNamespace.idOK)
  let some (.derived ⟨.values rows,[],false,[],none,none,[],false⟩ rel cols false) := s.source | none
  guard (TableNamespace.idOK rel && !cols.isEmpty && cols.all TableNamespace.idOK &&
    cols.eraseDups == cols && !rows.isEmpty)
  for row in rows do
    guard (row.length == cols.length && row.all fun field =>
      document field || (field matches .literal (.text _) | .literal (.bool _)))
  let source ← (checkSource 1024 .basicV37 [] [] [] s.source).toOption
  guard source.uses.isEmpty
  let first :: .literal (.text raw) :: .null :: tail := args | none
  guard (first matches .column ..)
  let x ← (checkCompleteExpr 1024 .basicV37 [] source.scope first).toOption
  guard x.uses.isEmpty
  match tail with
  | [] | [.literal (.bool _)] => pure ()
  | [.literal (.bool _),second] =>
    guard (second matches .column ..)
    let y ← (checkCompleteExpr 1024 .basicV37 [] source.scope second).toOption
    guard (y.uses.isEmpty && (y.type matches some ⟨.text,_⟩))
  | _ => none
  if x.type matches some ⟨.bool,_⟩ then
    return .failure "42883" "The first argument of jsonb_set_lax cannot be boolean"
  guard (x.type matches some ⟨.jsonb,_⟩)
  match ← jsonKeyArray? raw with
  | .error (state,detail) => return .failure state detail
  | .ok t => return projected e a t

/-- Resolve the FROM descriptor before target expressions. The function
itself has a record result and one independently validated JSONB input. -/
private def recordField? (s : Advanced.Select) : Option Verdict := do
  let some (.functionTable spec [.call ns [arg]]) := s.source | none
  guard (builtin "jsonb_to_record" ns && document arg && spec.descriptors == [[]] &&
    !spec.rowsFrom && !spec.ordinality && !spec.lateral && spec.alias.all TableNamespace.idOK &&
    spec.aliases.isEmpty && spec.outerDescriptor.length ≤ 1600)
  let mut names := []
  for field in spec.outerDescriptor do
    let t := field.type
    guard (!t.setOf && !t.arrayKeyword && t.bounds.length ≤ 6 && t.bounds.all Option.isNone &&
      field.collation.isNone && field.modifierCount == 0 && TableNamespace.idOK field.name &&
      !names.contains field.name)
    names := field.name :: names
    match t.base with
    | ⟨.int,[]⟩ | ⟨.text,[]⟩ | ⟨.jsonb,[]⟩ => pure ()
    | ⟨.char,[n]⟩ => guard (n > 0 && n ≤ 10485760)
    | ⟨.named _ _,[]⟩ =>
      let err ← QueryLookup.expression 3 (.cast .null t.base)
      guard (err matches .noType _ | .noSchema _)
      return .failure err.code err.detail
    | _ => none
  none

/-- Stock pg_operator names with oprkind 'l'. A name can exist for a
binary call and still have no prefix overload. In a PostgreSQL query the
tokens in ?2 + 1 denote an operator applied to the sum, not a bound slot. -/
private def prefixNames :=
  ["!!","#","+","-","?-","?|","@","@-@","@@","|/","||/","~"]

private def missingPrefix? : Nat → Q → Option Verdict
  | 0,_ => none
  | fuel+1,q => do
    guard (!q.recursive && q.orderBy.isEmpty && q.limit.isNone && q.offset.isNone && q.locking.isEmpty)
    -- A single ordinary WITH term is transformed before the parent range
    -- table. Likewise the left set arm precedes the right arm.
    if let [c] := q.ctes then
      guard (c.options == {} && TableNamespace.idOK c.name && c.columns.all TableNamespace.idOK)
      return ← missingPrefix? fuel c.query
    guard q.ctes.isEmpty
    if let .set _ _ left _ := q.body then return ← missingPrefix? fuel left
    let .select s := q.body | none
    guard (s.source.isNone && s.groupBy.isEmpty && s.having.isNone &&
      !s.distinct && s.distinctOn.isEmpty)
    let .expression e alias :: _ := s.items | none
    guard (alias.all TableNamespace.idOK)
    if let .scalarQuery child := e then return ← missingPrefix? fuel child
    let .pgScalar (.operatorCall op true) [arg] := e | none
    guard ((op.qualifiers.isEmpty || op.qualifiers == ["pg_catalog"]) &&
      TableNamespace.idOK op.symbol && !prefixNames.contains op.symbol &&
      (QueryLookup.expression 4 e).isNone)
    guard (integer arg || match arg with
      | .binary _ a b => integer a && integer b
      | _ => false)
    let input ← (checkCompleteExpr 256 .basicV37 [] .empty arg).toOption
    guard (input.uses.isEmpty && (input.type matches some ⟨.int32,_⟩))
    return .failure "42883" (QueryLookup.Error.noOperator op.symbol).detail

private def firstLock (path : List Name) (i : Nat) (alias : Option Name) : Item :=
  .expression (.call path [.parameter (.numbered i)]) alias

private def notify (path : List Name) (i j : Nat) (alias : Option Name) : Item :=
  .expression (.call path [asText i,asText j]) alias

/-- Earlier cast and clause errors outrank the final unresolved-slot
check. A bare, single-argument advisory lock fixes its input as bigint. -/
inductive Backend (q : Q) : String → Type where
  | gap (lock : BackendEffectContract.function? path = some .advisoryXactLock)
      (source : (q == plainQuery [firstLock path i a]) = true)
      (skip : 1 < i) (bound : i ≤ 65535)
      (typed : BackendEffectContract.Certificate .basicV37 (lockEnv i) (plainQuery [firstLock path i a])) :
      Backend q "42P18"
  | boolean (lock : BackendEffectContract.function? path = some .advisoryXactLock)
      (source : (q == plainQuery [firstLock path i a,.expression (.cast (.parameter (.numbered i)) ⟨.bool,[]⟩) b]) = true)
      (bound : i ≤ 65535)
      (typed : BackendEffectContract.Certificate .basicV37 (lockEnv i) (plainQuery [firstLock path i a])) :
      Backend q "42846"
  | predicate (called : BackendEffectContract.function? path = some .notify)
      (source : (q == plainQuery [notify path i j a] (some (asText k))) = true)
      (bound : [i,j,k].all (fun n => 0 < n && n ≤ 65535) = true)
      (typed : BackendEffectContract.Certificate .basicV37 (textEnv i j k) (plainQuery [notify path i j a]))
      (text : ExprValidCore NoSubqueries (textEnv i j k) [] .empty (asText k)
        (some ⟨.text,true⟩) [.numbered k]) :
      Backend q "42804"

private def backend? (q : Q) : Option (Σ state, Backend q state) := do
  let .select s := q.body | none
  match s.items,s.whereClause with
  | .expression (.call path [.parameter (.numbered i)]) a :: rest,none =>
    if lock : BackendEffectContract.function? path = some .advisoryXactLock then
      if hi : i ≤ 65535 then
        let cert ← (BackendEffectContract.check 1024 .basicV37 (lockEnv i)
          (plainQuery [firstLock path i a])).toOption
        match rest with
        | [] =>
          if gap : 1 < i then
            if shape : q == plainQuery [firstLock path i a] then
              return ⟨_,.gap lock shape gap hi cert⟩
          none
        | [.expression (.cast (.parameter (.numbered _)) ⟨.bool,[]⟩) b] =>
          guard (b.all TableNamespace.idOK)
          if shape : q == plainQuery [firstLock path i a,
              .expression (.cast (.parameter (.numbered i)) ⟨.bool,[]⟩) b] then
            return ⟨_,.boolean lock shape hi cert⟩
          none
        | _ => none
    none
  | [.expression (.call path [.cast (.parameter (.numbered i)) _,.cast (.parameter (.numbered j)) _]) a],
      some (.cast (.parameter (.numbered k)) _) =>
    if called : BackendEffectContract.function? path = some .notify then
      if shape : q == plainQuery [notify path i j a] (some (asText k)) then
        if bound : [i,j,k].all (fun n => 0 < n && n ≤ 65535) then
          let env := textEnv i j k
          let cert ← (BackendEffectContract.check 1024 .basicV37 env (plainQuery [notify path i j a])).toOption
          let pred ← (checkCompleteExpr 1024 .basicV37 env .empty (asText k)).toOption
          if ty : pred.type = some ⟨.text,true⟩ then
            if used : pred.uses = [.numbered k] then
              return ⟨_,.predicate called shape bound cert (by rw [← ty,← used]; exact pred.valid)⟩
    none
  | _,_ => none

/-- The inner SELECT produces one text aggregate over a local integer
series. Resolve that aggregate before coercing the next repeat argument.
FORMAT consumes the sublink as data. Its format text is never executed. -/
private def formatted? (e : E) (alias : Option Name) : Option Verdict := do
  let .call outer [.call fmt [.literal (.text _),.scalarQuery q]] := e | none
  guard (builtin "format" fmt && outer.length == 1 && outer.all TableNamespace.idOK)
  let .select s := q.body | none
  let [.expression (.call rep [agg,count]) label] := s.items | none
  let .call collect [.call convert [.column none _ none,.literal (.text _)],.literal (.text _)] := agg | none
  let some (.rangeFunction (.call series [a,b]) (some rel) [] false false) := s.source | none
  guard (q == {body := .select {items := s.items,source := s.source}} && label.all TableNamespace.idOK &&
    TableNamespace.idOK rel && builtin "generate_series" series && integer a && integer b &&
    builtin "repeat" rep && builtin "string_agg" collect && builtin "to_char" convert)
  let src ← (checkSource 1024 .basicV37 [] [] [] s.source).toOption
  guard src.uses.isEmpty
  let .ok ⟨column,uses,_⟩ := AggregateContract.checkValue .basicV37 [] [] src.scope [] 1024 agg | none
  guard (column.type.base == .text && uses.isEmpty)
  if let .cast (.literal (.text raw)) ⟨.int,[]⟩ := count then
    let .refused code := LiteralInput.classify .int32 raw | none
    return .failure code "Invalid integer repeat count before resolving the outer function"
  guard (integer count && builtin "md5" outer)
  return projected e alias .text

structure Decision where
  rule : String
  result : Verdict

/-- A stock call can contain a timestamp that is valid only for some
session offsets. Check literal casts in argument order and use UTC only
for the unresolved timestamp bounds. Require an exact built-in overload
so no implicit input conversion or user-defined call is assumed. -/
private def utcCall? (e : E) (a : Option Name) : Option Verdict := do
  let .call path args := e | none
  let name ← builtinName path
  let mut inputs := []
  let mut boundary := false
  for arg in args do
    let .cast (.literal (.text raw)) target := arg | none
    if named target "timestamptz" || target == ⟨.timestampTZ,[]⟩ then
      if let some result := LiteralInput.utcTimestampLimit raw then
        match result with
        | .accepted =>
          inputs := .known ⟨.timestampTZ [],false⟩ :: inputs
          boundary := true
          continue
        | .refused code => return .failure code "Timestamp outside the UTC range"
        | .outside => return ← none
    let cert ← (checkCompleteExpr 256 .basicV37 [] .empty arg).toOption
    guard cert.uses.isEmpty
    let some ty := cert.type | none
    guard (ty.base matches .interval _ | .date | .timestamp _ | .timestampTZ _)
    inputs := .known ty :: inputs
  guard boundary
  let exact ← resolveExactBuiltin name inputs.reverse
  let result ← callSignature path inputs.reverse
  guard (result.base == exact.output && result.base.defaultCollation.isNone)
  return projected e a result.base result.nullable

private def single? (e : E) (a : Option Name) : Option Decision := do
  match e with
  | .subscript .. =>
    let r ← subscript? e a
    return ⟨"subscripts",r.val⟩
  | .inList .. => return ⟨"geometry",← geometry? e⟩
  | .binary .mul .. => return ⟨"contextual-float",← money? e⟩
  | .binary .add .. => return ⟨"interval",← interval? e a⟩
  | .binary .eq .. | .binary .ne .. | .binary .and .. => return ⟨"registry",← registry? e a⟩
  | .cast input target =>
    if named target "timestamptz" || target == ⟨.timestampTZ,[]⟩ then
      let .literal (.text raw) := input | none
      match ← LiteralInput.utcTimestampLimit raw with
      | .accepted => return ⟨"utc-limit", projected e a (.timestampTZ []) false⟩
      | .refused code => return ⟨"utc-limit",.failure code "Timestamp outside the UTC range"⟩
      | .outside => none
    if named target "regclass" then return ⟨"registry",← regclass? e a⟩
    return ⟨"interval",← interval? e a⟩
  | .pgScalar (.modifiedCast ..) _ | .pgScalar (.modifiedTreat ..) _ =>
    return ⟨"written-type",← written? e⟩
  | .call .. =>
    if let some v := utcCall? e a then return ⟨"utc-limit",v⟩
    if let some v := formatted? e a then return ⟨"formatted-aggregate",v⟩
    return ⟨"call-input",← routine? e⟩
  | _ => none

private def derive (q : Q) : Option Decision := do
  if let some v := missingPrefix? 16 q then return ⟨"prefix-operator",v⟩
  let .select s := q.body | none
  if !q.ctes.isEmpty then return ⟨"nested-cast",← cteCast? q⟩
  if q == {body := .select {items := s.items, source := s.source}} then
    if let some v := setLax? s then return ⟨"jsonb-arguments",v⟩
    if let some v := recordField? s then return ⟨"jsonb-descriptor",v⟩
  if let some v := contextualLiterals? q then return ⟨"contextual-literals",v⟩
  if !q.orderBy.isEmpty then return ⟨"sort-operator",← sort? q⟩
  if s.source.isSome then return ⟨"xml-document",← xml? q⟩
  if let some ⟨state,_⟩ := backend? q then
    let detail := match state with
      | "42P18" => "An earlier parameter slot has no inferred type"
      | "42846" => "No cast from the inferred bigint parameter to boolean"
      | _ => "The WHERE clause requires boolean, got text"
    return ⟨"backend-parameters",.failure state detail⟩
  guard (q == plainQuery s.items && s.items.all (fun i => match i with
    | .expression _ a => a.all TableNamespace.idOK | _ => false))
  if let some v := collations? s.items then return ⟨"collation-order",v⟩
  if let some v := eventFields? s.items then return ⟨"rewrite-descriptor",v⟩
  let [.expression e a] := s.items | none
  if let some v := documentProjection? e a then return ⟨"jsonb-expression",v⟩
  single? e a

structure Certificate (q : Q) where
  decision : Decision
  checked : derive q = some decision

def check? (q : Q) : Option (Certificate q) :=
  match h : derive q with
  | some d => some ⟨d,h⟩
  | none => none

def conditions (d : Decision) : List String :=
  ["Extended Parse and Describe with no supplied parameter OIDs, stock PostgreSQL 16.15 signatures and casts, UTF8, bootstrap privileges and default settings. Functions and statements are not executed."] ++
    match d.rule with
    | "contextual-literals" =>
      ["The current database is postgres and its deterministic pg_catalog ICU and libc collations match the pinned UTF8 inventory."] ++
      (if d.result matches .failure "3F000" "No temporary namespace has been allocated" then ["No temporary namespace has been allocated."] else [])
    | "collation-order" => ["The deterministic pg_catalog ICU and libc collations match the pinned UTF8 inventory."]
    | "contextual-float" => ["Use the C monetary locale."]
    | "utc-limit" => ["Use TimeZone UTC for the unzoned boundary clock."]
    | "xml-document" => ["PostgreSQL XML support is available."]
    | _ => []

end SQLean.InitialCatalog.ScalarBoundaries
