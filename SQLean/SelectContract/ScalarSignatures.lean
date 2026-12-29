import SQLean.SelectContract.ExactBuiltinCatalog

/-! Fixed PostgreSQL 16 scalar signatures and contextual common-type rules.
This module contains no recursive expression inference or executable checker.
The finite catalog is normative for this closed built-in profile; user-defined
functions and search-path overrides are outside its function environment.

References: PostgreSQL 16 pg_proc.dat, pg_cast.dat, pg_operator.dat and the
documented function and UNION/CASE type-resolution procedures.
-/
namespace SQLean.SelectContract
open Advanced

/-- String constants and NULL have unknown input type in a contextual call.
Their nullability differs. Declared TEXT columns/parameters remain concrete. -/
inductive ScalarInput where
  | unknown (nullable : Bool)
  | known (type : ExactType)
  deriving Repr, BEq, DecidableEq

def scalarInput (expr : Advanced.Expr) (type : ExprType) : ScalarInput :=
  match expr with
  | .literal (.text _) => .unknown false
  | .collate arg _ => scalarInput arg type
  | _ => match type with | none => .unknown true | some type => .known type

def scalarInputs (exprs : List Advanced.Expr) (types : List ExprType) : List ScalarInput :=
  (exprs.zip types).map fun (expr, type) => scalarInput expr type

def ScalarInput.nullable : ScalarInput → Bool
  | .unknown nullable => nullable
  | .known type => type.nullable

def ScalarInput.base : ScalarInput → Option ScalarType
  | .unknown _ => none
  | .known type => some type.base

def typeCategory (type : ScalarType) : Nat :=
  if type.numericRank.isSome || type == .catalogAtom .regtype then 0
  else if type.isString then 1
  else match type with
  | .bool => 2
  | .date | .time _ | .timeTZ _ | .timestamp _ | .timestampTZ _ => 3
  | .interval _ | .intervalRange .. => 4
  | .array _ => 6
  | _ => 5

def preferredType (type : ScalarType) : Bool :=
  match type.unmodified with
  | .doublePrecision | .text | .bool | .timestampTZ _ | .interval _ => true
  | _ => false

/-- Catalog implicit casts, distinct from assignment and explicit casts. -/
def implicitCast (source target : ScalarType) : Bool :=
  match source, target with
  | .array a, .array b => implicitCast a b
  | _, _ =>
    let a := source.unmodified
    let b := target.unmodified
    a == b ||
    (match a.numericRank, b.numericRank with
     | some i, some j => i ≤ j
     | _, _ => false) ||
    (b == .catalogAtom .regtype && [ScalarType.smallInt,.int32,.int64].contains a) ||
    ((a == .catalogAtom .internalChar || a == .catalogAtom .nodeTree) && b == .text) ||
    -- Extended statistics fields have binary casts to bytea and implicit
    -- I/O casts to text. This applies to a bound field, without admitting
    -- arbitrary literals or declarations of these internal types.
    ((a matches .catalogAtom .pgNdistinct | .catalogAtom .pgDependencies | .catalogAtom .pgMcvList) &&
      (b == .bytea || b == .text)) ||
    (a.isString && b.isString &&
      (a != .name || b == .name || b == .text)) ||
    (match a, b with
     | .bit _, .varbit _ | .varbit _, .bit _ => true
     | .date, .timestamp _ | .date, .timestampTZ _ | .timestamp _, .timestampTZ _
     | .time _, .timeTZ _ | .time _, .interval _ => true
     | _, _ => false)

def acceptsInput (input : ScalarInput) (target : ScalarType) : Bool :=
  match input with | .unknown _ => true | .known type => implicitCast type.base target

structure FunctionOverload where
  inputs : List ScalarType
  output : ScalarType
  deriving Repr, BEq, DecidableEq

/-- The five admitted PostgreSQL scalar `||` catalog declarations.
Polymorphic text conversion is distinct from an implicit cast to TEXT.
Array concatenation/append/prepend have separate, non-strict semantics. -/
inductive ConcatOperator where
  | textText | textOther | otherText | jsonb | bytea | vector | query
  deriving Repr, BEq, DecidableEq

def concatOperators : List ConcatOperator :=
  [.textText, .textOther, .otherText, .jsonb, .bytea, .vector, .query]

def ConcatOperator.catalogInputs : ConcatOperator → List String
  | .textText => ["text", "text"]
  | .textOther => ["text", "anynonarray"]
  | .otherText => ["anynonarray", "text"]
  | .jsonb => ["jsonb", "jsonb"]
  | .bytea => ["bytea", "bytea"]
  | .vector => ["tsvector","tsvector"]
  | .query => ["tsquery","tsquery"]

def ConcatOperator.output : ConcatOperator → ScalarType
  | .textText | .textOther | .otherText => .text
  | .jsonb => .jsonb
  | .bytea => .bytea
  | .vector => .catalogAtom .tsvector
  | .query => .catalogAtom .tsquery

def ConcatOperator.functionName : ConcatOperator → String
  | .textText => "textcat"
  | .textOther => "textanycat"
  | .otherText => "anytextcat"
  | .jsonb => "jsonb_concat"
  | .bytea => "byteacat"
  | .vector => "tsvector_concat"
  | .query => "tsquery_or"

/-- Selected catalog family and concrete argument instantiation. A polymorphic
argument retains its scalar identity; modifiers do not select an overload. -/
structure ConcatSignature where
  operator : ConcatOperator
  inputs : List ScalarType
  output : ScalarType
  deriving Repr, BEq, DecidableEq

/-- The internal "char" and pg_node_tree have extra implicit casts.
The catalog vectors can participate in array concatenation. None of
these can be resolved by the generic text/anynonarray fallback. -/
def deferredConcat (x : ScalarInput) : Bool :=
  x.base.any fun b => b matches .catalogAtom .internalChar | .catalogAtom .nodeTree |
    .catalogAtom .int2vector | .catalogAtom .oidvector | .catalogAtom .anyarray | .catalogAtom .anyrange

/-- Closed scalar resolution for `||`, including PostgreSQL's exact-type
assumption for a single unknown operand. An unknown next to JSONB or BYTEA
receives that type; explicit TEXT selects a text conversion overload instead.
All admitted families propagate SQL NULL and return a non-NULL result on
successful non-NULL inputs. Literal parsing and value conversion can fail. -/
def concatSignature (left right : ScalarInput) : Option ConcatSignature := do
  guard (!deferredConcat left && !deferredConcat right)
  let textText := some ⟨.textText, [.text, .text], .text⟩
  let jsonb := some ⟨.jsonb, [.jsonb, .jsonb], .jsonb⟩
  let bytea := some ⟨.bytea, [.bytea, .bytea], .bytea⟩
  match left.base.map ScalarType.unmodified, right.base.map ScalarType.unmodified with
  | some (.catalogAtom .tsvector), some (.catalogAtom .tsvector)
  | some (.catalogAtom .tsvector), none | none, some (.catalogAtom .tsvector) =>
    some ⟨.vector, [.catalogAtom .tsvector,.catalogAtom .tsvector], .catalogAtom .tsvector⟩
  | some (.catalogAtom .tsquery), some (.catalogAtom .tsquery)
  | some (.catalogAtom .tsquery), none | none, some (.catalogAtom .tsquery) =>
    some ⟨.query, [.catalogAtom .tsquery,.catalogAtom .tsquery], .catalogAtom .tsquery⟩
  | none, none => textText
  | none, some b =>
      if b.isArray then none
      else if b == .jsonb then jsonb
      else if b == .bytea then bytea
      else if b.isString then textText
      else some ⟨.textOther, [.text, b], .text⟩
  | some a, none =>
      if a.isArray then none
      else if a == .jsonb then jsonb
      else if a == .bytea then bytea
      else if a.isString then textText
      else some ⟨.otherText, [a, .text], .text⟩
  | some a, some b =>
      if a.isArray || b.isArray then none
      else if a.isString && b.isString then textText
      else if a.isString then some ⟨.textOther, [.text, b], .text⟩
      else if b.isString then some ⟨.otherText, [a, .text], .text⟩
      else if a == .jsonb && b == .jsonb then jsonb
      else if a == .bytea && b == .bytea then bytea
      else none

/-- PostgreSQL string-matching operators represented directly by this
increment. NOT ILIKE uses the existing unary-NOT normalization instead. -/
inductive StringMatchOperator where
  | ilike
  | regex (insensitive negated : Bool)
  deriving Repr, BEq, DecidableEq

def stringMatchOperators : List StringMatchOperator :=
  [.ilike, .regex false false, .regex true false, .regex false true, .regex true true]

def StringMatchOperator.toSql : StringMatchOperator → String
  | .ilike => "~~*"
  | .regex false false => "~"
  | .regex true false => "~*"
  | .regex false true => "!~"
  | .regex true true => "!~*"

def StringMatchOperator.functionName (operator : StringMatchOperator) (charLeft : Bool) : String :=
  (if charLeft then "bpchar" else "text") ++
    match operator with
    | .ilike => "iclike"
    | .regex false false => "regexeq"
    | .regex true false => "icregexeq"
    | .regex false true => "regexne"
    | .regex true true => "icregexne"

/-- Exact native implementation for the three admitted left input families. -/
def StringMatchOperator.nativeFunctionName (operator : StringMatchOperator)
    (left : ScalarType) : Option String := do
  let functionPrefix ← match left.unmodified with
    | .name => some "name" | .text => some "text" | .char _ => some "bpchar"
    | _ => none
  pure (functionPrefix ++ match operator with
    | .ilike => "iclike"
    | .regex false false => "regexeq"
    | .regex true false => "icregexeq"
    | .regex false true => "regexne"
    | .regex true true => "icregexne")

/-- All admitted ILIKE/regex operators have these three declared signatures.
CHAR on the left retains its padding through the bpchar-specific operator.
CHAR on the right is converted to TEXT, which strips its padding. -/
def stringMatchOverloads : List FunctionOverload :=
  [⟨[.text, .text], .bool⟩, ⟨[.char [], .text], .bool⟩, ⟨[.name, .text], .bool⟩]

/-- Exact closed string operand selection. Unknown constants receive TEXT
context; a known CHAR left operand selects the bpchar overload. Unlike
concatenation, these operators do not accept arbitrary nonarray scalars.
BYTEA is admitted only by the separate LIKE rule. -/
def stringMatchSignature (left right : ScalarInput) : Option FunctionOverload :=
  let accepts : ScalarInput → Bool
    | .unknown _ => true
    | .known type => type.base.isString
  if accepts left && accepts right then
    let first := match left.base with
      | some (.char _) => ScalarType.char []
      | some .name => .name
      | _ => .text
    some ⟨[first, .text], .bool⟩
  else none

private def keepBest {α : Type} (score : α → Nat) (candidates : List α) : List α :=
  let best := (candidates.map score).foldl max 0
  candidates.filter fun candidate => score candidate == best

private def exactScore (args : List ScalarInput) (inputs : List ScalarType) : Nat :=
  ((args.zip inputs).filter fun (arg, expected) =>
    arg.base.any fun base => base.unmodified == expected.unmodified).length

private def preferredScore (category : ScalarType → Nat) (preferred : ScalarType → Bool)
    (args : List ScalarInput) (inputs : List ScalarType) : Nat :=
  ((args.zip inputs).filter fun (arg, expected) =>
    arg.base.any fun base => base.unmodified == expected.unmodified ||
      (category base == category expected && preferred expected)).length

private def unknownPosition (candidates : List FunctionOverload) (index : Nat) :
    List FunctionOverload :=
  let types := candidates.filterMap fun candidate => candidate.inputs[index]?
  let categories := types.map typeCategory
  let category := if categories.contains 1 then some 1 else
    categories.head?.filter fun first => categories.all (· == first)
  match category with
  | none => []
  | some category =>
    let matching := candidates.filter fun candidate =>
      (candidate.inputs[index]?).any fun type => typeCategory type == category
    if matching.any (fun candidate => (candidate.inputs[index]?).any preferredType) then
      matching.filter fun candidate => (candidate.inputs[index]?).any preferredType
    else matching

def FunctionOverload.accepts (args : List ScalarInput) (candidate : FunctionOverload) : Bool :=
  candidate.inputs.length == args.length &&
    (args.zip candidate.inputs).all (fun (arg, expected) => acceptsInput arg expected)

private def rankedOverloads (catalog : List FunctionOverload) (args : List ScalarInput) :
    List FunctionOverload :=
  let compatible := catalog.filter (FunctionOverload.accepts args)
  let exact := keepBest (fun c => exactScore args c.inputs) compatible
  keepBest (fun c => preferredScore typeCategory preferredType args c.inputs) exact

/-- Finite catalog overload resolution. No expression is recursively inspected.
Only admitted overloads can be returned; ambiguous matches return none. -/
def resolveOverload (catalog : List FunctionOverload) (args : List ScalarInput) :
    Option FunctionOverload :=
  let preferred := rankedOverloads catalog args
  let filtered := (args.zipIdx).foldl (fun candidates (arg, index) =>
    match arg with | .known _ => candidates | .unknown _ => unknownPosition candidates index) preferred
  match filtered with
  | [candidate] => some candidate
  | _ =>
    let known := args.filterMap ScalarInput.base
    match known.head? with
    | none => none
    | some first =>
      if !known.all (fun type => type.unmodified == first.unmodified) then none
      else match filtered.filter (fun candidate =>
        (args.zip candidate.inputs).all fun (arg, expected) =>
          match arg with | .known _ => true | .unknown _ => implicitCast first expected) with
      | [candidate] => some candidate
      | _ => none

/-- PostgreSQL 16's eight substring declarations. Both bit-string overloads
return BIT without a length modifier. VARBIT uses its implicit cast to BIT. -/
def substringCatalog : List FunctionOverload :=
  [⟨[.text, .int32], .text⟩, ⟨[.text, .int32, .int32], .text⟩,
   ⟨[.bytea, .int32], .bytea⟩, ⟨[.bytea, .int32, .int32], .bytea⟩,
   ⟨[.bit [], .int32], .bit []⟩, ⟨[.bit [], .int32, .int32], .bit []⟩,
   ⟨[.text, .text], .text⟩, ⟨[.text, .text, .text], .text⟩]

/-- Regex extraction can return SQL NULL when no match is found, even with
non-NULL operands. Positional extraction only propagates operand NULL flags.
The selected declaration, rather than special-syntax spelling, decides this. -/
def substringNullable (selected : FunctionOverload) (inputs : List ScalarInput) : Bool :=
  selected.inputs == [.text, .text] || selected.inputs == [.text, .text, .text] ||
    inputs.any ScalarInput.nullable

/-- PostgreSQL 16's six SQL EXTRACT declarations. The syntactic field is
passed as TEXT; temporal input modifiers do not select a different overload.
Every declaration returns unmodified NUMERIC, unlike date_part's FLOAT8. -/
def extractCatalog : List FunctionOverload :=
  [.date, .time [], .timeTZ [], .timestamp [], .timestampTZ [], .interval []].map
    fun temporal => ⟨[.text, temporal], .numeric []⟩

/-- Unknown temporal operands remain ambiguous across the datetime/interval
categories. Concrete TEXT is not implicitly parsed as a temporal value. -/
def extractSignature (input : ScalarInput) : Option FunctionOverload :=
  resolveOverload extractCatalog [.known ⟨.text, false⟩, input]

/-- DATE and both timestamp families admit infinity: successful extraction
of some fields then yields SQL NULL even with a non-NULL operand. Other
admitted families only propagate their operand's SQL NULL. Field recognition,
field/type compatibility and input conversion remain runtime obligations. -/
def extractNullable (input : ScalarInput) : Bool :=
  match input.base with
  | some .date | some (.timestamp _) | some (.timestampTZ _) => true
  | _ => input.nullable

def jsonAccessOperators : List Advanced.JsonAccessOp :=
  [.field, .fieldText, .path, .pathText]

def jsonAccessSpelling : Advanced.JsonAccessOp → String
  | .field => "->"
  | .fieldText => "->>"
  | .path => "#>"
  | .pathText => "#>>"

/-- The complete twelve PostgreSQL JSON/JSONB extraction declarations.
An arrow takes either an INTEGER index or TEXT object key; a path takes
TEXT[]. Neither scalar JSON family is silently converted to the other. -/
def jsonAccessCatalog (op : Advanced.JsonAccessOp) : List FunctionOverload :=
  [.json, .jsonb].flatMap fun base =>
    let output := match op with
      | .field | .path => base
      | .fieldText | .pathText => ScalarType.text
    let keys := match op with
      | .field | .fieldText => [ScalarType.text, .int32]
      | .path | .pathText => [ScalarType.array .text]
    keys.map fun key => ⟨[base, key], output⟩

/-- Native function identity for each admitted extraction declaration.
Path functions have a variadic catalog parameter, but the operator passes
one TEXT[] argument; their fixed declared argument count remains two. -/
def jsonAccessFunctionName (op : Advanced.JsonAccessOp)
    (base key : ScalarType) : Option String := do
  let functionStem ← match base with
    | .json => some "json"
    | .jsonb => some "jsonb"
    | _ => none
  let suffix ← match op, key with
    | .field, .text => some "_object_field"
    | .fieldText, .text => some "_object_field_text"
    | .field, .int32 => some "_array_element"
    | .fieldText, .int32 => some "_array_element_text"
    | .path, .array .text => some "_extract_path"
    | .pathText, .array .text => some "_extract_path_text"
    | _, _ => none
  pure (functionStem ++ suffix)

/-- Finite operator selection retains the exact input/result types. SMALLINT
indices widen to INTEGER, string keys coerce to TEXT, and string-array paths
coerce elementwise to TEXT[]. Unknown RHS arrows prefer TEXT; unknown LHS
remains ambiguous between JSON and JSONB. Input-content errors are separate. -/
def jsonAccessSignature (op : Advanced.JsonAccessOp) (arg key : ScalarInput) :
    Option FunctionOverload :=
  resolveOverload (jsonAccessCatalog op) [arg, key]

/-- The three admitted JSONB existence operators retain their exact spellings. -/
def jsonExistenceOperators : List Advanced.JsonExistenceOp := [.key, .any, .all]

def jsonExistenceSpelling : Advanced.JsonExistenceOp → String
  | .key => "?" | .any => "?|" | .all => "?&"

def jsonExistenceFunctionName : Advanced.JsonExistenceOp → String
  | .key => "jsonb_exists" | .any => "jsonb_exists_any" | .all => "jsonb_exists_all"

/-- Strict, immutable, scalar Boolean declarations. NULL array members are
skipped by the array variants; only the outer argument flags affect nullability. -/
def jsonExistenceCatalog (op : Advanced.JsonExistenceOp) : List FunctionOverload :=
  [⟨[.jsonb, match op with | .key => .text | .any | .all => .array .text], .bool⟩]

/-- PostgreSQL also has binary POINT ?| POINT. Two unknown operands therefore
remain ambiguous for ?|, even though the JSONB-only inventory has one candidate.
The other two binary spellings have unique built-in declarations, and can give
both unknown constants their JSONB/TEXT or JSONB/TEXT[] context. Known JSON and
TEXT subjects do not become JSONB implicitly; string keys/arrays do coerce. -/
def jsonExistenceSignature (op : Advanced.JsonExistenceOp) (arg keys : ScalarInput) :
    Option FunctionOverload :=
  if op == .any && arg.base == some (.catalogAtom .point) && keys.base == some (.catalogAtom .point) then
    some ⟨[.catalogAtom .point,.catalogAtom .point],.bool⟩
  else if op == .any && arg.base.isNone && keys.base.isNone then none
  else resolveOverload (jsonExistenceCatalog op) [arg, keys]

/-- The two directions share an exact JSONB/JSONB declaration; the AST retains
their spelling instead of swapping operands. -/
def jsonContainmentDirections : List Bool := [false, true]

def jsonContainmentSpelling (containedBy : Bool) : String :=
  if containedBy then "<@" else "@>"

def jsonContainmentFunctionName (containedBy : Bool) : String :=
  if containedBy then "jsonb_contained" else "jsonb_contains"

/-- JSONB containment is strict in both arguments. An unknown constant can
receive JSONB context from the other operand; two unknowns are ambiguous in
PostgreSQL's full built-in operator environment, which also contains array,
range, geometric and text-search families. A JSONB-only candidate list must
therefore not resolve that pair by pretending those other families are absent.
Known TEXT and JSON do not implicitly become JSONB. Array containment requires
its own polymorphic and element-comparison rules and is outside this rule. -/
def jsonContainmentSignature (left right : ScalarInput) : Option FunctionOverload :=
  match left.base, right.base with
  | some .jsonb, some .jsonb
  | some .jsonb, none
  | none, some .jsonb => some ⟨[.jsonb, .jsonb], .bool⟩
  | _, _ => none

/-- The three strict PostgreSQL anyarray predicates share element-equality
requirements but retain separate native functions and operator spellings. -/
inductive ArrayPredicateOperator where
  | contains | containedBy | overlap
  deriving Repr, BEq, DecidableEq

def arrayPredicateOperators : List ArrayPredicateOperator := [.contains, .containedBy, .overlap]

def ArrayPredicateOperator.toSql : ArrayPredicateOperator → String
  | .contains => "@>" | .containedBy => "<@" | .overlap => "&&"

def ArrayPredicateOperator.functionName : ArrayPredicateOperator → String
  | .contains => "arraycontains" | .containedBy => "arraycontained" | .overlap => "arrayoverlap"

def ArrayPredicateOperator.catalogInputs (_ : ArrayPredicateOperator) : List String :=
  ["anyarray", "anyarray"]

def ArrayPredicateOperator.catalogOutput (_ : ArrayPredicateOperator) : String := "boolean"

/-- Closed element equality inventory. VARCHAR uses the TEXT equality
implementation; CHAR uses bpchar equality. JSON has no admitted equality
implementation, even though the generic anyarray operator can analyze. -/
def arrayPredicateElementTypes : List ScalarType :=
  [.smallInt, .int32, .int64, .numeric [], .real, .doublePrecision,
   .text, .name, .varchar [], .char [], .bool, .date, .time [], .timeTZ [],
   .timestamp [], .timestampTZ [], .interval [], .uuid, .jsonb, .bytea]

/-- anyarray requires identical element identities after typmod erasure.
Unlike anycompatiblearray concatenation, no cross-element widening occurs.
A single unknown input is contextually the known operand's array type. -/
def arrayPredicateElement (left right : ScalarInput) : Option ScalarType :=
  match left.base.map ScalarType.unmodified, right.base.map ScalarType.unmodified with
  | some (.array a), some (.array b) => if a == b then some a else none
  | some (.array a), none | none, some (.array a) => some a
  | _, _ => none

def arrayPredicateMissingEquality (left right : ScalarInput) : Bool :=
  (arrayPredicateElement left right).any fun element => !arrayPredicateElementTypes.contains element

/-- Admitted concrete anyarray instantiation. The equality inventory is a
separate requirement from native generic-operator availability, so a matching
JSON[] pair is a coverage gap rather than claimed native analysis rejection. -/
def arrayPredicateSignature (left right : ScalarInput) : Option FunctionOverload := do
  let element ← arrayPredicateElement left right
  if arrayPredicateElementTypes.contains element then
    some ⟨[element.asArray, element.asArray], .bool⟩
  else none

/-- The range and multirange operators require one pg_range family. Only
containment admits a scalar element, on the contained side. The array cases
retain their own element-equality premise. -/
def collectionPredicateSignature (containedBy : Option Bool) (left right : ScalarInput) :
    Option FunctionOverload := do
  -- PostgreSQL also spells TSQUERY conjunction as &&. Its result remains
  -- TSQUERY, while the two TSQUERY containment operators return Boolean.
  let query := ScalarType.catalogAtom .tsquery
  if (left.base == some query || right.base == some query) &&
      acceptsInput left query && acceptsInput right query then
    return ⟨[query, query], if containedBy.isNone then query else .bool⟩
  if let some t := (left.base.orElse fun _ => right.base) then
    if t.singleRange?.isSome && (left.base.isNone || right.base.isNone) then
      return ⟨[t,t], .bool⟩
  if let (some a, some b) := (left.base.map ScalarType.unmodified, right.base.map ScalarType.unmodified) then
    if a.sameRangeFamily b then return ⟨[a,b], .bool⟩
    if let some reverse := containedBy then
      let (container, element) := if reverse then (b,a) else (a,b)
      if (container.singleRange? >>= ScalarType.rangeSubtype?) == some element then
        return ⟨[a,b], .bool⟩
  arrayPredicateSignature left right

private def unaryOverloads (inputs : List ScalarType) (output : Option ScalarType := none) :
    List FunctionOverload :=
  inputs.map fun input => ⟨[input], output.getD input⟩

def numericTypes : List ScalarType :=
  [.smallInt, .int32, .int64, .numeric [], .real, .doublePrecision]

/-- Context-dependent results are typed relative to the fixed PostgreSQL
session-function environment. No database/user/schema value is inferred from
relation visibility metadata. Empty search_path can make CURRENT_SCHEMA NULL;
authentication methods without an external identity can make SYSTEM_USER NULL. -/
def contextValueType : Advanced.ContextValue → ExactType
  | .currentDate => ⟨.date,false⟩
  | .currentTime p => ⟨.timeTZ (p.toList.map (min 6)),false⟩
  | .currentTimestamp p => ⟨.timestampTZ (p.toList.map (min 6)),false⟩
  | .localTime p => ⟨.time (p.toList.map (min 6)),false⟩
  | .localTimestamp p => ⟨.timestamp (p.toList.map (min 6)),false⟩
  | .currentSchema => ⟨.name, true⟩
  | .systemUser => ⟨.text, true⟩
  | .currentCatalog | .currentUser | .user | .currentRole | .sessionUser => ⟨.name, false⟩

def contextValueLabel : Advanced.ContextValue → Name
  | .currentDate => "current_date" | .currentTime _ => "current_time" | .currentTimestamp _ => "current_timestamp"
  | .localTime _ => "localtime" | .localTimestamp _ => "localtimestamp"
  | .currentSchema => "current_schema" | .currentCatalog => "current_catalog"
  | .currentUser => "current_user" | .user => "user" | .currentRole => "current_role"
  | .sessionUser => "session_user" | .systemUser => "system_user"

def contextFunctionNames : List Name :=
  ["current_schema", "current_database", "current_schemas", "current_user", "session_user", "system_user"]

def contextFunctionCatalog : Name → List FunctionOverload
  | "current_schema" | "current_database" | "current_user" | "session_user" => [⟨[], .name⟩]
  | "current_schemas" => [⟨[.bool], .array .name⟩]
  | "system_user" => [⟨[], .text⟩]
  | _ => []

/-- The only admitted default values in this increment. Their exact catalog
values are zero; their independent static inputs are nonnullable concrete types. -/
inductive FunctionDefault where
  | intZero | floatZero
  deriving Repr, BEq, DecidableEq

def FunctionDefault.input : FunctionDefault → ScalarInput
  | .intZero => .known ⟨.int32, false⟩
  | .floatZero => .known ⟨.doublePrecision, false⟩

structure FunctionParameter where
  name : Name
  type : ScalarType
  defaultValue : Option FunctionDefault := none
  deriving Repr, BEq, DecidableEq

/-- PostgreSQL 16's complete make_interval argument declaration. Names are
case-sensitive decoded identifiers, not flattened SQL fragments. -/
def makeIntervalParameters : List FunctionParameter :=
  (["years", "months", "weeks", "days", "hours", "mins"].map
    fun name => ⟨name, .int32, some .intZero⟩) ++
  [⟨"secs", .doublePrecision, some .floatZero⟩]

def makeIntervalCatalog : List FunctionOverload :=
  [⟨makeIntervalParameters.map FunctionParameter.type, .interval []⟩]

/-- Applied only after independent slot binding/default expansion. Literal
parsing, rounding and interval arithmetic remain runtime value obligations. -/
def makeIntervalSignature (inputs : List ScalarInput) : Option ExactType := do
  let selected ← resolveOverload makeIntervalCatalog inputs
  some ⟨selected.output, inputs.any ScalarInput.nullable⟩

/-- These text and numeric families have fixed input lists in pg_proc.
VARIADIC disables expansion but leaves all of these candidates eligible.
Range bounds and the geometric and search overloads of length are handled
by specializedCall before consulting the concrete signatures. -/
def textNumericFunctions : List Name :=
  ["abs", "sign", "ceil", "ceiling", "floor", "sqrt", "exp", "ln", "cbrt", "degrees", "radians",
   "round", "trunc", "log", "power", "div", "mod", "lower", "upper", "length", "char_length",
   "character_length", "octet_length", "btrim", "ltrim", "rtrim", "replace", "substr", "substring",
   "left", "right"]

/-- The generated catalog has all declarations of these seven names.
They also support implicit input coercion and contextual literal checks. -/
def generatedTextFunctions : List Name :=
  ["ascii", "bit_length", "chr", "md5", "repeat", "reverse", "strpos"]

/-- These names have complete fixed-arity families in ExactBuiltinCatalog.
The pg_proc inventory checks every OID, including both log10 overloads
and every candidate for the first argument of to_char. -/
def generatedCoercionFunctions : List Name :=
  ["sin", "cos", "tan", "cot", "asin", "acos", "atan", "atan2",
   "sind", "cosd", "tand", "cotd", "asind", "acosd", "atand", "atan2d",
   "sinh", "cosh", "tanh", "asinh", "acosh", "atanh", "log10",
   "starts_with", "encode", "decode", "to_char", "to_number"]

def fixedTextNumericFunction (name : Name) : Bool :=
  textNumericFunctions.contains name || generatedTextFunctions.contains name ||
    generatedCoercionFunctions.contains name || name == "to_date"

/-- Function names handled by the contextual, implicit-resolution profile. -/
def functionNames : List Name :=
  textNumericFunctions ++ ["to_date", "to_timestamp", "now", "transaction_timestamp", "statement_timestamp",
   "clock_timestamp", "pi", "random", "json_typeof", "jsonb_typeof", "json_array_length",
   "jsonb_array_length", "jsonb_set", "concat", "concat_ws", "num_nulls", "num_nonnulls"] ++ contextFunctionNames ++ ["make_interval"]

/-- Explicit supported built-in inventory. Overloads for SQL arrays, ranges,
composite values and other absent scalar types are not implicitly admitted. -/
def functionCatalog (name : Name) : List FunctionOverload :=
  match name with
  | "abs" | "sign" =>
    if name == "abs" then unaryOverloads numericTypes
    else unaryOverloads [.numeric [], .doublePrecision]
  | "ceil" | "ceiling" | "floor" | "sqrt" | "exp" | "ln" =>
      unaryOverloads [.numeric [], .doublePrecision]
  | "cbrt" | "degrees" | "radians" => unaryOverloads [.doublePrecision]
  | "round" | "trunc" =>
      -- An unknown unary trunc argument cannot select a type category.
      -- Both network types compete with the two numeric candidates.
      unaryOverloads [.numeric [], .doublePrecision] ++ [⟨[.numeric [], .int32], .numeric []⟩] ++
      (if name == "trunc" then unaryOverloads [.catalogAtom .macaddr, .catalogAtom .macaddr8] else [])
  | "log" => unaryOverloads [.numeric [], .doublePrecision] ++ [⟨[.numeric [], .numeric []], .numeric []⟩]
  | "power" => [⟨[.numeric [], .numeric []], .numeric []⟩,
      ⟨[.doublePrecision, .doublePrecision], .doublePrecision⟩]
  | "div" => [⟨[.numeric [], .numeric []], .numeric []⟩]
  | "mod" => [.smallInt, .int32, .int64, .numeric []].map fun type => ⟨[type, type], type⟩
  | "lower" | "upper" => [⟨[.text], .text⟩]
  | "left" | "right" => [⟨[.text, .int32], .text⟩]
  | "length" => unaryOverloads [.text, .char [], .bytea, .bit []] (some .int32) ++
      [⟨[.bytea, .name], .int32⟩]
  | "char_length" | "character_length" => unaryOverloads [.text, .char []] (some .int32)
  | "octet_length" => unaryOverloads [.text, .char [], .bytea, .bit []] (some .int32)
  | "btrim" | "ltrim" | "rtrim" =>
      [⟨[.text], .text⟩, ⟨[.text, .text], .text⟩, ⟨[.bytea, .bytea], .bytea⟩]
  | "replace" => [⟨[.text, .text, .text], .text⟩]
  | "substring" => substringCatalog
  | "substr" => [⟨[.text, .int32], .text⟩, ⟨[.text, .int32, .int32], .text⟩,
      ⟨[.bytea, .int32], .bytea⟩, ⟨[.bytea, .int32, .int32], .bytea⟩]
  | "to_date" => [⟨[.text, .text], .date⟩]
  | "to_timestamp" => [⟨[.text, .text], .timestampTZ []⟩, ⟨[.doublePrecision], .timestampTZ []⟩]
  | "now" | "transaction_timestamp" | "statement_timestamp" | "clock_timestamp" =>
      [⟨[], .timestampTZ []⟩]
  | "pi" | "random" => [⟨[], .doublePrecision⟩]
  | "json_typeof" => [⟨[.json], .text⟩]
  | "jsonb_typeof" => [⟨[.jsonb], .text⟩]
  | "json_array_length" => [⟨[.json], .int32⟩]
  | "jsonb_array_length" => [⟨[.jsonb], .int32⟩]
  | "jsonb_set" => [⟨[.jsonb,.array .text,.jsonb], .jsonb⟩, ⟨[.jsonb,.array .text,.jsonb,.bool], .jsonb⟩]
  | "make_interval" => makeIntervalCatalog
  | _ => contextFunctionCatalog name

def builtinName : List Name → Option Name
  | [name] => some name
  | ["pg_catalog", name] => some name
  | _ => none

/-- PostgreSQL's exact-match step uses type identity without typmods. An
undecorated string or NULL lacks this identity and cannot supply this rule. -/
def exactBuiltinInputs (args : List ScalarInput) : Option (List ScalarType) :=
  args.mapM fun arg => arg.base.map ScalarType.unmodified

def resolveExactBuiltin (name : Name) (args : List ScalarInput) : Option ExactBuiltin :=
  (exactBuiltinCatalog name).find? fun fact => decide (exactBuiltinInputs args = some fact.inputs)

theorem resolveExactBuiltin_sound {name : Name} {args : List ScalarInput} {fact : ExactBuiltin}
    (selected : resolveExactBuiltin name args = some fact) :
    fact ∈ exactBuiltinCatalog name ∧ exactBuiltinInputs args = some fact.inputs := by
  exact ⟨List.mem_of_find?_eq_some selected, by simpa using List.find?_some selected⟩

/-- A single ordinary candidate at this arity can bind an unknown literal to
TEXT. Known operand OIDs must still match exactly. Matching complete lists
preserves arity even for functions with empty argument lists. -/
def soleTextInputs : List ScalarInput → List ScalarType → Bool
  | [], [] => true
  | .unknown _ :: rest, target :: targets => decide (target = .text) && soleTextInputs rest targets
  | .known type :: rest, target :: targets =>
    decide (type.base.unmodified = target) && soleTextInputs rest targets
  | _, _ => false

/-- Pointwise witnesses for each actual argument and its selected input OID. -/
inductive KnownOrTextInputs : List ScalarInput → List ScalarType → Prop
  | nil : KnownOrTextInputs [] []
  | unknown : KnownOrTextInputs rest targets →
      KnownOrTextInputs (.unknown nullable :: rest) (.text :: targets)
  | known : type.base.unmodified = target → KnownOrTextInputs rest targets →
      KnownOrTextInputs (.known type :: rest) (target :: targets)

theorem soleTextInputs_sound {args : List ScalarInput} {targets : List ScalarType}
    (accepted : soleTextInputs args targets = true) : KnownOrTextInputs args targets := by
  induction args generalizing targets with
  | nil => cases targets <;> simp_all [soleTextInputs, KnownOrTextInputs.nil]
  | cons arg rest ih =>
    cases targets with
    | nil => simp [soleTextInputs] at accepted
    | cons target tail =>
      cases arg with
      | unknown nullable =>
        obtain ⟨rfl, restMatches⟩ := (by simpa [soleTextInputs] using accepted :
          target = .text ∧ soleTextInputs rest tail = true)
        exact .unknown (ih restMatches)
      | known type =>
        obtain ⟨same, restMatches⟩ := (by simpa [soleTextInputs] using accepted :
          type.base.unmodified = target ∧ soleTextInputs rest tail = true)
        exact .known same (ih restMatches)

def resolveSoleTextBuiltin (name : Name) (args : List ScalarInput) : Option ExactBuiltin :=
  (exactBuiltinCatalog name).find? fun fact =>
    fact.soleAtArity && soleTextInputs args fact.inputs

theorem resolveSoleTextBuiltin_sound {name : Name} {args : List ScalarInput} {fact : ExactBuiltin}
    (selected : resolveSoleTextBuiltin name args = some fact) :
    fact ∈ exactBuiltinCatalog name ∧ fact.soleAtArity = true ∧ KnownOrTextInputs args fact.inputs := by
  have info : fact.soleAtArity = true ∧ soleTextInputs args fact.inputs = true := by
    simpa using List.find?_some selected
  exact ⟨List.mem_of_find?_eq_some selected, info.1, soleTextInputs_sound info.2⟩

/-- In the closed stock catalog, TEXT is the preferred string type. A candidate
matching every known OID already has the maximum number of exact positions.
An unknown input then selects the string category and its preferred type at
each remaining position. The signature inventory excludes variadics, defaults
and function names that could instead be interpreted as type coercions. -/
def resolvePreferredTextBuiltin (name : Name) (args : List ScalarInput) : Option ExactBuiltin :=
  (exactBuiltinCatalog name).find? fun fact => soleTextInputs args fact.inputs

theorem resolvePreferredTextBuiltin_sound {name : Name} {args : List ScalarInput} {fact : ExactBuiltin}
    (selected : resolvePreferredTextBuiltin name args = some fact) :
    fact ∈ exactBuiltinCatalog name ∧ KnownOrTextInputs args fact.inputs := by
  have accepted := List.find?_some (p := fun f : ExactBuiltin => soleTextInputs args f.inputs) selected
  exact ⟨List.mem_of_find?_eq_some selected, soleTextInputs_sound accepted⟩

/-- Stock pg_proc 2026, 2096 and 3495. For one-argument termination PostgreSQL
binds the second INT8 timeout to its installed zero default. -/
def backendCallOverload (name : Name) (args : List ScalarInput) : Option FunctionOverload := do
  let inputs ← exactBuiltinInputs args
  match name, inputs with
  | "pg_backend_pid", [] => some ⟨[], .int32⟩
  | "to_regclass", [.text] => some ⟨[.text], .catalogAtom .regclass⟩
  | "pg_terminate_backend", [.int32] | "pg_terminate_backend", [.int32, .int64] =>
      some ⟨inputs, .bool⟩
  | _, _ => none

/-- The dimension functions depend only on an array element OID and, for
the two-argument signatures, a dimension number. -/
private def dimensionOverload (name : Name) : List ScalarInput → Option FunctionOverload
  | [a] => do
    -- Both strict functions accept anyarray. A known array supplies
    -- the element OID even when its dimensions are unknown or empty.
    guard (name == "cardinality" || name == "array_ndims")
    let .array element ← a.base.map ScalarType.unmodified | none
    return ⟨[element.asArray],.int32⟩
  | [a,b] => do
    let .array element ← a.base.map ScalarType.unmodified | none
    let arg ← b.base.map ScalarType.unmodified
    if ["array_length","array_lower","array_upper"].contains name && arg == .int32 then
      return ⟨[element.asArray,.int32],.int32⟩
    none
  | _ => none

/-- The input text of a search query is evaluated by the function. Only
regconfig and regdictionary strings are object references during analysis. -/
private def searchCallCatalog (name : Name) : List FunctionOverload :=
  let config := ScalarType.catalogAtom .regconfig
  let query := ScalarType.catalogAtom .tsquery
  let vector := ScalarType.catalogAtom .tsvector
  match name with
  | "to_tsquery" | "plainto_tsquery" | "phraseto_tsquery" | "websearch_to_tsquery" =>
    [⟨[.text], query⟩, ⟨[config, .text], query⟩]
  | "to_tsvector" => [ScalarType.text, .json, .jsonb].flatMap fun t =>
    [⟨[t],vector⟩, ⟨[config,t],vector⟩]
  | "ts_headline" => [ScalarType.text, .json, .jsonb].flatMap fun t =>
    [⟨[t,query],t⟩, ⟨[config,t,query],t⟩, ⟨[t,query,.text],t⟩, ⟨[config,t,query,.text],t⟩]
  | "ts_lexize" => [⟨[.catalogAtom .regdictionary, .text], .array .text⟩]
  | "array_to_tsvector" => [⟨[.array .text],vector⟩]
  | "tsvector_to_array" => [⟨[vector],.array .text⟩]
  | "strip" => [⟨[vector],vector⟩]
  | "ts_rank" | "ts_rank_cd" =>
    [⟨[vector,query],.real⟩, ⟨[vector,query,.int32],.real⟩,
     ⟨[.array .real,vector,query],.real⟩, ⟨[.array .real,vector,query,.int32],.real⟩]
  | "ts_rewrite" => [⟨[query,.text],query⟩, ⟨[query,query,query],query⟩]
  | "tsquery_phrase" => [⟨[query,query],query⟩, ⟨[query,query,.int32],query⟩]
  | "numnode" => [⟨[query],.int32⟩]
  | "querytree" => [⟨[query],.text⟩]
  | _ => []

def stockRanges : List (CatalogAtom × CatalogAtom) :=
  [(.int4range,.int4multirange),(.int8range,.int8multirange),(.numrange,.nummultirange),
   (.tsrange,.tsmultirange),(.tstzrange,.tstzmultirange),(.daterange,.datemultirange)]

/-- A range constructor coerces the two endpoints but binds the optional
bounds flag as TEXT. The multirange's variadic elements are ranges of one
specific identity. NULL bounds and invalid bound order are evaluation issues. -/
private def rangeCallOverload (name : Name) (args : List ScalarInput) : Option FunctionOverload := do
  if let some (r,m) := stockRanges.find? (fun pair => pair.1.name == name || pair.2.name == name) then
    let range := ScalarType.catalogAtom r
    if name == r.name then
      let t ← range.rangeSubtype?
      return ← resolveOverload [⟨[t,t],range⟩,⟨[t,t,.text],range⟩] args
    guard (args.length ≤ 100 && args.all (fun a => a.base == some range))
    return ⟨List.replicate args.length range, .catalogAtom m⟩
  if let [a,b] := args then
    if name == "hash_range_extended" || name == "hash_multirange_extended" then
      let t ← a.base
      let range ← t.singleRange?
      guard ((name == "hash_range_extended") == (t == range) && acceptsInput b .int64)
      return ⟨[t,.int64],.int64⟩
    guard (a.base == b.base)
    let r ← a.base
    guard r.rangeSubtype?.isSome
    match name with
    | "range_merge" | "range_minus" => return ⟨[r,r], r⟩
    | "range_adjacent" => return ⟨[r,r], .bool⟩
    | _ => none
  let [a] := args | none
  let t ← a.base
  let range ← t.singleRange?
  match name with
  | "lower" | "upper" => return ⟨[t], ← range.rangeSubtype?⟩
  | "isempty" | "lower_inc" | "upper_inc" | "lower_inf" | "upper_inf" => return ⟨[t],.bool⟩
  | "multirange" =>
    guard (t == range)
    let row ← stockRanges.find? fun pair => t == .catalogAtom pair.1
    return ⟨[t], .catalogAtom row.2⟩
  | "range_merge" => guard (t != range); return ⟨[t],range⟩
  | "hash_range" => guard (t == range); return ⟨[t],.int32⟩
  | "hash_multirange" => guard (t != range); return ⟨[t],.int32⟩
  | _ => none

/-- The *_tz variants have the same argument and result OIDs. Only query
returns a set, so it is deliberately absent from the scalar function catalog. -/
def pathFunction? (name : Name) : Option (Bool × ScalarType) :=
  match name with
  | "jsonb_path_query" | "jsonb_path_query_tz" => some (true,.jsonb)
  | "jsonb_path_query_first" | "jsonb_path_query_first_tz"
  | "jsonb_path_query_array" | "jsonb_path_query_array_tz" => some (false,.jsonb)
  | "jsonb_path_exists" | "jsonb_path_exists_tz"
  | "jsonb_path_match" | "jsonb_path_match_tz" => some (false,.bool)
  | _ => none

/-- Bind source order to pg_proc.proargnames. Only vars and silent have
defaults. Preserve targets in source order for the contextual input checks. -/
def pathSignature (name : Name) (returnsSet : Bool) (names : List (Option Name))
    (args : List ScalarInput) : Option FunctionOverload := do
  let (isSet,out) ← pathFunction? name
  guard (isSet == returnsSet && names.length == args.length && args.length ≤ 4)
  let params : List (Name × ScalarType) :=
    [("target",.jsonb), ("path",.catalogAtom .jsonpath), ("vars",.jsonb), ("silent",.bool)]
  let mut seen : List Name := []
  let mut targets := []
  let mut named := false
  for (key,arg) in names.zip args do
    let param ← match key with
      | none => do guard (!named); params[seen.length]?
      | some k => params.find? (fun p => p.1 == k)
    guard (!seen.contains param.1 && acceptsInput arg param.2)
    named := named || key.isSome
    seen := param.1 :: seen
    targets := param.2 :: targets
  guard (seen.contains "target" && seen.contains "path")
  return ⟨targets.reverse,out⟩

/-- parse_ident(str text, strict boolean DEFAULT true) and the JSON path
functions have explicit named input slots. The selected input order is the
written order, including a possible reversal of the two named arguments. -/
def namedScalarSignature (name : Name) (names : List (Option Name)) (inputs : List ScalarInput) :
    Option FunctionOverload := do
  if name != "parse_ident" then return ← pathSignature name false names inputs
  let types : List ScalarType ← match names with
    | [none] | [some "str"] => some [.text]
    | [none,none] | [none,some "strict"] | [some "str",some "strict"] => some [.text,.bool]
    | [some "strict",some "str"] => some [.bool,.text]
    | _ => none
  guard (inputs.length == types.length && (inputs.zip types).all fun p => acceptsInput p.1 p.2)
  return ⟨types,.array .text⟩

/-- PostgreSQL common-type selection is directional and distinct from numeric
operator overload selection. For example INT32/REAL resolves to REAL here. -/
def conditionalBase (args : List ScalarInput) : Option ScalarType := do
  let known := args.filterMap ScalarInput.base
  let candidate ← match known with
    | [] => some .text
    | first :: rest =>
      if !rest.all (fun type => typeCategory type == typeCategory first) then none
      else some (rest.foldl (fun candidate next =>
        if !preferredType candidate && implicitCast candidate next && !implicitCast next candidate
        then next else candidate) first)
  if !args.all (fun arg => acceptsInput arg candidate) then none
  else if args.all (fun arg => arg.base == some candidate) then some candidate
  else some candidate.unmodified

/-- For these names and arities ExactBuiltinCatalog contains *every* pg_proc
candidate, including competing implicit conversions. Selection by type category
over an arbitrary filtered name (e.g. a privilege function) is unsound. The
two-argument polymorphic width_bucket has a separate rule below. -/
private def completeScalarFamily : Name → Bool
  | "hashint2" | "hashint4" | "hashint8" | "hashfloat4" | "hashfloat8"
  | "hashtext" | "hashname" | "hashbpchar" | "hash_numeric"
  | "time_hash" | "timetz_hash" | "timestamp_hash" | "interval_hash" | "uuid_hash" | "jsonb_hash"
  | "hashint2extended" | "hashint4extended" | "hashint8extended"
  | "hashfloat4extended" | "hashfloat8extended" | "hashtextextended" | "hashnameextended"
  | "hashbpcharextended" | "hash_numeric_extended" | "time_hash_extended" | "timetz_hash_extended"
  | "timestamp_hash_extended" | "interval_hash_extended" | "uuid_hash_extended" | "jsonb_hash_extended"
  | "make_timestamptz"
  | "date_trunc" | "lcm" | "width_bucket"
  | "booland_statefunc" | "boolor_statefunc" | "get_bit" | "set_bit"
  | "string_to_array"
  | "jsonb_delete_path" | "jsonb_strip_nulls" | "jsonb_pretty" | "jsonb_object" | "jsonb_exists" => true
  | name => generatedTextFunctions.contains name || generatedCoercionFunctions.contains name

/-- These functions have one base signature and one separately named
seeded variant in the stock catalog. The seed has type bigint. -/
private def catalogHash? : Name → Option (CatalogAtom × Bool)
  | "hashchar" => some (.internalChar,false) | "hashcharextended" => some (.internalChar,true)
  | "hashoidvector" => some (.oidvector,false) | "hashoidvectorextended" => some (.oidvector,true)
  | "hashinet" => some (.inet,false) | "hashinetextended" => some (.inet,true)
  | "hashmacaddr" => some (.macaddr,false) | "hashmacaddrextended" => some (.macaddr,true)
  | "hashmacaddr8" => some (.macaddr8,false) | "hashmacaddr8extended" => some (.macaddr8,true)
  | "pg_lsn_hash" => some (.pgLsn,false) | "pg_lsn_hash_extended" => some (.pgLsn,true)
  | _ => none

private def additionalScalarFamily : Name → Bool
  | "pg_current_xact_id" | "pg_replication_origin_create" | "parse_ident" | "xpath"
  | "array_in" | "anyrange_in"
  | "format_type" | "json_extract_path" | "json_extract_path_text"
  | "jsonb_extract_path" | "jsonb_extract_path_text" | "jsonb_delete" => true
  | "width_bucket" | "hashoid" | "hashoidextended" | "hash_array" | "hash_array_extended"
  | "array_fill" | "array_dims" | "array_to_json" | "array_shuffle" | "array_sample" | "trim_array"
  | "array_cat" | "array_replace" | "jsonb_insert" | "jsonb_set_lax"
  | "to_json" | "to_jsonb" | "row_to_json" | "json_populate_record" | "jsonb_populate_record"
  | "array_position" | "array_positions" | "array_remove" | "ts_rewrite" | "tsquery_phrase" | "tsquery"
  | "timestamptz" | "date" | "pg_lsn" | "range_adjacent" | "range_minus"
  | "json_build_object" | "jsonb_build_object" | "pg_read_file" | "pg_read_binary_file"
  | "loread" | "lowrite" | "lo_open" | "lo_truncate" | "has_column_privilege"
  | "pg_has_role" | "pg_get_viewdef" | "pg_partition_root" | "nextval" | "currval" | "setval" => true
  | _ => false

/-- Targets whose exact PostgreSQL argument and result identities must survive
the expanded checker's reduced scalar domain. -/
def stockScalarTarget (name : Name) : Bool :=
  completeScalarFamily name || additionalScalarFamily name || (catalogHash? name).isSome

/-- pg_cast's integral-to-OID edges are not general numeric promotions.
Restrict this rule to concrete integer/OID sources. In particular an unknown
string may instead choose a competing TEXT overload. -/
private def oidInput (a : ScalarInput) : Bool :=
  a.base.any fun t => t matches .smallInt | .int32 | .int64 | .catalogAtom .oid

/-- A known polymorphic array contributes its element type to common-type
selection in argument order. With no known inputs PostgreSQL chooses TEXT
as the element. The selected unmodified array OID is also the input target for
unknown array literals, including cases with an untyped NULL. -/
private def compatibleElement (array value : ScalarInput) (arrayFirst : Bool) :
    Option ScalarType := do
  let element ← match array.base.map ScalarType.unmodified with
    | none => some (ScalarInput.unknown array.nullable)
    | some (.array t) => some (.known ⟨t,false⟩)
    | _ => none
  let common ← conditionalBase (if arrayFirst then [element,value] else [value,element])
  guard (arrayPredicateElementTypes.contains common.unmodified || common == .catalogAtom .anonymousRecord)
  return common.unmodified

/-- An anycompatiblearray position contributes its element, never the array
itself, to common-type selection. Unknown arrays are coerced only after the
element OID has been selected. The all-unknown case defaults to text. -/
private def compatibleArrayInput (a : ScalarInput) : Option ScalarInput :=
  match a.base.map ScalarType.unmodified with
  | none => some (.unknown a.nullable)
  | some (.array t) => some (.known ⟨t,a.nullable⟩)
  | _ => none

/-- PostgreSQL 16 pg_proc 383 and 3168. The two named functions do not
select append or prepend like the overloaded concatenation operator.
Dimensions and equality support in array_replace are execution checks. -/
def arrayTransformOverload (name : Name) (args : List ScalarInput) : Option FunctionOverload := do
  match name, args with
  | "array_cat", [left,right] =>
    let elem ← conditionalBase [← compatibleArrayInput left, ← compatibleArrayInput right]
    let array := elem.unmodified.asArray
    return ⟨[array,array],array⟩
  | "array_replace", [array,old,new] =>
    let elem := (← conditionalBase [← compatibleArrayInput array,old,new]).unmodified
    guard (!elem.isArray)
    return ⟨[elem.asArray,elem,elem],elem.asArray⟩
  | _, _ => none

/-- Unlike the || operator, the named append and prepend functions
determine which input supplies the element and which supplies the array.
Keep that declaration order for common-type selection. In particular,
varchar and text coerce both ways, so their order affects the result OID. -/
def arrayCallOverload (name : Name) (args : List ScalarInput) : Option FunctionOverload := do
  match name, args with
  | "array_append", [array,value] =>
    let elem := (← conditionalBase [← compatibleArrayInput array,value]).unmodified
    guard (!elem.isArray)
    return ⟨[elem.asArray,elem],elem.asArray⟩
  | "array_prepend", [value,array] =>
    let elem := (← conditionalBase [value,← compatibleArrayInput array]).unmodified
    guard (!elem.isArray)
    return ⟨[elem,elem.asArray],elem.asArray⟩
  | _, _ => dimensionOverload name args

private def stockArrayCall (name : Name) (args : List ScalarInput) : Option FunctionOverload := do
  match name, args with
  | "array_cat", _ | "array_replace", _ => arrayTransformOverload name args
  | "width_bucket", [value,array] =>
    let elem ← compatibleElement array value false
    return ⟨[elem,elem.asArray],.int32⟩
  | "array_position", array :: value :: rest =>
    guard (rest.length ≤ 1 && rest.all (fun a => acceptsInput a .int32))
    let elem ← compatibleElement array value true
    return ⟨[elem.asArray,elem] ++ rest.map (fun _ => .int32),.int32⟩
  | "array_positions", [array,value] | "array_remove", [array,value] =>
    let elem ← compatibleElement array value true
    return ⟨[elem.asArray,elem], if name == "array_positions" then .array .int32 else elem.asArray⟩
  | _, _ =>
    let first :: rest := args | none
    let .array elem ← first.base.map ScalarType.unmodified | none
    let array := elem.asArray
    match name, rest with
    | "array_dims", [] => return ⟨[array],.text⟩
    | "array_shuffle", [] => return ⟨[array],array⟩
    | "array_to_json", [] => return ⟨[array],.json⟩
    | "array_to_json", [pretty] =>
      guard (acceptsInput pretty .bool)
      return ⟨[array,.bool],.json⟩
    | "array_sample", [count] | "trim_array", [count] =>
      guard (acceptsInput count .int32)
      return ⟨[array,.int32],array⟩
    | "hash_array", [] => return ⟨[array],.int32⟩
    | "hash_array_extended", [seed] =>
      guard (acceptsInput seed .int64)
      return ⟨[array,.int64],.int64⟩
    | _, _ => none

/-- The document and result types of the stock functions whose final
parameter is VARIADIC text[]. The four extraction signatures have no
fixed-arity alternatives. -/
def jsonKeyTypes : Name → Option (ScalarType × ScalarType)
  | "json_extract_path" => some (.json,.json)
  | "json_extract_path_text" => some (.json,.text)
  | "jsonb_extract_path" | "jsonb_delete" => some (.jsonb,.jsonb)
  | "jsonb_extract_path_text" => some (.jsonb,.text)
  | _ => none

/-- Ordinary calls expand the text[] parameter to one or more text keys.
Explicit VARIADIC suppresses expansion. PostgreSQL still considers both
fixed jsonb_delete overloads (3302 and 3303). For one ordinary key the
fixed text signature takes precedence over the identical expanded one.
Unknown keys therefore select text, even if they look like array literals. -/
def jsonKeyOverload (name : Name) (packed : Bool) (args : List ScalarInput) :
    Option FunctionOverload := do
  let (doc,result) ← jsonKeyTypes name
  guard (2 ≤ args.length && args.length ≤ 100)
  let keys := if packed then [ScalarType.array .text] else List.replicate (args.length - 1) .text
  let path : FunctionOverload := ⟨doc :: keys,result⟩
  let fixed : List FunctionOverload := [⟨[.jsonb,.text],.jsonb⟩, ⟨[.jsonb,.int32],.jsonb⟩]
  let candidates := if name != "jsonb_delete" then [path]
    else if packed then path :: fixed
    else if args.length == 2 then fixed else [path]
  resolveOverload candidates args

/-- Only bind a type-name call at a witnessed signature or via a known
function-style cast. For regclass the TEXT-to-regclass cast is evaluated at
run time, whereas resolving an unknown relation literal needs a catalog. -/
private def stockFixedCall (name : Name) (args : List ScalarInput) : Option FunctionOverload := do
  let oid := ScalarType.catalogAtom .oid
  let relation := ScalarType.catalogAtom .regclass
  match name, args with
  | "jsonb_insert", _ | "jsonb_set_lax", _ =>
    -- Both accept a defaulted boolean. Only set_lax permits a fifth
    -- argument. Literal conversion uses exactly the supplied prefix.
    let types := [ScalarType.jsonb,.array .text,.jsonb,.bool,.text]
    guard (3 ≤ args.length && args.length ≤ (if name == "jsonb_insert" then 4 else 5))
    resolveOverload [⟨types.take args.length,.jsonb⟩] args
  | "pg_current_xact_id", [] => return ⟨[],.catalogAtom .xid8⟩
  | "pg_replication_origin_create", [_] => resolveOverload [⟨[.text],oid⟩] args
  | "parse_ident", _ => namedScalarSignature name (args.map (fun _ => none)) args
  | "xpath", _ =>
    resolveOverload [⟨[.text,.catalogAtom .xml],.array (.catalogAtom .xml)⟩,
      ⟨[.text,.catalogAtom .xml,.array .text],.array (.catalogAtom .xml)⟩] args
  | "array_in", [.unknown _,typ,modifier] | "anyrange_in", [.unknown _,typ,modifier] =>
    -- Only an untyped constant can enter this cstring premise. Its contents
    -- are interpreted by the called input function at execution.
    guard ((oidInput typ || typ.base == some (.catalogAtom .regtype)) && acceptsInput modifier .int32)
    return ⟨[.text,oid,.int32],.catalogAtom (if name == "array_in" then .anyarray else .anyrange)⟩
  | "format_type", [a,b] =>
    guard ((oidInput a || a.base == some (.catalogAtom .regtype)) && acceptsInput b .int32)
    return ⟨[oid,.int32],.text⟩
  | "json_extract_path", _ | "json_extract_path_text", _
  | "jsonb_extract_path", _ | "jsonb_extract_path_text", _ | "jsonb_delete", _ =>
    jsonKeyOverload name false args
  | "tsquery", [.unknown _] => return ⟨[.catalogAtom .tsquery], .catalogAtom .tsquery⟩
  | "pg_lsn", [.known t] =>
    guard (implicitCast t.base (.numeric []))
    return ⟨[.numeric []],.catalogAtom .pgLsn⟩
  | "date", [.known t] =>
    guard (t.base matches .timestamp _ | .timestampTZ _)
    return ⟨[t.base.unmodified],.date⟩
  | "timestamptz", [a,b] =>
    guard (a.base == some .date)
    resolveOverload [⟨[.date,.time []],.timestampTZ []⟩,⟨[.date,.timeTZ []],.timestampTZ []⟩] [a,b]
  | "hashoid", [a] => guard (oidInput a); return ⟨[oid],.int32⟩
  | "hashoidextended", [a,b] =>
    guard (oidInput a && acceptsInput b .int64)
    return ⟨[oid,.int64],.int64⟩
  | "pg_read_file", _ | "pg_read_binary_file", _ =>
    let result := if name == "pg_read_file" then ScalarType.text else .bytea
    resolveOverload [⟨[.text],result⟩,⟨[.text,.bool],result⟩,⟨[.text,.int64,.int64],result⟩,
      ⟨[.text,.int64,.int64,.bool],result⟩] args
  | "lo_open", [a,b] =>
    guard (oidInput a && acceptsInput b .int32)
    return ⟨[oid,.int32],.int32⟩
  | "loread", _ => resolveOverload [⟨[.int32,.int32],.bytea⟩] args
  | "lowrite", _ => resolveOverload [⟨[.int32,.bytea],.int32⟩] args
  | "lo_truncate", _ => resolveOverload [⟨[.int32,.int32],.int32⟩] args
  | "has_column_privilege", [table,col,mode] =>
    guard (oidInput table && acceptsInput mode .text)
    let chosen ← resolveOverload [⟨[.text],.bool⟩,⟨[.smallInt],.bool⟩] [col]
    return ⟨oid :: (chosen.inputs ++ [.text]),.bool⟩
  | "pg_has_role", [a,b,c] =>
    guard (a.base.isNone && b.base.isNone && acceptsInput c .text)
    return ⟨[.name,.name,.text],.bool⟩
  | "pg_get_viewdef", [a] => guard (oidInput a); return ⟨[oid],.text⟩
  | "pg_partition_root", [a] => guard (oidInput a); return ⟨[relation],relation⟩
  | "nextval", [a] | "currval", [a] =>
    guard (a.base == some .text || a.base == some relation)
    return ⟨[relation],.int64⟩
  | "setval", a :: rest =>
    guard (a.base == some .text || a.base == some relation)
    let chosen ← resolveOverload [⟨[.int64],.int64⟩,⟨[.int64,.bool],.int64⟩] rest
    return ⟨relation :: chosen.inputs,.int64⟩
  | _, _ => none

/-- The first argument fixes anyelement to RECORD. The JSON overload
has an optional legacy boolean argument. The JSONB overload does not.
Row expansion and field conversions occur only at execution. -/
def populateRecordSignature (name : Name) (args : List ScalarInput) : Option FunctionOverload := do
  let binary := ["jsonb_populate_record","jsonb_populate_recordset"].contains name
  guard (binary || ["json_populate_record","json_populate_recordset"].contains name)
  let first :: doc :: rest := args | none
  let recTy := ScalarType.catalogAtom .anonymousRecord
  let jsonTy := if binary then ScalarType.jsonb else .json
  guard (first.base == some recTy && acceptsInput doc jsonTy)
  guard (rest.isEmpty || (!binary && rest.length == 1 && rest.all (fun a => acceptsInput a .bool)))
  return ⟨[recTy,jsonTy] ++ rest.map (fun _ => .bool),recTy⟩

private def specializedCall (name : Name) (args : List ScalarInput) : Option FunctionOverload := do
  match name, args with
  | "to_json", [.known t] | "to_jsonb", [.known t] =>
    -- anyelement also binds a whole array. An unknown argument cannot
    -- supply the type needed by the JSON conversion function.
    guard (t.base != .catalogAtom .anyarray && t.base != .catalogAtom .anyrange)
    return ⟨[t.base],if name == "to_json" then .json else .jsonb⟩
  | "row_to_json", first :: rest =>
    guard (first.base == some (.catalogAtom .anonymousRecord))
    guard (rest.length ≤ 1 && rest.all (fun a => acceptsInput a .bool))
    return ⟨.catalogAtom .anonymousRecord :: rest.map (fun _ => .bool),.json⟩
  | "json_populate_record", _ | "jsonb_populate_record", _ => populateRecordSignature name args
  | "ts_headline", [.unknown _, .unknown _, .unknown _] => none
  | "array_to_string", .known ⟨.array elem,_⟩ :: rest =>
    guard ((rest.length == 1 || rest.length == 2) && rest.all (fun a => acceptsInput a .text))
    return ⟨elem.unmodified.asArray :: List.replicate rest.length .text,.text⟩
  | "length", [.known ⟨.catalogAtom .tsvector,_⟩] =>
    return ⟨[.catalogAtom .tsvector],.int32⟩
  | "length", [.known ⟨.catalogAtom kind,_⟩] =>
    guard (kind == .path || kind == .lseg)
    return ⟨[.catalogAtom kind],.doublePrecision⟩
  | "on_ppath", [.known ⟨.catalogAtom .point,_⟩,.known ⟨.catalogAtom .path,_⟩] =>
    return ⟨[.catalogAtom .point,.catalogAtom .path],.bool⟩
  | "polygon", [.known ⟨.int32,_⟩,.known ⟨.catalogAtom .circle,_⟩] =>
    return ⟨[.int32,.catalogAtom .circle],.catalogAtom .polygon⟩
  | "pg_sleep", [.known t] =>
    guard (implicitCast t.base .doublePrecision)
    return ⟨[.doublePrecision],.catalogAtom .voidResult⟩
  | "quote_nullable", [.known ⟨.varchar _,_⟩]
  | "quote_nullable", [.known ⟨.char _,_⟩]
  | "quote_nullable", [.known ⟨.name,_⟩] =>
    return ⟨[.text],.text⟩
  | "quote_nullable", [.known t] =>
    guard (!t.base.isString)
    return ⟨[t.base.unmodified],.text⟩
  | "array_fill", .known t :: dims =>
    guard (!t.base.isArray && (dims.length == 1 || dims.length == 2) &&
      dims.all (fun d => acceptsInput d (.array .int32)))
    return ⟨t.base.unmodified :: List.replicate dims.length (.array .int32),t.base.unmodified.asArray⟩
  | _, _ =>
    if let some (atom,seeded) := catalogHash? name then
      let inputs := [ScalarType.catalogAtom atom] ++ if seeded then [.int64] else []
      return ← resolveOverload [⟨inputs, if seeded then .int64 else .int32⟩] args
    if additionalScalarFamily name then
      if let some hit := stockFixedCall name args then return hit
      if let some hit := stockArrayCall name args then return hit
    if let some hit := rangeCallOverload name args then return hit
    if (pathFunction? name).isSome then return ← pathSignature name false (args.map fun _ => none) args
    resolveOverload (searchCallCatalog name) args

def generatedOverloads (name : Name) : List FunctionOverload :=
  (exactBuiltinCatalog name).map fun f => ⟨f.inputs,f.output⟩

/-- Restrict implicit selection to concrete inputs in the generated catalog's
type universe. Internal types can have additional implicit edges. Unknown
positions need category resolution against potentially omitted candidates. -/
def generatedInput (arg : ScalarInput) : Bool :=
  arg.base.any fun t => !(t.arrayElement matches .catalogAtom _)

/-- For known inputs ranking ends after the exact and preferred steps.
The catalog test checks all reachable vectors against unfiltered pg_proc,
including polymorphic competitors. An empty list gives no negative evidence. -/
def rankedBuiltins (name : Name) (args : List ScalarInput) : List FunctionOverload :=
  if args.all generatedInput then rankedOverloads (generatedOverloads name) args else []

theorem rankedBuiltins_sound {name : Name} {args : List ScalarInput} {candidate : FunctionOverload}
    (selected : candidate ∈ rankedBuiltins name args) :
    args.all generatedInput = true ∧ candidate.accepts args = true ∧
      ∃ fact ∈ exactBuiltinCatalog name, candidate = ⟨fact.inputs, fact.output⟩ := by
  unfold rankedBuiltins at selected
  split at selected
  · rename_i known
    simp only [rankedOverloads, keepBest, List.mem_filter] at selected
    obtain ⟨⟨⟨member, accepts⟩, _⟩, _⟩ := selected
    obtain ⟨fact, entry, eq⟩ := List.mem_map.mp member
    exact ⟨known, accepts, fact, entry, eq.symm⟩
  · simp at selected

/-- A bare NULL can take the declared type without running an input
function. The arity witness counts even the unrepresented competitors.
Keep non-NULL literals on their existing conversion paths. -/
def resolveNullableBuiltin (name : Name) (args : List ScalarInput) : Option ExactBuiltin :=
  (exactBuiltinCatalog name).find? fun fact =>
    fact.soleAtArity && args.contains (.unknown true) &&
      args.all (fun a => generatedInput a || a == .unknown true) &&
      FunctionOverload.accepts args ⟨fact.inputs, fact.output⟩

theorem resolveNullableBuiltin_sound {name : Name} {args : List ScalarInput} {fact : ExactBuiltin}
    (selected : resolveNullableBuiltin name args = some fact) :
    fact ∈ exactBuiltinCatalog name ∧ fact.soleAtArity = true ∧
      args.all (fun a => generatedInput a || a == .unknown true) = true ∧
      FunctionOverload.accepts args ⟨fact.inputs, fact.output⟩ = true := by
  have accepted := List.find?_some (p := fun f : ExactBuiltin =>
    f.soleAtArity && args.contains (.unknown true) &&
      args.all (fun a => generatedInput a || a == .unknown true) &&
      FunctionOverload.accepts args ⟨f.inputs, f.output⟩) selected
  simp only [Bool.and_eq_true] at accepted
  exact ⟨List.mem_of_find?_eq_some selected, accepted.1.1.1, accepted.1.2, accepted.2⟩

/-- The competition for a bare NULL includes OID and XID overloads that
are absent from the result catalog. OID is a preferred numeric type.
Bit strings have their own category with VARBIT preferred. -/
private def catalogCategory (t : ScalarType) : Nat :=
  match t with
  | .catalogAtom .oid => 0
  | .bit _ | .varbit _ => 7
  | .catalogAtom .lseg | .catalogAtom .path => 8
  | _ => typeCategory t

private def catalogPreferred (t : ScalarType) : Bool :=
  preferredType t || (t matches .catalogAtom .oid | .varbit _)

/-- Implicit edges for ranking, including the wider comparison inputs.
PostgreSQL lifts an element coercion to its two array types. -/
private def catalogCast : ScalarType → ScalarType → Bool
  | .array a, .array b => catalogCast a b
  | source, target =>
    implicitCast source target ||
      (target == .catalogAtom .oid && [ScalarType.smallInt,.int32,.int64].contains source) ||
      (source == .catalogAtom .macaddr && target == .catalogAtom .macaddr8) ||
      (source == .catalogAtom .macaddr8 && target == .catalogAtom .macaddr)

/-- All unknown positions see the same shortlist. A conflict in any
position or an empty intersection keeps the original shortlist for
the common-known-type test (func_select_candidate in parse_func.c).
Visible routines share this rule without assigning result types to
comparison-only candidates. -/
def narrowCatalogNulls {α : Type} (inputs : α → List ScalarType)
    (args : List ScalarInput) (choices : List α) : List α :=
  let fits := fun (index : Nat) (target : ScalarType) =>
    let slot := choices.filterMap fun c => (inputs c)[index]?
    let category := catalogCategory target
    let possible := if slot.any ScalarType.isString then target.isString
      else slot.all (fun t => catalogCategory t == category)
    possible && (catalogPreferred target ||
      !slot.any (fun t => catalogCategory t == category && catalogPreferred t))
  let kept := choices.filter fun c => (args.zip (inputs c)).zipIdx.all fun ((a,t),i) =>
    a.base.isSome || fits i t
  let remaining := if kept.isEmpty then choices else kept
  if remaining.length ≤ 1 then remaining else
  match args.filterMap ScalarInput.base with
  | [] => remaining
  | first :: rest =>
    let inferred := remaining.filter fun c => (inputs c).all (catalogCast first)
    if rest.all (fun t => t.unmodified == first.unmodified) && inferred.length == 1
    then inferred else remaining

theorem narrowCatalogNulls_subset {α : Type} (inputs : α → List ScalarType)
    (args : List ScalarInput) (choices : List α) :
    narrowCatalogNulls inputs args choices ⊆ choices := by
  unfold narrowCatalogNulls
  dsimp only
  have filtered {xs : List α} {p : α → Bool} (h : xs ⊆ choices) :
      xs.filter p ⊆ choices := fun _ hc => h (List.mem_filter.mp hc).1
  repeat' first | exact List.Subset.refl _ | apply filtered | split

/-- Additional signatures are admitted only when the catalog generator
has closed this arity and at least one argument is bare NULL. -/
def catalogCallFacts (name : Name) (args : List ScalarInput) : List ExactBuiltin :=
  if args.contains (.unknown true) then
    exactBuiltinCatalog name ++ (nullableBuiltinCompetitors name args.length).getD []
  else exactBuiltinCatalog name

def acceptsCatalogInputs (args : List ScalarInput) (inputs : List ScalarType) : Bool :=
  inputs.length == args.length &&
    (args.zip inputs).all (fun (a,t) => a.base.all (catalogCast · t))

def FunctionOverload.acceptsCatalog (args : List ScalarInput) (c : FunctionOverload) : Bool :=
  acceptsCatalogInputs args c.inputs

/-- Rank the entire compatible set together. A better exact score always
takes precedence over a preferred-type match. Only a tie at both steps
can require inference from unknown positions. -/
def rankCatalogBy {α : Type} (inputs : α → List ScalarType) (args : List ScalarInput)
    (candidates : List α) : List α :=
  let compatible := candidates.filter fun c => acceptsCatalogInputs args (inputs c)
  let exact := keepBest (fun c => exactScore args (inputs c)) compatible
  let best := keepBest (fun c => preferredScore catalogCategory catalogPreferred args (inputs c)) exact
  if args.any (·.base.isNone) then narrowCatalogNulls inputs args best else best

theorem rankCatalogBy_sound {α : Type} {inputs : α → List ScalarType} {args : List ScalarInput}
    {candidates : List α} {c : α} (selected : c ∈ rankCatalogBy inputs args candidates) :
    c ∈ candidates ∧ acceptsCatalogInputs args (inputs c) = true := by
  unfold rankCatalogBy at selected
  dsimp only at selected
  split at selected
  · have h := narrowCatalogNulls_subset _ _ _ selected
    exact List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp h).1).1
  · exact List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp selected).1).1

/-- Never infer ambiguity from an incomplete arity. Non-NULL literals
have a separate input conversion contract. -/
def rankedCatalogCalls (name : Name) (args : List ScalarInput) : List FunctionOverload := Id.run do
  unless args.contains (.unknown true) do return rankedBuiltins name args
  unless args.all (fun a => generatedInput a || a == .unknown true) do return []
  let some extras := nullableBuiltinCompetitors name args.length | return []
  let candidates := generatedOverloads name ++ extras.map (fun f => ⟨f.inputs,f.output⟩)
  return rankCatalogBy FunctionOverload.inputs args candidates

def resolveRankedBuiltin (name : Name) (args : List ScalarInput) : Option FunctionOverload :=
  match rankedCatalogCalls name args with
  | [winner] =>
    ((catalogCallFacts name args).map fun f => FunctionOverload.mk f.inputs f.output).find?
      fun f => decide (f = winner) && f.acceptsCatalog args
  | _ => none

theorem resolveRankedBuiltin_sound {name : Name} {args : List ScalarInput} {winner : FunctionOverload}
    (selected : resolveRankedBuiltin name args = some winner) :
    rankedCatalogCalls name args = [winner] ∧ winner.acceptsCatalog args = true ∧
      ∃ fact ∈ catalogCallFacts name args, winner = ⟨fact.inputs, fact.output⟩ := by
  unfold resolveRankedBuiltin at selected
  split at selected <;> try contradiction
  rename_i w ranked
  have accepted := List.find?_some selected
  simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨fact, entry, eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some selected)
  exact ⟨accepted.1.symm ▸ ranked, accepted.2, fact, entry, eq.symm⟩

def generatedCallOverload (name : Name) (args : List ScalarInput) : Option FunctionOverload :=
  let selected := (resolveExactBuiltin name args).orElse fun _ =>
    (resolvePreferredTextBuiltin name args).orElse fun _ => resolveNullableBuiltin name args
  if let some fact := selected then some ⟨fact.inputs, fact.output⟩
  else resolveRankedBuiltin name args

def scalarCallOverload (name : Name) (args : List ScalarInput) : Option FunctionOverload :=
  if let some hit := specializedCall name args then some hit
  else if ["array_append","array_prepend","cardinality","array_ndims","array_length","array_lower","array_upper"].contains name then
    arrayCallOverload name args
  else if ["pg_backend_pid", "pg_terminate_backend", "to_regclass"].contains name then backendCallOverload name args
  else if (exactBuiltinCatalog name).isEmpty then resolveOverload (functionCatalog name) args
  else (generatedCallOverload name args).orElse fun _ =>
    if completeScalarFamily name && !(rankedCatalogCalls name args matches _ :: _ :: _) then
      resolveOverload (generatedOverloads name) args
    else none

def knownFunction (name : List Name) : Bool :=
  (builtinName name).any fun callee =>
    functionNames.contains callee || !(exactBuiltinCatalog callee).isEmpty ||
    ["array_append", "cardinality", "array_ndims", "array_length", "array_lower", "array_upper", "jsonb_build_object", "json_build_object", "pg_backend_pid", "pg_terminate_backend", "to_regclass"].contains callee

def callSignature (name : List Name) (args : List ScalarInput) : Option ExactType := do
  let name ← builtinName name
  if name == "format" then
    let first :: _ := args | none
    guard (args.length ≤ 100 && acceptsInput first .text)
    return ⟨.text,first.nullable⟩
  else if name == "pg_typeof" then
    guard (args.length == 1)
    return ⟨.catalogAtom .regtype,false⟩
  else if name == "json_build_array" || name == "jsonb_build_array" then
    guard (args.length ≤ 100)
    return ⟨if name == "json_build_array" then .json else .jsonb,false⟩
  else if name == "jsonb_build_object" || name == "json_build_object" then
    -- The variadic ANY signature accepts odd arity during analysis. Key
    -- pairing and allowable key values are checked only by execution.
    if args.length ≤ 100 then
      some ⟨if name == "jsonb_build_object" then .jsonb else .json, false⟩
    else none
  else if name == "concat" then
    if args.isEmpty then none else some ⟨.text, false⟩
  else if name == "concat_ws" then
    match args with
    | separator :: _ :: _ =>
      if acceptsInput separator .text then some ⟨.text, separator.nullable⟩ else none
    | _ => none
  else if name == "num_nulls" || name == "num_nonnulls" then
    if args.isEmpty then none else some ⟨.int32, false⟩
  else
    let overload ← scalarCallOverload name args
    some ⟨overload.output, if name == "array_append" || name == "array_prepend" then false
      else if stockScalarTarget name || (pathFunction? name).isSome || (overload.inputs.head? >>= ScalarType.singleRange?).isSome ||
          ["ts_lexize","array_fill","array_to_string","pg_sleep"].contains name || !(exactBuiltinCatalog name).isEmpty || name == "to_regclass" || ["cardinality","array_ndims","array_length","array_lower","array_upper"].contains name then true
      else if name == "substring" then substringNullable overload args
      else name == "current_schema" || name == "system_user" || args.any ScalarInput.nullable⟩

/-- PostgreSQL's non-strict array concatenation families are separate from
the scalar concatenation declarations and their strict NULL behavior. -/
inductive ArrayConcatOperator where
  | cat | append | prepend
  deriving Repr, BEq, DecidableEq

def arrayConcatOperators : List ArrayConcatOperator := [.cat, .append, .prepend]

def ArrayConcatOperator.catalogInputs : ArrayConcatOperator → List String
  | .cat => ["anycompatiblearray", "anycompatiblearray"]
  | .append => ["anycompatiblearray", "anycompatible"]
  | .prepend => ["anycompatible", "anycompatiblearray"]

def ArrayConcatOperator.catalogOutput (_ : ArrayConcatOperator) : String := "anycompatiblearray"

def ArrayConcatOperator.functionName : ArrayConcatOperator → String
  | .cat => "array_cat" | .append => "array_append" | .prepend => "array_prepend"

/-- Concatenating two NULL arrays returns NULL; either non-NULL array suffices.
Append/prepend replace a NULL array with an empty array and insert even a NULL
element, so successful results are always non-NULL arrays. -/
def ArrayConcatOperator.nullable (operator : ArrayConcatOperator) (left right : Bool) : Bool :=
  match operator with | .cat => left && right | .append | .prepend => false

structure ArrayConcatSignature where
  operator : ArrayConcatOperator
  inputs : List ScalarType
  output : ScalarType
  deriving Repr, BEq, DecidableEq

/-- Exact instantiations of the three anycompatible-array declarations.
A single unknown operand next to an array receives the array type, selecting
array_cat. Known scalar/array operands instead select append or prepend.
Common-type selection is directional over scalar element types; result and
declared argument typmods are erased even when both input modifiers agree.
No equality/comparison operation is required, including for JSON elements.
Array dimensions, extents and bounds remain value-dependent obligations. -/
def arrayConcatSignature (left right : ScalarInput) : Option ArrayConcatSignature := do
  match left.base.map ScalarType.unmodified, right.base.map ScalarType.unmodified with
  | some (.array a), none
  | none, some (.array a) =>
      some ⟨.cat, [a.asArray, a.asArray], a.asArray⟩
  | some (.array a), some (.array b) =>
      let common ← conditionalBase [.known ⟨a, false⟩, .known ⟨b, false⟩]
      let array := common.unmodified.asArray
      some ⟨.cat, [array, array], array⟩
  | some (.array a), some b =>
      let common ← conditionalBase [.known ⟨a, false⟩, .known ⟨b, false⟩]
      let element := common.unmodified
      some ⟨.append, [element.asArray, element], element.asArray⟩
  | some a, some (.array b) =>
      let common ← conditionalBase [.known ⟨a, false⟩, .known ⟨b, false⟩]
      let element := common.unmodified
      some ⟨.prepend, [element, element.asArray], element.asArray⟩
  | _, _ => none

/-- An inferred array constructor uses PostgreSQL common-type selection and
retains common element modifiers. NULL elements do not make the array NULL. -/
def arraySignature (args : List ScalarInput) : Option ExactType := do
  if args.isEmpty then none
  else
    let base ← conditionalBase args
    guard (base != .catalogAtom .nodeTree)
    some ⟨base.asArray, false⟩

/-- A direct cast supplies its full concrete array target to constructor
children. Once any child is array-valued, all children are explicitly coerced
to the array type; otherwise they are coerced to its scalar element type.
Shape compatibility and element-input conversion are runtime obligations. -/
def arrayCastSignature (target : ScalarType) (args : List ScalarInput) : Bool :=
  let multi := args.any (fun input => input.base.any ScalarType.isArray)
  let elementTarget := if multi then target else target.arrayElement
  target.isArray && args.all (fun input => match input with
    | .unknown nullable => nullable || !target.arrayElement.isBitString
    | .known type => explicitCastAllowed type.base elementTarget)

def coalesceSignature (args : List ScalarInput) : Option ExactType := do
  if args.isEmpty then none
  else some ⟨← conditionalBase args, args.all ScalarInput.nullable⟩

def extremumSignature (args : List ScalarInput) : Option ExactType := do
  let result ← coalesceSignature args
  if result.base.orderable then some result else none

def equalityCatalog : List FunctionOverload :=
  let integers : List ScalarType := [.smallInt, .int32, .int64]
  let floating : List ScalarType := [.real, .doublePrecision]
  let dates : List ScalarType := [.date, .timestamp [], .timestampTZ []]
  (integers.flatMap fun a => integers.map fun b => ⟨[a, b], .bool⟩) ++
  (floating.flatMap fun a => floating.map fun b => ⟨[a, b], .bool⟩) ++
  (dates.flatMap fun a => dates.map fun b => ⟨[a, b], .bool⟩) ++
  ([.numeric [], .text, .char [], .bool, .time [], .timeTZ [], .interval [],
    .uuid, .jsonb, .bytea, .bit [], .varbit []].map fun type => ⟨[type, type], .bool⟩) ++
  [⟨[.name, .name], .bool⟩, ⟨[.name, .text], .bool⟩, ⟨[.text, .name], .bool⟩]

/-- Binary operators first try an exact signature, assuming one unknown
operand has its known partner's type, before ordinary overload resolution. -/
def equalityOverload (left right : ScalarInput) : Option FunctionOverload :=
  let catalogType (input : ScalarInput) := input.base.bind fun
    | .catalogAtom id => some id | _ => none
  let selectedAtom := (catalogType left).orElse fun _ => catalogType right
  if let some id := selectedAtom then
    let matchesAtom := fun (input : ScalarInput) => input.base.all (· == .catalogAtom id)
    if (id == .regtype && [left,right].all (fun a => a.base == some (.catalogAtom .regtype) || oidInput a)) ||
        (id == .oid && [left, right].all (fun a => a.base.isNone || oidInput a)) ||
        ([CatalogAtom.oid, .regclass].contains id &&
          [left,right].all (fun a => (catalogType a).any fun t => t == .oid || t == .regclass)) then
      some ⟨[.catalogAtom .oid, .catalogAtom .oid], .bool⟩
    else if (id == .anonymousRecord && [left,right].all (fun a =>
        a.base == some (.catalogAtom .anonymousRecord) || a == .unknown true)) then
      some ⟨[.catalogAtom .anonymousRecord,.catalogAtom .anonymousRecord],.bool⟩
    else if ((id.stockInput && (ScalarType.catalogAtom id).orderable &&
          (id != .regtype || (left.base.isSome && right.base.isSome))) ||
        (ScalarType.catalogAtom id).singleRange?.isSome ||
        (id == .tid && left.base.isSome && right.base.isSome)) &&
        matchesAtom left && matchesAtom right then
      some ⟨[.catalogAtom id, .catalogAtom id], .bool⟩
    else if id == .internalChar &&
        ((left.base == some .text && catalogType right == some id) ||
         (right.base == some .text && catalogType left == some id)) then
      some ⟨[.text, .text], .bool⟩
    else none
  else
    let arrayType := match left.base, right.base with
      | some (.array a), some (.array b) =>
          if a.unmodified == b.unmodified && a.orderable && b.orderable then some a.unmodified.asArray else none
      | some (.array a), none | none, some (.array a) =>
          if a.orderable then some a.unmodified.asArray else none
      | _, _ => none
    if left.base.any ScalarType.isArray || right.base.any ScalarType.isArray then
      arrayType.map fun type => ⟨[type, type], .bool⟩
    else
      let assumed := match left.base, right.base with
        | none, some type | some type, none => some type.unmodified
        | _, _ => none
      match assumed with
      | some type =>
        match equalityCatalog.find? (fun signature => signature.inputs == [type, type]) with
        | some signature => some signature
        | none => resolveOverload equalityCatalog [left, right]
      | none => resolveOverload equalityCatalog [left, right]

/-- PostgreSQL 16 provides all six strict Boolean comparison operators for
these 35 scalar input pairs. The selected arguments are retained explicitly;
common-type selection is not an operator-resolution rule. -/
def comparisonOverload : Advanced.ComparisonOp → ScalarInput → ScalarInput → Option FunctionOverload
  | .eq | .ne | .lt | .le | .gt | .ge => equalityOverload

/-- Resolve a scalar operator against an array's scalar element. Unknown NULL
or string RHS inputs are contextually converted to the selected right-input
array type; a concrete non-array RHS is never treated as unknown. The full
operator signature records both selected input types and its Boolean result. -/
def quantifiedComparisonSignature (op : Advanced.ComparisonOp)
    (left right : ScalarInput) : Option FunctionOverload := do
  let element ← match right with
    | .unknown nullable => some (.unknown nullable)
    | .known ⟨.array element, _⟩ => some (.known ⟨element, true⟩)
    | .known _ => none
  let selected ← comparisonOverload op left element
  match selected.inputs with
  | [_, rightInput] =>
    if selected.output != .bool || rightInput.isArray then none
    else
      let coerces := match right with
        | .unknown _ => true
        | .known type => implicitCast type.base rightInput.asArray
      if coerces then some selected else none
  | _ => none

/-- PostgreSQL array bounds use assignment coercion to INT32, not ordinary
implicit operator coercion. Numeric narrowing may still fail at runtime.
Unknown strings also need the separate integer input judgment. Typed
text has no assignment cast to integer. -/
def subscriptBoundSignature : ScalarInput → Bool
  | .unknown _ => true
  | .known type => type.base.numericRank.isSome

/-- Missing slice endpoints denote the array's existing bounds and introduce
neither an expression nor a conversion obligation. -/
def optionalSubscriptBoundSignature (expr : Option Advanced.Expr) (type : ExprType) : Bool :=
  match expr with
  | none => true
  | some expr => subscriptBoundSignature (scalarInput expr type)

/-- Closed PostgreSQL B-tree comparison inventory. Every scalar pair has all
five strategies; its <> operator negates strategy-3 equality. Same-element
arrays use the polymorphic array family when their element operators exist.
This is normative catalog data, not a claim about arbitrary SQL operators. -/
def rowBtreeCompatible (selected : FunctionOverload) : Bool :=
  equalityCatalog.contains selected ||
    (selected.output == .bool && match selected.inputs with
      | [.array left, .array right] =>
          left == right && !left.isArray && left.orderable
      | [.catalogAtom a, .catalogAtom b] =>
          a == b && ((ScalarType.catalogAtom a).singleRange?.isSome || a == .tsquery || a == .tsvector || a == .anonymousRecord)
      | _ => false)

/-- PostgreSQL resolves each constructor field pair independently. One-field
rows use that scalar operator directly; longer rows additionally require the
admitted B-tree strategy family (or equality's negator for <>). Empty rows
and unequal arities have no comparison derivation. -/
def rowComparisonSignature (op : Advanced.ComparisonOp)
    (left right : List ScalarInput) : Option (List FunctionOverload) := do
  if left.isEmpty || left.length != right.length then none
  else (left.zip right).mapM fun (a, b) => do
    let selected ← comparisonOverload op a b
    if selected.output != .bool then none
    else if left.length == 1 || rowBtreeCompatible selected then some selected else none

/-- IS DISTINCT FROM uses an exact Boolean equality operator. Raw top-level
NULL is handled separately by the independent AST judgment, before resolution. -/
def distinctSignature (left right : ScalarInput) : Option FunctionOverload := do
  let selected ← equalityOverload left right
  if selected.output == .bool then some selected else none

/-- Direct row constructors compare corresponding already-transformed fields.
No field-level raw-NULL shortcut or B-tree strategy is involved. Empty equal
rows are admitted; unequal arities cannot acquire a derivation. -/
def rowDistinctSignature (left right : List ScalarInput) :
    Option (List FunctionOverload) := do
  if left.length != right.length then none
  else (left.zip right).mapM fun (a, b) => distinctSignature a b

/-- Each quantified row field resolves the requested comparison operator.
In particular, <> selects its own operator rather than borrowing the = premise
of IS DISTINCT FROM. These admitted built-ins have matching strict Boolean
signatures, but that catalog coincidence does not erase the operator index. -/
def rowFieldComparisonSignatures (op : Advanced.ComparisonOp)
    (left right : List ScalarInput) : Option (List FunctionOverload) := do
  if left.length != right.length then none
  else (left.zip right).mapM fun (a, b) => do
    let selected ← comparisonOverload op a b
    if selected.output == .bool then some selected else none

/-- Quantified row SubLinks combine the requested = or <> field operators with
AND or OR; ordering retains each admitted B-tree strategy. The independent
expression rule separately requires positive equal field counts. -/
def quantifiedRowSignature (op : Advanced.ComparisonOp)
    (left right : List ScalarInput) : Option (List FunctionOverload) :=
  match op with
  | .eq | .ne => rowFieldComparisonSignatures op left right
  | _ => rowComparisonSignature op left right

def nullIfSignature (left right : ScalarInput) : Option ExactType := do
  let signature ← equalityOverload left right
  let first ← signature.inputs.head?
  let result := match left.base with
    | some declared =>
      if declared.unmodified == first.unmodified then declared else first.unmodified
    | none => first.unmodified
  some ⟨result, true⟩

def caseCondition (operand : Option ScalarInput) (condition : ScalarInput) : Bool :=
  match operand with
  | none => acceptsInput condition .bool
  | some input =>
    let input := match input with
      | .unknown nullable => .known ⟨.text, nullable⟩
      | .known type => .known type
    (equalityOverload input condition).isSome

/-- ELSE is the first input to PostgreSQL's CASE common-type resolution.
An omitted ELSE is an unknown NULL, so the result is conservatively nullable. -/
def caseSignature (operand : Option ScalarInput) (conditions results : List ScalarInput)
    (otherwise : ScalarInput) : Option ExactType := do
  if conditions.isEmpty || conditions.length != results.length ||
      !conditions.all (caseCondition operand) then none
  else
    let inputs := otherwise :: results
    some ⟨← conditionalBase inputs, inputs.any ScalarInput.nullable⟩

end SQLean.SelectContract
