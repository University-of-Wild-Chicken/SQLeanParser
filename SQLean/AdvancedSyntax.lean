import SQLean.OperatorObjectSyntax
import SQLean.OpFamilySyntax
import SQLean.ForeignTableSyntax
import SQLean.GucSyntax
import SQLean.ExplainSyntax
import SQLean.EventTriggerSyntax
import SQLean.SequenceSyntax
import SQLean.DatabaseSyntax
import SQLean.RoleSyntax
import SQLean.EnumSyntax
import SQLean.IndexSyntax
import SQLean.CreateSchemaSyntax
import SQLean.RuleSyntax
import SQLean.TransactionSyntax

/-! Typed syntax for the extended PostgreSQL subset. Numeric lexemes are retained
exactly; no floating-point conversion occurs during parsing or rendering. -/
namespace SQLean.Advanced

/-- The thirteen interval field ranges admitted by PostgreSQL's grammar.
Precision, where present, belongs to the final SECOND field. -/
inductive IntervalFields where
  | year | month | day | hour | minute | second
  | yearToMonth | dayToHour | dayToMinute | dayToSecond
  | hourToMinute | hourToSecond | minuteToSecond
  deriving Repr, BEq, DecidableEq, Inhabited

def IntervalFields.all : List IntervalFields :=
  [.year, .month, .day, .hour, .minute, .second, .yearToMonth,
   .dayToHour, .dayToMinute, .dayToSecond, .hourToMinute, .hourToSecond, .minuteToSecond]

def IntervalFields.allowsPrecision : IntervalFields → Bool
  | .second | .dayToSecond | .hourToSecond | .minuteToSecond => true
  | _ => false

/-- SQL-standard SUBSTRING spellings. Arguments remain in lexical order;
FOR ... FROM ... must not renumber anonymous parameter occurrences. -/
inductive SubstringForm where
  | from | fromFor | forFrom | forOnly | similar
  deriving Repr, BEq, DecidableEq, Inhabited

def SubstringForm.arity : SubstringForm → Nat
  | .from | .forOnly => 2
  | .fromFor | .forFrom | .similar => 3

inductive NormalForm where
  | nfc | nfd | nfkc | nfkd
  deriving Repr, BEq, DecidableEq, Inhabited

def NormalForm.ofKeyword? : String → Option NormalForm
  | "nfc" => some .nfc | "nfd" => some .nfd | "nfkc" => some .nfkc | "nfkd" => some .nfkd | _ => none

def NormalForm.keyword : NormalForm → String
  | .nfc => "NFC" | .nfd => "NFD" | .nfkc => "NFKC" | .nfkd => "NFKD"

inductive JsonTestKind where
  | omitted | value | array | object | scalar
  deriving Repr, BEq, DecidableEq, Inhabited

inductive JsonKeyClause where
  | omitted | explicit (unique : Bool) (keysKeyword : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Bare PostgreSQL context forms retain their spelling and default output
label. Callable functions remain ordinary `Expr.call` nodes. -/
inductive ContextValue where
  | currentSchema | currentCatalog | currentUser | user | currentRole | sessionUser | systemUser
  | currentDate
  | currentTime (precision : Option Nat) | currentTimestamp (precision : Option Nat)
  | localTime (precision : Option Nat) | localTimestamp (precision : Option Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Both PostgreSQL named-argument spellings are retained in source order. -/
inductive NamedArgumentNotation where
  | arrow | assignment
  deriving Repr, BEq, DecidableEq, Inhabited

inductive TypeName where
  | int | bigInt | text | varchar | bool | real | doublePrecision | numeric
  | smallInt | char | date | time | timeTZ | timestamp | timestampTZ
  | interval | uuid | json | jsonb | bytea | name
  | intervalRange (fields : IntervalFields)
  | negativeScaleNumeric (precision magnitude : Nat)
  /-- Each wrapper retains one declared unsized array suffix. PostgreSQL does
  not use the declared dimension count as a distinct runtime type. -/
  | array (element : TypeName)
  | declaredArray (element : TypeName) (arrayKeyword : Bool) (bounds : List (Option Nat))
  | bit | varbit
  | named (schema : Option Name) (identifier : Name)
  deriving Repr, BEq, DecidableEq, Inhabited

structure DataType where
  name : TypeName
  modifiers : List Nat := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A PostgreSQL Typename retains SETOF and the written
array bounds. Catalog lookup uses the element OID or its array OID. -/
structure ObjectTypeName where
  base : DataType
  setOf : Bool
  arrayKeyword : Bool
  bounds : List (Option Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Signed typmod arguments are passed to the installed PostgreSQL type input
function before routine argument OIDs are compared. -/
def DataType.modifierValues (t : DataType) : List Int :=
  match t.name with
  | .negativeScaleNumeric precision magnitude => [Int.ofNat precision, -(Int.ofNat magnitude)]
  | _ => t.modifiers.map Int.ofNat

def ObjectTypeName.lookupType (t : ObjectTypeName) : DataType :=
  if t.arrayKeyword || !t.bounds.isEmpty then {t.base with name := .array t.base.name} else t.base

/-- The two explicit cycle marks are PostgreSQL AexprConst operands. -/
inductive CycleConstant where
  | literal (value : Value)
  | null
  | decimal (lexeme : String)
  | bitString (hex : Bool) (digits : String)
  | typed (type : DataType) (text : String)
  deriving Repr, BEq, DecidableEq, Inhabited

structure CTESearch where
  depthFirst : Bool
  keys : List Name
  sequenceName : Name
  deriving Repr, BEq, DecidableEq, Inhabited

structure CTECycle where
  keys : List Name
  mark : Name
  values : Option (CycleConstant × CycleConstant)
  path : Name
  deriving Repr, BEq, DecidableEq, Inhabited

structure CTEOptions where
  materialized : Option Bool := none
  search : Option CTESearch := none
  cycle : Option CTECycle := none
  deriving Repr, BEq, DecidableEq, Inhabited

def CTEOptions.traversal (options : CTEOptions) := options.search.isSome || options.cycle.isSome

structure FunctionResultColumn where
  name : Name
  type : ObjectTypeName
  collation : Option (List Name)
  /-- Nonconstant type modifiers occupy this many expression slots in the enclosing range item. -/
  modifierCount : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- PostgreSQL RangeFunction. Each per-function descriptor belongs to one
ROWS FROM member. An outer descriptor is distinct from an alias column list. -/
structure FunctionTable where
  rowsFrom : Bool
  lateral : Bool
  ordinality : Bool
  alias : Option Name
  aliases : List Name
  descriptors : List (List FunctionResultColumn)
  outerDescriptor : List FunctionResultColumn
  deriving Repr, BEq, DecidableEq, Inhabited

def FunctionTable.hasModifiers (s : FunctionTable) : Bool :=
  (s.descriptors.flatten ++ s.outerDescriptor).any (·.modifierCount != 0)

/-- Each call precedes its own column modifiers in lexical order. The final
AS clause, if present, contributes the remaining modifier expressions. -/
def FunctionTable.operands (s : FunctionTable) (values : List α) :
    Option (List (α × List α) × List α) := do
  let mut remaining := values
  let mut members := []
  for cols in s.descriptors do
    let call :: rest := remaining | none
    let n := (cols.map FunctionResultColumn.modifierCount).sum
    guard (n ≤ rest.length)
    members := (call,rest.take n) :: members
    remaining := rest.drop n
  guard (remaining.length == (s.outerDescriptor.map FunctionResultColumn.modifierCount).sum)
  return (members.reverse,remaining)

inductive JsonFormat where
  | omitted | json (encoding : Option Name)
  deriving Repr, BEq, DecidableEq, Inhabited

structure JsonReturning where
  type : DataType
  format : JsonFormat
  /-- Written modifier expressions occupy the last operands of the constructor. -/
  written : Option (ObjectTypeName × Nat) := none
  deriving Repr, BEq, DecidableEq, Inhabited

def JsonReturning.modifierCount (r : Option JsonReturning) : Nat :=
  ((r.bind (·.written)).map Prod.snd).getD 0

inductive JsonPairNotation where
  | colon | value
  deriving Repr, BEq, DecidableEq, Inhabited

inductive JsonConstructor where
  | object (pairs : List (JsonPairNotation × JsonFormat)) (absentOnNull : Option Bool)
      (keys : JsonKeyClause) (returning : Option JsonReturning)
  | array (formats : List JsonFormat) (absentOnNull : Option Bool) (returning : Option JsonReturning)
  deriving Repr, BEq, DecidableEq, Inhabited

def JsonConstructor.arity : JsonConstructor → Nat
  | .object pairs _ _ ret => 2 * pairs.length + JsonReturning.modifierCount ret
  | .array formats _ ret => formats.length + JsonReturning.modifierCount ret

def JsonConstructor.label : JsonConstructor → String
  | .object .. => "json_object" | .array .. => "json_array"

inductive XmlPassing where
  | byRef | byValue
  deriving Repr, BEq, DecidableEq, Inhabited

inductive XmlColumnOption where
  | path | defaultValue | nullAllowed | notNull
  deriving Repr, BEq, DecidableEq, Inhabited

def XmlColumnOption.hasOperand : XmlColumnOption → Bool
  | .path | .defaultValue => true | _ => false

inductive XmlTableColumn where
  | ordinality (name : Name)
  | value (name : Name) (type : DataType) (options : List XmlColumnOption)
  | modified (name : Name) (target : ObjectTypeName) (modifierCount : Nat) (options : List XmlColumnOption)
  deriving Repr, BEq, DecidableEq, Inhabited

def XmlTableColumn.name : XmlTableColumn → Name
  | .ordinality n | .value n .. | .modified n .. => n

def XmlTableColumn.arity : XmlTableColumn → Nat
  | .ordinality _ => 0 | .value _ _ opts => (opts.filter XmlColumnOption.hasOperand).length
  | .modified _ _ n opts => n + (opts.filter XmlColumnOption.hasOperand).length

structure XmlTableSpec where
  namespaces : List (Option Name)
  beforeDoc : Option XmlPassing
  afterDoc : Option XmlPassing
  columns : List XmlTableColumn
  deriving Repr, BEq, DecidableEq, Inhabited

def XmlTableSpec.arity (s : XmlTableSpec) := s.namespaces.length + 2 + (s.columns.map XmlTableColumn.arity).sum

inductive XmlStandalone where
  | omitted | yes | no | noValue
  deriving Repr, BEq, DecidableEq, Inhabited

inductive XmlForm where
  | existsPath (beforeDoc afterDoc : Option XmlPassing)
  | parse (document : Bool) (preserveWhitespace : Option Bool)
  | serialize (document : Bool) (target : DataType) (indent : Option Bool)
  | modifiedSerialize (document : Bool) (target : ObjectTypeName) (modifierCount : Nat) (indent : Option Bool)
  | element (name : Name) (attributes : List (Option Name)) (contentCount : Nat)
  | forest (labels : List (Option Name))
  | concat (count : Nat)
  | pi (name : Name) (content : Bool)
  | root (version : Bool) (standalone : XmlStandalone)
  deriving Repr, BEq, DecidableEq, Inhabited

def XmlForm.arity : XmlForm → Nat
  | .existsPath .. => 2
  | .parse .. | .serialize .. => 1
  | .modifiedSerialize _ _ n _ => n + 1
  | .element _ attrs count => attrs.length + count
  | .forest labels => labels.length
  | .concat count => count
  | .pi _ present => if present then 1 else 0
  | .root version _ => if version then 2 else 1

def XmlForm.label : XmlForm → String
  | .existsPath .. => "xmlexists"
  | .parse .. => "xmlparse" | .serialize .. | .modifiedSerialize .. => "xmlserialize"
  | .element .. => "xmlelement" | .forest .. => "xmlforest" | .concat .. => "xmlconcat"
  | .pi .. => "xmlpi" | .root .. => "xmlroot"

/-- Decoded column references in the column-key window profile. -/
structure WindowColumn where
  name : Name
  qualifier : Option Name := none
  schema : Option Name := none
  deriving Repr, BEq, DecidableEq, Inhabited

structure WindowSort where
  column : WindowColumn
  descending : Bool := false
  nullsFirst : Option Bool := none
  deriving Repr, BEq, DecidableEq, Inhabited

structure RowNumberWindow where
  partitionBy : List WindowColumn := []
  orderBy : List WindowSort := []
  qualified : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

inductive WindowMode where
  | rows | range | groups
  deriving Repr, BEq, DecidableEq, Inhabited

inductive FrameBound where
  | unboundedPreceding | preceding | currentRow | following | unboundedFollowing
  deriving Repr, BEq, DecidableEq, Inhabited

def FrameBound.offset : FrameBound → Bool
  | .preceding | .following => true | _ => false

inductive WindowExclusion where
  | currentRow | group | ties | noOthers
  deriving Repr, BEq, DecidableEq, Inhabited

structure WindowFrame where
  mode : WindowMode
  start : FrameBound
  finish : Option FrameBound
  exclude : Option WindowExclusion
  deriving Repr, BEq, DecidableEq, Inhabited

def WindowFrame.arity (f : WindowFrame) := (if f.start.offset then 1 else 0) + (if f.finish.any FrameBound.offset then 1 else 0)

def WindowFrame.legal (f : WindowFrame) : Bool :=
  let last := f.finish.getD .currentRow
  f.start != .unboundedFollowing && last != .unboundedPreceding &&
    !(f.start == .currentRow && last == .preceding) &&
    !(f.start == .following && (last == .currentRow || last == .preceding))

inductive WindowFn where
  | rowNumber | rank | denseRank | percentRank | cumeDist | countStar
  | aggregate (fn : AggregateFn) (distinct : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

def WindowFn.label : WindowFn → Name
  | .rowNumber => "row_number" | .rank => "rank" | .denseRank => "dense_rank"
  | .percentRank => "percent_rank" | .cumeDist => "cume_dist" | .countStar | .aggregate .count _ => "count"
  | .aggregate .avg _ => "avg" | .aggregate .sum _ => "sum" | .aggregate .max _ => "max" | .aggregate .min _ => "min"

def WindowFn.argCount : WindowFn → Nat
  | .aggregate .. => 1 | _ => 0

structure WindowApplication where
  function : WindowFn
  filtered : Bool
  window : RowNumberWindow
  frame : Option WindowFrame
  deriving Repr, BEq, DecidableEq, Inhabited

def WindowApplication.arity (w : WindowApplication) :=
  w.function.argCount + (if w.filtered then 1 else 0) + (w.frame.map WindowFrame.arity).getD 0

/-- Written qualification and OPERATOR(...) decoration affect SQL precedence.
A bare MathOp and a decorated operator with the same name can bind differently. -/
structure ExpressionOperator where
  qualifiers : List Name
  symbol : String
  decorated : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

inductive SortDirection where
  | basic (descending : Bool)
  | usingOperator (op : ExpressionOperator)
  deriving Repr, BEq, DecidableEq, Inhabited

instance : Coe Bool SortDirection := ⟨SortDirection.basic⟩

def SortDirection.descending : SortDirection → Bool
  | .basic d => d | .usingOperator op => op.symbol == ">"

/-- Native default btree direction for the concrete orderable type profile. -/
def SortDirection.stock : SortDirection → Bool
  | .basic _ => true
  | .usingOperator op => (op.qualifiers.isEmpty || op.qualifiers == ["pg_catalog"]) &&
    (op.symbol == "<" || op.symbol == ">")

/-- SQL predicate and operator forms with their decoded spelling. Operands are stored in source order. -/
structure WindowSortClause where
  direction : SortDirection := .basic false
  nullsFirst : Option Bool := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The accompanying expressions occur in PARTITION, ORDER and frame-bound order. -/
structure WindowSpecification where
  inherited : Option Name := none
  partitionCount : Nat := 0
  ordering : List WindowSortClause := []
  frame : Option WindowFrame := none
  deriving Repr, BEq, DecidableEq, Inhabited

def WindowSpecification.arity (s : WindowSpecification) :=
  s.partitionCount + s.ordering.length + (s.frame.map WindowFrame.arity).getD 0

structure NamedWindow where
  name : Name
  specification : WindowSpecification
  deriving Repr, BEq, DecidableEq, Inhabited

/-- PostgreSQL resolves WINDOW definitions from left to right. -/
def NamedWindow.nameError (ds : List NamedWindow) : Option String := Id.run do
  let mut names : List Name := []
  for d in ds do
    if names.contains d.name then return some "42P20"
    if d.specification.inherited.any (fun n => !names.contains n) then return some "42704"
    names := d.name :: names
  return none

def NamedWindow.inert (ds : List NamedWindow) : Bool := !ds.isEmpty && (nameError ds).isNone &&
  ds.all (fun d => d.specification.partitionCount == 0 && d.specification.ordering.isEmpty && d.specification.frame.isNone)

/-- OVER w and OVER (w) have different frame inheritance rules. -/
inductive WindowInvocation where
  | reference (name : Name)
  | inline (specification : WindowSpecification)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive AggregateCallStyle where
  | all | distinct | variadic | star
  deriving Repr, BEq, DecidableEq, Inhabited

inductive GroupingForm where
  | empty | tuple | cube | rollup | sets | all | distinct
  deriving Repr, BEq, DecidableEq, Inhabited

inductive JsonAggregateForm where
  | array (input : JsonFormat) (order : List WindowSortClause) (absent : Option Bool) (output : Option JsonReturning)
  | object (separator : JsonPairNotation) (input : JsonFormat) (absent : Option Bool)
      (keys : JsonKeyClause) (output : Option JsonReturning)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- SOME is semantically ANY; retain its spelling in the typed syntax. -/
inductive ArrayQuantifier where
  | any | some | all
  deriving Repr, BEq, DecidableEq, Inhabited

inductive PgScalarForm where
  | quantifiedCall (style : AggregateCallStyle) (names : List Name)
      (arguments : List (Option (Name × NamedArgumentNotation))) (ordering : List WindowSortClause)
  | withinGroup (ordering : List WindowSortClause)
  | jsonAggregate (form : JsonAggregateForm)
  | grouping (kind : GroupingForm) (arity : Nat)
  | position | overlay (count : Bool) | normalize (form : Option NormalForm) | collationFor
  | operatorCall (op : ExpressionOperator) (unary : Bool)
  | quantifiedOperator (op : ExpressionOperator) (quantifier : ArrayQuantifier) (subquery : Bool)
  | appliedWindow (reference : WindowInvocation)
  | orderedCall (names : List Name) (arguments : List (Option (Name × NamedArgumentNotation))) (sorts : List WindowSortClause)
  | recordStar (names : List Name)
  | bitLiteral (hex : Bool) (digits : String)
  | windowed (w : WindowApplication)
  | jsonConstruct (form : JsonConstructor)
  | xml (form : XmlForm)
  | booleanTest (expected : Option Bool) (negated : Bool)
  | document (negated : Bool)
  | normalized (form : Option NormalForm) (negated : Bool)
  | jsonTest (kind : JsonTestKind) (keys : JsonKeyClause) (negated : Bool)
  | escapedLike (insensitive negated : Bool)
  | similar (escaped negated : Bool)
  | groupingValue (arguments : Nat)
  | symmetricBetween (negated : Bool)
  | modifiedCast (target : ObjectTypeName) (argumentCount : Nat)
  | modifiedTypeLiteral (head : TypeName) (modifiers : Nat) (literal : String)
  | treat (target : ObjectTypeName)
  | modifiedTreat (target : ObjectTypeName) (modifierCount : Nat)
  | expressionStar
  | jsonArrayQuery (format : JsonFormat) (output : Option JsonReturning)
  | atTimeZone | exponent | complement | absolute | squareRoot | cubeRoot | periodOverlaps
  deriving Repr, BEq, DecidableEq, Inhabited

def PgScalarForm.arity : PgScalarForm → Nat
  | .groupingValue n => n
  | .symmetricBetween _ => 3
  | .modifiedCast _ n | .modifiedTreat _ n => n+1
  | .modifiedTypeLiteral _ n _ => n
  | .treat _ | .expressionStar => 1
  | .jsonArrayQuery _ ret => 1 + JsonReturning.modifierCount ret
  | .position => 2 | .overlay n => if n then 4 else 3
  | .normalize _ | .collationFor => 1
  | .quantifiedCall _ _ args order => args.length + order.length
  | .withinGroup order => 1 + order.length
  | .jsonAggregate (.array _ order _ ret) => 1 + order.length + JsonReturning.modifierCount ret
  | .jsonAggregate (.object _ _ _ _ ret) => 2 + JsonReturning.modifierCount ret
  | .grouping _ n => n
  | .operatorCall _ unary => if unary then 1 else 2
  | .quantifiedOperator .. => 2
  | .appliedWindow (.reference _) => 1
  | .appliedWindow (.inline s) => s.arity + 1
  | .orderedCall _ args sorts => args.length + sorts.length
  | .recordStar _ | .bitLiteral .. => 0
  | .windowed w => w.arity
  | .jsonConstruct form => form.arity
  | .xml form => form.arity
  | .booleanTest .. | .document .. | .normalized .. | .jsonTest .. | .complement | .absolute | .squareRoot | .cubeRoot => 1
  | .atTimeZone | .exponent | .similar false _ => 2
  | .escapedLike .. | .similar true _ => 3
  | .periodOverlaps => 4

/-- These unquoted type spellings are ordinary PostgreSQL catalog names.
The SQL grammar leaves them unqualified. A stock catalog gives them the
following identities, while a schema before pg_catalog may shadow them. -/
def TypeName.catalogAlias? : Name → Option TypeName
  | "int2" => some .smallInt | "int4" => some .int | "int8" => some .bigInt
  | "bool" => some .bool | "float4" => some .real | "float8" => some .doublePrecision
  | "timetz" => some .timeTZ | "timestamptz" => some .timestampTZ | "varbit" => some .varbit
  | _ => none

def TypeName.inStockCatalog : TypeName → TypeName
  | .array t => .array t.inStockCatalog
  | .declaredArray t k bs => .declaredArray t.inStockCatalog k bs
  | .named ns n => if ns.isNone || ns == some "pg_catalog" then
      (catalogAlias? n).getD (.named ns n) else .named ns n
  | n => n

def TypeName.scalarBase : TypeName → TypeName
  | .array element | .declaredArray element .. => element.scalarBase
  | typeName => typeName

def TypeName.isArray : TypeName → Bool
  | .array _ | .declaredArray .. => true
  | _ => false

def TypeName.sqlType : TypeName → SqlType
  | .bit => .opaque .bit | .varbit => .opaque .varbit
  | .named s n => .opaque (.nominal s n)
  | .smallInt | .int | .bigInt => .int
  | .text | .varchar | .char => .text
  | .bool => .bool
  | .real | .doublePrecision | .numeric | .negativeScaleNumeric .. => .real
  | .date => .opaque .date
  | .time => .opaque .time
  | .timeTZ => .opaque .timeTZ
  | .timestamp => .opaque .timestamp
  | .timestampTZ => .opaque .timestampTZ
  | .interval | .intervalRange _ => .opaque .interval
  | .uuid => .opaque .uuid
  | .json => .opaque .json
  | .jsonb => .opaque .jsonb
  | .bytea => .opaque .bytea
  | .name => .opaque .pgName
  | .array element | .declaredArray element .. =>
      match element.sqlType with
      | .array base => .array base
      | base => .array base

def DataType.sqlType (type : DataType) : SqlType := type.name.inStockCatalog.sqlType

/-- Anonymous ordinals count question marks in source order, beginning at one.
A numbered parameter records the token value, including zero before binding. -/
inductive Parameter where
  | numbered (index : Nat)
  | anonymous (ordinal : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive SetOp where
  | union | intersect | except
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ComparisonOp where
  | eq | ne | lt | le | gt | ge
  deriving Repr, BEq, DecidableEq, Inhabited

def ComparisonOp.toBinOp : ComparisonOp → BinOp
  | .eq => .eq | .ne => .ne | .lt => .lt
  | .le => .le | .gt => .gt | .ge => .ge

/-- PostgreSQL field/element and path extraction retain JSON versus TEXT
result syntax; overload selection is an independent contract obligation. -/
inductive JsonAccessOp where
  | field | fieldText | path | pathText
  deriving Repr, BEq, DecidableEq, Inhabited

/-- PostgreSQL JSONB top-level existence operators. The question-mark token
is an operator only in infix position; anonymous binding identity is separate. -/
inductive JsonExistenceOp where
  | key | any | all
  deriving Repr, BEq, DecidableEq, Inhabited

inductive LockStrength where
  | update | noKeyUpdate | share | keyShare
  deriving Repr, BEq, DecidableEq, Inhabited

inductive LockWaitPolicy where
  | block | nowait | skipLocked
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Ordered PostgreSQL row-lock clauses. Names identify visible FROM aliases;
they are not expressions and do not consume parameter positions. -/
structure LockingClause where
  strength : LockStrength
  targets : List Name := []
  waitPolicy : LockWaitPolicy := .block
  deriving Repr, BEq, DecidableEq, Inhabited

inductive RangeDecoration where
  | usingAlias (name : Name)
  | inheritance (only : Bool)
  | alias (name : Name) (columns : List Name)
  | sample (method : List Name) (repeatable : Bool)
  /-- Database component of an explicitly schema-qualified range name.
  Keep it separate from aliases and quoted identifiers containing dots. -/
  | database (name : Name)
  deriving Repr, BEq, DecidableEq, Inhabited

mutual
  inductive Expr where
    | rowNumber (window : RowNumberWindow)
    | literal (value : Value)
    | null
    /-- PostgreSQL SetToDefault, resolved only in a direct write target. -/
    | setToDefault
    | contextValue (value : ContextValue)
    | decimal (lexeme : String)
    | parameter (parameter : Parameter)
    /-- Schema qualification retains decoded identifier components. A schema
    requires a relation qualifier; aliases always remain one plain Name. -/
    | column (qualifier : Option Name) (name : Name) (schema : Option Name := none)
    | binary (op : BinOp) (left right : Expr)
    /-- PostgreSQL's overloaded concatenation operator; its concrete operator
    family is resolved by the independent scalar contract. -/
    | concat (left right : Expr)
    | unary (op : UnOp) (arg : Expr)
    | countAll
    | aggregate (fn : AggregateFn) (arg : Expr) (distinct : Bool := false)
    /-- PostgreSQL field selection from a composite-valued expression. -/
    | fieldSelect (base : Expr) (fieldName : Name)
    | isNull (arg : Expr) (negated : Bool := false)
    /-- Preserve the raw operands: PostgreSQL's undecorated-NULL shortcut
    differs from ordinary row IS NULL and does not require equality lookup. -/
    | distinctFrom (left right : Expr) (negated : Bool := false)
    | pattern (arg pattern : Expr) (insensitive : Bool := false)
    /-- PostgreSQL's four regular-expression match operators. Negation remains
    part of the selected operator rather than being rewritten into NOT. -/
    | regex (arg pattern : Expr) (insensitive negated : Bool := false)
    | jsonAccess (op : JsonAccessOp) (arg key : Expr)
    | jsonExistence (op : JsonExistenceOp) (arg keys : Expr)
    /-- `@>` or `<@`. The independent contract selects the operand-specific
    native family; broader array/range/geometric families may remain uncovered. -/
    | containment (left right : Expr) (containedBy : Bool := false)
    /-- PostgreSQL `&&`; the independent typing profile selects supported
    operand families separately from this structural syntax. -/
    | overlap (left right : Expr)
    /-- PostgreSQL EXTRACT special syntax. The field is a decoded SQL string,
    never an expression or an interpolated SQL fragment. -/
    | extract (field : String) (arg : Expr)
    | pgScalar (form : PgScalarForm) (args : List Expr)
    | substring (form : SubstringForm) (args : List Expr)
    | cast (arg : Expr) (target : DataType)
    /-- Explicit collation annotation. Names are decoded identifier components,
    not raw SQL; lookup and collation provenance are independent obligations. -/
    | collate (arg : Expr) (name : List Name)
    /-- PostgreSQL ARRAY[...] constructor. Nested bracket shorthand normalizes
    to nested constructors; declared dimensions remain runtime properties. -/
    | array (elements : List Expr)
    /-- Explicit ROW(...) and implicit multi-field tuples normalize to the
    same constructor. A one-field or empty row still requires ROW syntax. -/
    | row (elements : List Expr)
    /-- Comparison against elements of an array expression. Quantified
    subqueries are a separate SQL form and are not represented here. -/
    | quantifiedComparison (op : ComparisonOp) (quantifier : ArrayQuantifier) (left right : Expr)
    /-- One contiguous bracket group. Nested parenthesized extraction is a
    separate node, since `(a[1])[2]` differs from `a[1][2]`. -/
    | subscript (base : Expr) (indices : List Subscript)
    /-- Ordinary positional function call; name components retain quoting/case
    through the parser's ordinary identifier rules. -/
    | call (name : List Name) (args : List Expr)
    /-- At least one named argument is required by renderer admissibility.
    Binding and omitted defaults are separate static-validity obligations. -/
    | namedCall (name : List Name) (args : List CallArgument)
    | caseExpr (operand : Option Expr) (branches : List (Expr × Expr)) (otherwise : Option Expr)
    | coalesce (args : List Expr)
    | nullIf (left right : Expr)
    | greatest (args : List Expr)
    | least (args : List Expr)
    | filteredAggregate (aggregate predicate : Expr)
    | inList (arg : Expr) (values : List Expr)
    | between (arg lower upper : Expr) (negated : Bool := false)
    /-- Comparison against complete query outputs. This is distinct from the
    array-expression form, including when the query itself outputs an array. -/
    | quantifiedQuery (op : ComparisonOp) (quantifier : ArrayQuantifier) (arg : Expr) (query : Query)
    | inQuery (arg : Expr) (query : Query)
    | exists (query : Query)
    | scalarQuery (query : Query)
    | arrayQuery (query : Query)
    deriving Repr, BEq, Inhabited

  inductive CallArgument where
    | positional (value : Expr)
    | named (name : Name) (value : Expr) (spelling : NamedArgumentNotation := .arrow)
    deriving Repr, BEq, Inhabited

  inductive Subscript where
    | index (expr : Expr)
    | slice (lower upper : Option Expr)
    deriving Repr, BEq, Inhabited

  inductive SelectItem where
    | all (qualifier : Option Name := none) (schema : Option Name := none)
    | expression (expr : Expr) (alias : Option Name := none)
    deriving Repr, BEq, Inhabited

  structure OrderBy where
    expr : Expr
    direction : SortDirection := .basic false
    nullsFirst : Option Bool := none
    deriving Repr, BEq, Inhabited

  inductive JoinCondition where
    | none
    | on (expr : Expr)
    | using (columns : List Name)
    | natural
    /-- PostgreSQL FROM list separator. Unlike an explicit CROSS JOIN,
    both operands keep their own unqualified column namespaces. -/
    | comma
    deriving Repr, BEq, Inhabited

  inductive From where
    | decorated (base : From) (modifier : RangeDecoration) (arguments : List Expr)
    | table (name : Name) (alias : Option Name := none) (columns : List Name := [])
        (schema : Option Name := none)
    | xmlTable (spec : XmlTableSpec) (args : List Expr) (alias : Option Name) (columns : List Name) (lateral : Bool)
    | functionTable (spec : FunctionTable) (calls : List Expr)
    | rangeFunction (call : Expr) (alias : Option Name) (columns : List Name) (lateral ordinality : Bool)
    | derivedAnonymous (query : Query) (lateral : Bool := false)
    | derived (query : Query) (alias : Name) (columns : List Name := []) (lateral : Bool := false)
    | join (kind : JoinKind) (left right : From) (condition : JoinCondition)
    deriving Repr, BEq, Inhabited

  structure Select where
    items : List SelectItem
    source : Option From := none
    whereClause : Option Expr := none
    groupBy : List Expr := []
    having : Option Expr := none
    distinct : Bool := false
    distinctOn : List Expr := []
    deriving Repr, BEq, Inhabited

  inductive QueryBody where
    /-- Include the remaining rows tied with the last fetched row on ORDER BY. -/
    | fetchWithTies (ordered : Query)
    | namedWindows (select : Select) (declarations : List NamedWindow) (arguments : List Expr)
    | values (rows : List (List Expr))
    | select (select : Select)
    | set (op : SetOp) (all : Bool) (left right : Query)
    deriving Repr, BEq, Inhabited

  structure Query where
    body : QueryBody
    ctes : List CTE := []
    recursive : Bool := false
    orderBy : List OrderBy := []
    /-- PostgreSQL evaluates pagination expressions once, outside local row scope.
    Static typing does not establish nonnegative runtime values. -/
    limit : Option Expr := none
    offset : Option Expr := none
    locking : List LockingClause := []
    /-- Retain pagination spelling order, including anonymous parameter order. -/
    offsetFirst : Bool := false
    deriving Repr, BEq, Inhabited

  structure CTE where
    name : Name
    query : Query
    columns : List Name := []
    options : CTEOptions := {}
    deriving Repr, BEq, Inhabited
end

def CallArgument.expression : CallArgument → Expr
  | .positional value | .named _ value _ => value

def CallArgument.name? : CallArgument → Option Name
  | .positional _ => none
  | .named name _ _ => some name

def Subscript.isSlice : Subscript → Bool
  | .index _ => false
  | .slice _ _ => true

/-- Present bound expressions in source order. -/
def Subscript.expressions : Subscript → List Expr
  | .index expr => [expr]
  | .slice lower upper => lower.toList ++ upper.toList

/-- Preserve numeric-literal construction of pagination fields in client code. -/
instance (n : Nat) : OfNat Expr n := ⟨.literal (.int n)⟩
instance : Coe Nat Expr := ⟨fun n => .literal (.int n)⟩

structure Assignment where
  column : Name
  value : Expr
  deriving Repr, BEq, Inhabited

def OrderBy.descending (o : OrderBy) := o.direction.descending

def WindowSortClause.descending (o : WindowSortClause) := o.direction.descending

inductive InsertSource where
  /-- Per-column DEFAULT is legal in an INSERT row, independently of the
  expression language. Plain expression rows retain their original constructor. -/
  | valuesWithDefaults (rows : List (List (Option Expr)))
  | values (rows : List (List Expr))
  | query (query : Query)
  | defaultValues
  deriving Repr, BEq, Inhabited

inductive ConflictTarget where
  | columns (names : List Name)
  | constraint (name : Name)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ConflictAction where
  | nothing
  | update (assignments : List Assignment) (whereClause : Option Expr := none)
  deriving Repr, BEq, Inhabited

structure OnConflict where
  target : Option ConflictTarget := none
  action : ConflictAction
  inferencePredicate : Option Expr := none
  deriving Repr, BEq, Inhabited

inductive IdentityOverride where
  | user | system
  deriving Repr, BEq, DecidableEq, Inhabited

structure Insert where
  table : Name
  alias : Option Name := none
  columns : List Name := []
  source : InsertSource
  onConflict : Option OnConflict := none
  returning : List SelectItem := []
  schema : Option Name := none
  overriding : Option IdentityOverride := none
  deriving Repr, BEq, Inhabited

/-- PostgreSQL's DEFAULT VALUES production has no column list or overriding clause. -/
def Insert.headerAllowed (i : Insert) : Bool :=
  match i.source with
  | .defaultValues => i.columns.isEmpty && i.overriding.isNone
  | _ => true

structure Update where
  table : Name
  alias : Option Name := none
  assignments : List Assignment
  whereClause : Option Expr := none
  returning : List SelectItem := []
  schema : Option Name := none
  fromSource : Option From := none
  deriving Repr, BEq, Inhabited

structure Delete where
  table : Name
  alias : Option Name := none
  whereClause : Option Expr := none
  returning : List SelectItem := []
  schema : Option Name := none
  usingSource : Option From := none
  deriving Repr, BEq, Inhabited

inductive RoutineNameStep where
  | field (name : Name) | star | subscripts (values : List Subscript)
  deriving Repr, BEq, Inhabited

structure MutationColumnTarget where
  name : Name
  steps : List RoutineNameStep
  deriving Repr, BEq, Inhabited

inductive MutationSet where
  | single (target : MutationColumnTarget) (value : Expr)
  | multiple (targets : List MutationColumnTarget) (source : Expr)
  deriving Repr, BEq, Inhabited

structure ArrayWriteTarget where
  column : Name
  indices : List Subscript := []
  deriving Repr, BEq, Inhabited

/-- PostgreSQL 16 permits UPDATE and DELETE on matches, INSERT on nonmatches,
and DO NOTHING on either. Each constructor fixes its legal match category. -/
inductive MergeAction where
  | update (assignments : List Assignment)
  | updateTargets (assignments : List (ArrayWriteTarget × Expr))
  | updateSets (assignments : List MutationSet)
  | delete
  | insert (columns : List Name) (values : List Expr) (overriding : Option IdentityOverride := none)
  | insertTargets (targets : List ArrayWriteTarget) (values : List Expr) (overriding : Option IdentityOverride)
  | insertDefaults
  | nothing (matched : Bool)
  /-- Mixed field and subscript paths retain all steps in source order. -/
  | insertFields (targets : List MutationColumnTarget) (values : List Expr) (overriding : Option IdentityOverride)
  deriving Repr, BEq, Inhabited

def MergeAction.matched : MergeAction → Bool
  | .update _ | .updateTargets _ | .updateSets _ | .delete => true
  | .insert .. | .insertTargets .. | .insertFields .. | .insertDefaults => false
  | .nothing matched => matched

structure MergeWhen where
  condition : Option Expr
  action : MergeAction
  deriving Repr, BEq, Inhabited

structure Merge where
  table : Name
  schema : Option Name := none
  alias : Option Name := none
  source : From
  on : Expr
  clauses : List MergeWhen
  deriving Repr, BEq, Inhabited

structure Column where
  name : Name
  type : DataType
  /-- none is the default nullable declaration; primary keys are non-null. -/
  nullable : Option Bool := none
  defaultValue : Option Expr := none
  primaryKey : Bool := false
  unique : Bool := false
  deriving Repr, BEq, Inhabited

inductive TableConstraint where
  | primaryKey (columns : List Name)
  | unique (columns : List Name)
  deriving Repr, BEq, DecidableEq, Inhabited

structure TableDefinitionRef where
  schema : Option Name
  name : Name
  deriving Repr, BEq, DecidableEq, Inhabited

inductive AssertionAttribute where
  | deferrable (value : Bool)
  | initiallyDeferred (value : Bool)
  | notValid
  | noInherit
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ReferenceAction where
  | noAction | restrict | cascade | setNull | setDefault
  | setNullColumns (columns : List Name) | setDefaultColumns (columns : List Name)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive IdentityOption where
  | start (value : Int) | increment (value : Int) | cycle (enabled : Bool)
  | minimum (value : Option Int) | maximum (value : Option Int)
  | cache (value : Int) | restart (value : Option Int)
  | logged (enabled : Bool)
  | sequenceName (path : List Name)
  | ownedBy (path : List Name)
  | asType (type : DataType)
  | numericLiteral (kind : SequenceNumberKind) (literal : String)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ForeignKeyMatch where
  | full | partialMatch | simple
  deriving Repr, BEq, DecidableEq, Inhabited

def ForeignKeyMatch.toSql : ForeignKeyMatch → String
  | .full => "FULL" | .partialMatch => "PARTIAL" | .simple => "SIMPLE"

inductive DomainKeyTarget where
  | column
  | columns (names : List Name)
  | usingIndex (name : Name)
  deriving Repr, BEq, Inhabited

inductive RelationOptionAtom where
  | keyword (word : Name)
  | identifier (value : Name) | text (value : String) | number (spelling : String)
  deriving Repr, BEq, Inhabited

structure RelationOption where
  name : List Name
  value : Option RelationOptionAtom
  deriving Repr, BEq, Inhabited

structure ConstraintIndexOptions where
  includes : List Name := []
  options : List RelationOption := []
  tablespace : Option Name := none
  deriving Repr, BEq, Inhabited

inductive IndexKeyTerm where
  | column (name : Name)
  | expression (value : Expr)
  deriving Repr, BEq, Inhabited

inductive RoutineTargetType where
  | named (type : ObjectTypeName)
  | modified (type : ObjectTypeName) (modifiers : List Expr) (leadingNames : List Name := [])
  | columnType (setOf : Bool) (path : List Name)
  deriving Repr, BEq, Inhabited

inductive DefinitionValue where
  | name (parts : List Name)
  | keyword (word : Name)
  | string (value : String)
  | numeric (spelling : String)
  | operator (name : List Name)
  | typed (type : RoutineTargetType)
  | noneKeyword
  deriving Repr, BEq, Inhabited

structure DefinitionOption where
  name : Name
  value : Option DefinitionValue
  deriving Repr, BEq, Inhabited

structure IndexParameter where
  qualifier : Option Name
  name : Name
  value : Option DefinitionValue
  deriving Repr, BEq, Inhabited

structure WrittenIndexKey where
  term : IndexKeyTerm
  collation : Option (List Name)
  opclass : Option (List Name)
  parameters : List IndexParameter
  descending : Option Bool
  nullsFirst : Option Bool
  deriving Repr, BEq, Inhabited

inductive TableClause where
  | key (primary : Bool) (nullsDistinct : Option Bool) (target : DomainKeyTarget) (index : ConstraintIndexOptions)
  | check (condition : Expr)
  | references (localColumns : List Name) (target : TableDefinitionRef) (keys : List Name)
      (actions : List (Bool × ReferenceAction)) (matchType : Option ForeignKeyMatch := none)
  | generated (value : Expr) (always : Bool := true)
  | identity (always : Bool) (options : List IdentityOption)
  | exclude (method : Option Name) (elements : List (WrittenIndexKey × ExpressionOperator)) (predicate : Option Expr)
      (index : ConstraintIndexOptions := {})
  | defaultCompression | defaultStorage
  | compression (method : Name) | storage (mode : Name) | collate (name : List Name)
  | indexTablespace (name : Name)
  | nullable (value : Bool) | defaultValue (value : Expr) | keyAttributes
  deriving Repr, BEq, Inhabited

structure TableRule where
  name : Option Name
  clause : TableClause
  attributes : List AssertionAttribute := []
  deriving Repr, BEq, Inhabited

inductive CreateTableElement where
  | modifiedColumn (definition : Column) (target : ObjectTypeName) (arguments : List Expr) (rules : List TableRule)
  | column (definition : Column) (rules : List TableRule)
  | key (definition : TableConstraint)
  | rule (definition : TableRule)
  | like (source : TableDefinitionRef) (options : List (Bool × Name))
  | overrideColumn (column : Name) (withOptions : Bool) (rules : List TableRule)
  deriving Repr, BEq, Inhabited

inductive PartitionDatum where
  | minimum | maximum | currentTimestamp | value (expr : Expr)
  deriving Repr, BEq, Inhabited

inductive TablePartitionBound where
  | fallback | list (values : List Expr) | range (start finish : List PartitionDatum)
  | hash (modulus remainder : Nat)
  | hashOptions (options : List (Name × Nat))
  deriving Repr, BEq, Inhabited

structure ForeignRelationName where
  path : List Name
  indirection : List RoutineNameStep := []
  deriving Repr, BEq, Inhabited

inductive ForeignTableElement where
  | field (simple : ForeignField DataType)
  | table (el : CreateTableElement)
  | columnOptions (column : Column) (rules : List TableRule) (options : List (Name × String))
  deriving Repr, BEq, Inhabited

inductive ForeignBound where
  | ordinary (bound : TablePartitionBound)
  | hashOptions (values : List (Name × Nat))
  | listWithDefault (values : List (Option Expr))
  | rangeWithDefault (start finish : List (Option PartitionDatum))
  deriving Repr, BEq, Inhabited

inductive ForeignTableOrigin where
  | ordinary (parents : List ForeignRelationName)
  | partition (parent : ForeignRelationName) (bound : ForeignBound)
  deriving Repr, BEq, Inhabited

structure ForeignTableDefinition where
  target : ForeignRelationName
  guarded : Bool
  elements : List ForeignTableElement
  origin : ForeignTableOrigin
  server : Name
  options : List (Name × String)
  deriving Repr, BEq, Inhabited

inductive ForeignTableCommand (type : Type) where
  | define (written : ForeignTableDefinition)
  | create (schema : Option Name) (name : Name) (guarded : Bool) (fields : List (ForeignField type))
      (server : Name) (options : List (Name × String))
  | importSchema (remote : Name) (filter : ImportFilter) (server localSchema : Name) (options : List (Name × String))
  deriving Repr, BEq, Inhabited

inductive TableOrigin where
  | ordinary | typed (type : TableDefinitionRef) | partition (parent : TableDefinitionRef) (bound : TablePartitionBound)
  deriving Repr, BEq, Inhabited

inductive TableOnCommit where
  | drop | deleteRows | preserveRows
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Both partition and index element reductions distinguish a plain attribute
from an expression, even when the expression is a parenthesized column. -/
structure WrittenPartitionKey where
  term : IndexKeyTerm
  collation : Option (List Name)
  opclass : Option (List Name)
  deriving Repr, BEq, Inhabited

def WrittenPartitionKey.expr (key : WrittenPartitionKey) : Expr :=
  match key.term with | .column n => .column none n none | .expression e => e

structure CreateTableOptions where
  persistence : TablePersistence := .permanent
  origin : TableOrigin := .ordinary
  declarations : List CreateTableElement := []
  likeTable : Option (TableDefinitionRef × List (Bool × Name)) := none
  inherits : List TableDefinitionRef := []
  partitionBy : Option (Name × List WrittenPartitionKey) := none
  accessMethod : Option Name := none
  storage : List (Name × Option Name) := []
  writtenStorage : List RelationOption := []
  withoutOids : Bool := false
  onCommit : Option TableOnCommit := none
  tablespace : Option Name := none
  deriving Repr, BEq, Inhabited

structure CreateTable where
  name : Name
  ifNotExists : Bool := false
  columns : List Column
  constraints : List TableConstraint := []
  schema : Option Name := none
  options : CreateTableOptions := {}
  deriving Repr, BEq, Inhabited

inductive ColumnConstraintKind where
  | nullable | defaultValue | primaryKey | unique
  deriving Repr, BEq, DecidableEq, Inhabited

def Column.constraintKinds (col : Column) : List ColumnConstraintKind :=
  (if col.nullable.isSome then [.nullable] else []) ++
  (if col.defaultValue.isSome then [.defaultValue] else []) ++
  (if col.primaryKey then [.primaryKey] else []) ++ (if col.unique then [.unique] else [])

def TableRule.compactColumn? (r : TableRule) (col : Column) : Option (Column × ColumnConstraintKind) := do
  guard (r.name.isNone && r.attributes.isEmpty)
  match r.clause with
  | .nullable value =>
      guard col.nullable.isNone
      return ({col with nullable := some value}, .nullable)
  | .defaultValue value =>
      guard col.defaultValue.isNone
      return ({col with defaultValue := some value}, .defaultValue)
  | .key primary none .column index =>
      guard (index == {} && !(if primary then col.primaryKey else col.unique))
      if primary then return ({col with primaryKey := true}, .primaryKey)
      else return ({col with unique := true}, .unique)
  | _ => failure

/-- Recover the compact column representation for catalog consumers when ordered
declarations contain only unnamed, unadorned column constraints. -/
def CreateTable.compactDefinition? (query : CreateTable) : Option CreateTable := do
  if query.options == {} then return query
  let declarations := query.options.declarations
  guard ({query.options with declarations := []} == {})
  let originals := declarations.filterMap fun | .column col _ => some col | _ => none
  let keys := declarations.filterMap fun | .key key => some key | _ => none
  guard (originals == query.columns && keys == query.constraints &&
    originals.length + keys.length == declarations.length)
  let mut columns := []
  for declaration in declarations do
    if let .column initial rules := declaration then
      let mut col := initial
      for rule in rules do
        let (next, _) ← rule.compactColumn? col
        col := next
      columns := col :: columns
  return {query with options := {}, columns := columns.reverse}

inductive AlterAction where
  | addColumn (column : Column) (ifNotExists : Bool := false) (order : List ColumnConstraintKind := [])
  | dropColumn (name : Name) (ifExists : Bool := false) (cascade : Bool := false)
  | renameColumn (name newName : Name)
  | renameTable (newName : Name)
  | setType (name : Name) (type : DataType)
  | setNotNull (name : Name)
  | dropNotNull (name : Name)
  | setDefault (name : Name) (value : Expr)
  | dropDefault (name : Name)
  deriving Repr, BEq, Inhabited

inductive DiscardTarget where
  | all | temp | plans | sequences
  deriving Repr, BEq, DecidableEq, Inhabited

inductive UtilityStatement where
  | listen (channel : Name)
  | unlisten (channel : Option Name)
  | notify (channel : Name) (payload : Option String)
  | checkpoint
  | discard (target : DiscardTarget)
  deriving Repr, BEq, DecidableEq, Inhabited

structure PLLocalDecl where
  name : Name
  type : DataType
  constant : Bool := false
  notNull : Bool := false
  initializer : Option Expr := none
  deriving Repr, BEq, Inhabited

inductive PLConflict where
  | error | useVariable | useColumn
  deriving Repr, BEq, DecidableEq, Inhabited

inductive PLDirective where
  | variableConflict (mode : PLConflict)
  | invalidStrictParams (word : String)
  | printStrictParams (enabled : Bool)
  | dump
  deriving Repr, BEq, DecidableEq, Inhabited

def PLDirective.sql : PLDirective → String
  | .variableConflict mode => "#variable_conflict " ++ match mode with
    | .error => "error" | .useVariable => "use_variable" | .useColumn => "use_column"
  | .invalidStrictParams value => "#print_strict_params " ++ "\"" ++ value.replace "\"" "\"\"" ++ "\""
  | .printStrictParams enabled => "#print_strict_params " ++ (if enabled then "on" else "off")
  | .dump => "#option dump"

inductive PLCursorMotion where
  | next | prior | first | last
  | absolute (offset : Expr) | relative (offset : Expr)
  | many (forward : Bool) (count : Option Expr)
  deriving Repr, BEq, Inhabited

/-- A three-part destination stores its declaring block separately.
A two-part target keeps the written pair until lexical resolution. -/
structure PLLoopTarget where
  blockName : Option Name
  name : Name
  field : Option Name
  deriving Repr, BEq, DecidableEq, Inhabited

inductive PLCursorAction where
  | openCursor | openWith (actuals : List CallArgument) | closeCursor
  | fetch (motion : PLCursorMotion) (targets : List Name)
  | fetchFields (motion : PLCursorMotion) (targets : List (Name × Option Name))
  | fetchQualified (motion : PLCursorMotion) (targets : List PLLoopTarget)
  | move (motion : PLCursorMotion)
  deriving Repr, BEq, Inhabited

inductive PLSeverity where
  | debug | log | info | notice | warning | exception
  deriving Repr, BEq, DecidableEq, Inhabited

def PLSeverity.keyword : PLSeverity → String
  | .debug => "DEBUG" | .log => "LOG" | .info => "INFO"
  | .notice => "NOTICE" | .warning => "WARNING" | .exception => "EXCEPTION"

inductive PLRaiseOption where
  | errcode | message | detail | hint | column | constraint | datatype | table | schema
  deriving Repr, BEq, DecidableEq, Inhabited

def PLRaiseOption.keyword : PLRaiseOption → String
  | .errcode => "ERRCODE" | .message => "MESSAGE" | .detail => "DETAIL" | .hint => "HINT"
  | .column => "COLUMN" | .constraint => "CONSTRAINT" | .datatype => "DATATYPE"
  | .table => "TABLE" | .schema => "SCHEMA"

def PLRaiseOption.all : List PLRaiseOption :=
  [.errcode, .message, .detail, .hint, .column, .constraint, .datatype, .table, .schema]

inductive PLRaiseForm where
  | named (name : Name)
  | sqlstate (code : String)
  | format (message : String) (arguments : List Expr)
  | optionsOnly
  deriving Repr, BEq, Inhabited

inductive PLDiagnostic where
  | rowCount | context | routineOid | columnName | constraintName | datatype | message | tableName | schemaName | detail | hint | exceptionContext | sqlstate
  deriving Repr, BEq, Inhabited

def PLDiagnostic.keyword : PLDiagnostic → String
  | .rowCount => "row_count"
  | .context => "pg_context"
  | .routineOid => "pg_routine_oid"
  | .columnName => "column_name"
  | .constraintName => "constraint_name"
  | .datatype => "pg_datatype_name"
  | .message => "message_text"
  | .tableName => "table_name"
  | .schemaName => "schema_name"
  | .detail => "pg_exception_detail"
  | .hint => "pg_exception_hint"
  | .exceptionContext => "pg_exception_context"
  | .sqlstate => "returned_sqlstate"

def PLDiagnostic.all : List PLDiagnostic :=
  [.rowCount, .context, .routineOid, .columnName, .constraintName, .datatype, .message, .tableName, .schemaName, .detail, .hint, .exceptionContext, .sqlstate]

inductive PLCondition where
  | named (name : Name)
  | sqlstate (value : String)
  | others
  deriving Repr, BEq, DecidableEq, Inhabited

inductive WithBody where
  | query (value : Query)
  | insert (value : Insert)
  | update (value : Update)
  | delete (value : Delete)
  deriving Repr, BEq, Inhabited

structure ConstraintRef where
  name : Name
  schema : Option Name := none
  database : Option Name := none
  deriving Repr, BEq, DecidableEq, Inhabited

inductive IntoPersistence where | permanent | temporary | unlogged deriving Repr, BEq, Inhabited

structure SelectIntoTarget where
  persistence : IntoPersistence
  relation : ConstraintRef
  deriving Repr, BEq, Inhabited

/-- A positioned write applies its assignments to the current cursor row. -/
inductive LabelRoutineKind where | function | procedure | routine | aggregate deriving Repr, BEq, DecidableEq, Inhabited

def LabelRoutineKind.sql : LabelRoutineKind → String
  | .function => "FUNCTION" | .procedure => "PROCEDURE" | .routine => "ROUTINE" | .aggregate => "AGGREGATE"

inductive RenameArgumentMode where
  | unspecified | input | output | inout | variadic
  deriving Repr, BEq, Inhabited

structure RenameArgument where
  name : Option Name
  mode : RenameArgumentMode
  type : DataType
  deriving Repr, BEq, Inhabited

inductive TruncateInheritance where
  | descendants | explicitDescendants | only
  deriving Repr, BEq, DecidableEq, Inhabited

structure TruncateTarget where
  name : Name
  schema : Option Name := none
  database : Option Name := none
  inheritance : TruncateInheritance := .descendants
  deriving Repr, BEq, DecidableEq, Inhabited

inductive MaintenanceValue where
  | omitted
  | text (value : String)
  | integer (value : Int)
  | numeric (lexeme : String)
  deriving Repr, BEq, DecidableEq, Inhabited

structure MaintenanceOption where
  name : Name
  value : MaintenanceValue
  deriving Repr, BEq, DecidableEq, Inhabited

structure MaintenanceTarget where
  relation : ConstraintRef
  columns : List Name
  deriving Repr, BEq, DecidableEq, Inhabited

structure Maintenance where
  vacuum : Bool
  options : List MaintenanceOption
  targets : List MaintenanceTarget
  deriving Repr, BEq, DecidableEq, Inhabited

structure TruncateTable where
  first : TruncateTarget
  rest : List TruncateTarget := []
  restartIdentity : Bool := false
  cascade : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- PostgreSQL reloption_elem reused by view definitions and CREATE TABLE AS EXECUTE. -/
inductive ViewOptionValue where
  | identifier (name : Name)
  | string (value : String)
  | numeric (value : String)
  | operator (symbol : String)
  deriving Repr, BEq, DecidableEq, Inhabited

structure ViewOption where
  namespaceName : Option Name
  name : Name
  value : Option ViewOptionValue
  deriving Repr, BEq, DecidableEq, Inhabited

structure IntoDestination where
  target : ConstraintRef
  persistence : TablePersistence
  guarded : Bool
  aliases : List Name
  accessMethod : Option Name
  storage : List ViewOption
  withoutOids : Bool
  onCommit : Option TableOnCommit
  tablespace : Option Name
  deriving Repr, BEq, Inhabited

structure QueryInto where
  destination : IntoDestination
  materialized : Bool
  query : Query
  withData : Bool
  /-- A second INTO in the defining query survives raw parsing and fails analysis. -/
  innerInto : Option SelectIntoTarget := none
  deriving Repr, BEq, Inhabited

def SelectIntoTarget.destination (t : SelectIntoTarget) : IntoDestination :=
  ⟨t.relation, match t.persistence with | .permanent => .permanent | .temporary => .temporary | .unlogged => .unlogged,
    false, [], none, [], false, none, none⟩

/-- A PostgreSQL ExecuteStmt with an IntoClause. Storage options use the same
field representation as CREATE TABLE. -/
inductive MaterializationDDL where
  | create (materialized guarded : Bool) (schema : Option Name) (name : Name) (aliases : List Name)
      (query : Query) (withData : Bool)
  | refresh (concurrently : Bool) (schema : Option Name) (name : Name) (withData : Bool)
  deriving Repr, BEq, Inhabited

inductive ViewCheckOption where
  | cascaded | localCheck
  deriving Repr, BEq, DecidableEq, Inhabited

structure ViewDefinition where
  schema : Option Name
  name : Name
  aliases : List Name
  query : Query
  replace : Bool
  recursive : Bool
  persistence : TablePersistence
  options : List ViewOption
  checkOption : Option ViewCheckOption
  into : Option SelectIntoTarget := none
  deriving Repr, BEq, Inhabited

inductive ViewStatement where
  | define (definition : ViewDefinition)
  | create (schema : Option Name) (name : Name) (aliases : List Name) (query : Query)
  | drop (schema : Option Name) (name : Name) (ifExists cascade : Bool)
  deriving Repr, BEq, Inhabited

inductive RoutineMode where
  | input | output | inout | variadic
  deriving Repr, BEq, DecidableEq, Inhabited

structure RoutineArgument where
  name : Option Name
  type : DataType
  mode : RoutineMode := .input
  deriving Repr, BEq, Inhabited

inductive RoutineResult where
  | procedure | voidFunction | scalar (type : DataType) | setOf (element : DataType)
  | inferredOutput
  | table (columns : List (Name × DataType))
  deriving Repr, BEq, Inhabited

inductive TableLockMode where
  | accessShare | rowShare | rowExclusive | shareUpdateExclusive | share | shareRowExclusive | exclusive | accessExclusive
  deriving Repr, BEq, DecidableEq, Inhabited

def TableLockMode.sql : TableLockMode → String
  | .accessShare => "ACCESS SHARE" | .rowShare => "ROW SHARE" | .rowExclusive => "ROW EXCLUSIVE"
  | .shareUpdateExclusive => "SHARE UPDATE EXCLUSIVE" | .share => "SHARE"
  | .shareRowExclusive => "SHARE ROW EXCLUSIVE" | .exclusive => "EXCLUSIVE" | .accessExclusive => "ACCESS EXCLUSIVE"

inductive RebuildTarget where
  | index (ref : ConstraintRef) | table (ref : ConstraintRef)
  | schema (name : Name) | database (system : Bool) (name : Option Name)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive IndexMaintenance where
  | cluster (options : List MaintenanceOption) (relation : Option (ConstraintRef × Option Name))
  | reindex (options : List MaintenanceOption) (target : RebuildTarget)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ForeignOption where
  | explicitAdd (name : Name) (value : String)
  | add (name value : String) | set (name value : String) | drop (name : String)
  deriving Repr, BEq, DecidableEq, Inhabited

structure ForeignFunction where
  validator : Bool
  function : Option (List Name)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ForeignDDL where
  | wrapper (create : Bool) (name : Name) (functions : List ForeignFunction) (options : List ForeignOption)
  | serverCreate (name : Name) (ifNotExists : Bool) (kind version : Option String) (wrapper : Name) (options : List ForeignOption)
  | serverAlter (name : Name) (version : Option (Option String)) (options : List ForeignOption)
  | mappingCreate (role : SchemaRole) (server : Name) (ifNotExists : Bool) (options : List ForeignOption)
  | mappingAlter (role : SchemaRole) (server : Name) (options : List ForeignOption)
  | mappingDrop (role : SchemaRole) (server : Name) (ifExists : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive PrivilegeObjectKind where
  | table | sequence | database | schema | domain | typeName | language | tablespace | foreignServer | foreignWrapper
  deriving Repr, BEq, DecidableEq, Inhabited

def PrivilegeObjectKind.sql : PrivilegeObjectKind → String
  | .table => "TABLE" | .sequence => "SEQUENCE" | .database => "DATABASE" | .schema => "SCHEMA"
  | .domain => "DOMAIN" | .typeName => "TYPE" | .language => "LANGUAGE" | .tablespace => "TABLESPACE"
  | .foreignServer => "FOREIGN SERVER" | .foreignWrapper => "FOREIGN DATA WRAPPER"

structure AccessPrivilege where
  name : Name
  columns : List Name
  deriving Repr, BEq, DecidableEq, Inhabited

inductive PrivilegeSelection where
  | all (columns : List Name)
  | listed (privileges : List AccessPrivilege)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive PrivilegeTargets where
  | objects (kind : PrivilegeObjectKind) (refs : List ConstraintRef)
  | inSchemas (sequences : Bool) (schemas : List Name)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive PrivilegeEdit where
  | grant (grantOption : Bool)
  | revoke (optionOnly cascade : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

structure ObjectPrivileges where
  edit : PrivilegeEdit
  privileges : PrivilegeSelection
  targets : PrivilegeTargets
  grantees : List SchemaRole
  grantor : Option SchemaRole
  deriving Repr, BEq, DecidableEq, Inhabited

structure TablespaceOption where
  name : Name
  value : Option String
  optionNamespace : Option Name := none
  deriving Repr, BEq, DecidableEq, Inhabited

inductive TablespaceEdit where
  | create (owner : Option SchemaRole) (location : String) (options : List TablespaceOption)
  | options (reset : Bool) (fields : List TablespaceOption)
  | rename (newName : Name)
  | owner (role : SchemaRole)
  | drop (ifExists : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

structure TablespaceDDL where
  name : Name
  edit : TablespaceEdit
  deriving Repr, BEq, DecidableEq, Inhabited

inductive CommentKind where
  | table | view | materializedView | foreignTable | sequence | index | column | schema | database | tablespace | role
  deriving Repr, BEq, DecidableEq, Inhabited

def CommentKind.sql : CommentKind → String
  | .table => "TABLE" | .view => "VIEW" | .materializedView => "MATERIALIZED VIEW" | .foreignTable => "FOREIGN TABLE"
  | .sequence => "SEQUENCE" | .index => "INDEX" | .column => "COLUMN" | .schema => "SCHEMA" | .database => "DATABASE"
  | .tablespace => "TABLESPACE" | .role => "ROLE"

structure ConversionFunction where
  schema : Option Name
  name : Name
  arguments : Option (List DataType)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive LabelNamedKind where
  | table
  | sequence
  | view
  | materializedView
  | index
  | foreignTable
  | column
  | collation
  | conversion
  | statistics
  | tsParser
  | tsDictionary
  | tsTemplate
  | tsConfig
  | database
  | role
  | subscription
  | tablespace
  | accessMethod
  | eventTrigger
  | extension
  | fdw
  | language
  | publication
  | schema
  | server
  deriving Repr, BEq, DecidableEq, Inhabited

def LabelNamedKind.sql : LabelNamedKind → String
  | .table => "TABLE"
  | .sequence => "SEQUENCE"
  | .view => "VIEW"
  | .materializedView => "MATERIALIZED VIEW"
  | .index => "INDEX"
  | .foreignTable => "FOREIGN TABLE"
  | .column => "COLUMN"
  | .collation => "COLLATION"
  | .conversion => "CONVERSION"
  | .statistics => "STATISTICS"
  | .tsParser => "TEXT SEARCH PARSER"
  | .tsDictionary => "TEXT SEARCH DICTIONARY"
  | .tsTemplate => "TEXT SEARCH TEMPLATE"
  | .tsConfig => "TEXT SEARCH CONFIGURATION"
  | .database => "DATABASE"
  | .role => "ROLE"
  | .subscription => "SUBSCRIPTION"
  | .tablespace => "TABLESPACE"
  | .accessMethod => "ACCESS METHOD"
  | .eventTrigger => "EVENT TRIGGER"
  | .extension => "EXTENSION"
  | .fdw => "FOREIGN DATA WRAPPER"
  | .language => "LANGUAGE"
  | .publication => "PUBLICATION"
  | .schema => "SCHEMA"
  | .server => "SERVER"

/-- For a signed NumericOnly in an object address PostgreSQL passes float tokens
to oidin. An Integer token has the same result for all signed int32 values. -/
def largeObjectOidValue (token : String) : Except String Nat := do
  let digits := if token.startsWith "+" then (token.drop 1).toString else token
  let some n := digits.toInt? | throw "22P02"
  unless -2147483648 ≤ n && n < 4294967296 do throw "22003"
  return (n % 4294967296).toNat

structure RoutineTargetArg where
  name : Option Name
  mode : RenameArgumentMode
  type : RoutineTargetType
  deriving Repr, BEq, Inhabited

inductive LabelTarget where
  | writtenRoutine (kind : LabelRoutineKind) (path : List Name) (direct ordered : Option (List RoutineTargetArg))
  | named (kind : LabelNamedKind) (path : List Name)
  | routine (kind : LabelRoutineKind) (identity : ConversionFunction)
  | typeName (domain : Bool) (type : DataType) | writtenType (domain : Bool) (type : RoutineTargetType)
  | largeObject (oid : Nat) | writtenLargeObject (value : String)
  deriving Repr, BEq, Inhabited

structure SecurityLabel where
  provider : Option Name
  target : LabelTarget
  label : Option String
  deriving Repr, BEq, Inhabited

inductive OwnerTarget where
  | named (kind : LabelNamedKind) (path : List Name)
  | typeName (domain : Bool) (path : List Name)
  | routine (kind : LabelRoutineKind) (identity : ConversionFunction)
  | aggregate (identity : AggregateIdentity DataType)
  | operator (identity : OperatorIdentity DataType)
  | operatorGroup (isClass : Bool) (name : OpMemberRef) (method : Name)
  | largeObject (oid : Nat) | writtenLargeObject (value : String)
  deriving Repr, BEq, Inhabited

structure AlterOwner where
  target : OwnerTarget
  recipient : SchemaRole
  deriving Repr, BEq, Inhabited

inductive ExtensionOption where
  | schema (name : Name) | version (value : String) | cascade
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ExtensionEdit where
  | create (ifNotExists : Bool) (options : List ExtensionOption)
  | update (versions : List String)
  | member (add : Bool) (kind : CommentKind) (target : ConstraintRef)
  deriving Repr, BEq, DecidableEq, Inhabited

structure ExtensionDDL where
  name : Name
  edit : ExtensionEdit
  deriving Repr, BEq, DecidableEq, Inhabited

structure CommentOn where
  kind : CommentKind
  path : List Name
  text : Option String
  deriving Repr, BEq, DecidableEq, Inhabited

inductive DefaultPrivilegeKind where
  | tables | sequences | routines | types | schemas
  deriving Repr, BEq, DecidableEq, Inhabited

def DefaultPrivilegeKind.sql : DefaultPrivilegeKind → String
  | .tables => "TABLES" | .sequences => "SEQUENCES" | .routines => "ROUTINES" | .types => "TYPES" | .schemas => "SCHEMAS"

inductive DefaultPrivilegeScope where
  | schemas (names : List Name) | roles (names : List SchemaRole)
  deriving Repr, BEq, DecidableEq, Inhabited

structure DefaultPrivileges where
  scopes : List DefaultPrivilegeScope
  edit : PrivilegeEdit
  privileges : PrivilegeSelection
  kind : DefaultPrivilegeKind
  grantees : List SchemaRole
  deriving Repr, BEq, DecidableEq, Inhabited

inductive TransactionControl where
  | lockTable (first : TruncateTarget) (rest : List TruncateTarget) (mode : TableLockMode) (nowait : Bool)
  | setConstraints (targets : Option (ConstraintRef × List ConstraintRef)) (deferred : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

structure WithBinding where
  name : Name
  columns : List Name
  materialized : Option Bool
  body : WithBody
  deriving Repr, BEq, Inhabited

structure WithStatement where
  recursive : Bool
  bindings : List WithBinding
  body : WithBody
  deriving Repr, BEq, Inhabited

inductive DomainDefault where
  | integer (value : Int)
  | quoted (value : String)
  | null
  deriving Repr, BEq, DecidableEq, Inhabited

inductive DomainPredicate where
  | compare (op : ComparisonOp) (limit : Int)
  | isNull (negated : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive DomainClause where
  | defaultValue (value : DomainDefault)
  | nullability (notNull : Bool)
  | check (name : Name) (predicate : DomainPredicate)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive DomainAlter where
  | defaultValue (value : Option DomainDefault)
  | nullability (notNull : Bool)
  | addCheck (name : Name) (predicate : DomainPredicate) (notValid : Bool)
  | validate (name : Name)
  | dropCheck (name : Name) (ifExists cascade : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive CompositeAlter where
  | add (name : Name) (type : DataType)
  | drop (name : Name) (ifExists : Bool)
  | change (name : Name) (type : DataType)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive TypeDefinitionAction where
  | createDomain (base : DataType) (clauses : List DomainClause)
  | alterDomain (action : DomainAlter)
  | createComposite (fields : List (Name × DataType))
  | alterComposite (action : CompositeAlter) (cascade : Bool)
  | storage (setting : Name)
  deriving Repr, BEq, DecidableEq, Inhabited

structure TypeDefinition where
  schema : Option Name
  name : Name
  action : TypeDefinitionAction
  deriving Repr, BEq, DecidableEq, Inhabited

structure ExecuteInto where
  target : ConstraintRef
  persistence : TablePersistence
  guarded : Bool
  aliases : List Name
  accessMethod : Option Name
  storage : List ViewOption
  withoutOids : Bool
  onCommit : Option TableOnCommit
  tablespace : Option Name
  prepared : Name
  args : List Expr
  withData : Bool
  deriving Repr, BEq, Inhabited

def ExecuteInto.destination (c : ExecuteInto) : IntoDestination :=
  ⟨c.target,c.persistence,c.guarded,c.aliases,c.accessMethod,c.storage,c.withoutOids,c.onCommit,c.tablespace⟩

inductive CursorOption where
  | binary | scroll | noScroll | asensitive | insensitive
  deriving Repr, BEq, DecidableEq, Inhabited

structure CursorDeclaration where
  name : Name
  options : List CursorOption
  hold : Option Bool
  query : Query
  into : Option SelectIntoTarget := none
  deriving Repr, BEq, Inhabited

structure MutationRelation where
  path : List Name
  inheritance : TruncateInheritance
  alias : Option Name
  deriving Repr, BEq, Inhabited

inductive MutationFilter where
  | predicate (value : Expr)
  | currentOf (cursor : Name)
  deriving Repr, BEq, Inhabited

/-- PostgreSQL's ON CONFLICT arbiter uses the same index_elem production as CREATE INDEX. -/
abbrev ConflictElement := WrittenIndexKey

def WrittenIndexKey.expression (k : WrittenIndexKey) : Expr :=
  match k.term with | .column n => .column none n | .expression e => e

inductive WrittenConflictTarget where
  | constraint (name : Name)
  | index (keys : List ConflictElement) (predicate : Option Expr)
  deriving Repr, BEq, Inhabited

inductive WrittenConflictAction where
  | nothing
  | update (assignments : List MutationSet) (predicate : Option Expr)
  deriving Repr, BEq, Inhabited

structure WrittenInsert where
  target : MutationRelation
  columns : List MutationColumnTarget
  overriding : Option IdentityOverride
  source : InsertSource
  intoTarget : Option SelectIntoTarget
  conflict : Option (Option WrittenConflictTarget × WrittenConflictAction)
  returning : List SelectItem
  deriving Repr, BEq, Inhabited

structure MutationCTE where
  name : Name
  columns : List Name
  materialized : Option Bool
  search : Option (Bool × List Name × Name)
  cycle : Option (List Name × Name × Option (Expr × Expr) × Name)
  deriving Repr, BEq, Inhabited

/-- The recursive form keeps data-modifying CTEs and outer commands in separate
positions. PostgreSQL analysis imposes different placement rules on each. -/
inductive MutationTree where
  /-- The outer SELECT has its immediate FROM range stored separately. This
  preserves SQL admitted by the grammar but rejected during subquery analysis. -/
  | derivedRange (outer : Query) (child : MutationTree) (alias : Option Name) (columns : List Name) (lateral : Bool)
  | selectQuery (query : Query) (intoTarget : Option SelectIntoTarget)
  | insert (command : WrittenInsert)
  | update (target : MutationRelation) (assignments : List MutationSet) (source : Option From)
      (filter : Option MutationFilter) (returning : List SelectItem)
  | delete (target : MutationRelation) (source : Option From) (filter : Option MutationFilter) (returning : List SelectItem)
  | merge (target : MutationRelation) (source : From) (on : Expr) (clauses : List MergeWhen)
  | common (recursive : Bool) (bindings : List (MutationCTE × MutationTree)) (body : MutationTree)
  deriving Repr, BEq, Inhabited

/-- The non-SELECT alternatives of PostgreSQL's ExplainableStmt production.
Writable WITH can introduce SELECT or any of the three ordinary mutations. -/
inductive ExplainChild where
  | mutationTree (tree : MutationTree)
  | insert (cmd : Insert) | update (cmd : Update) | delete (cmd : Delete) | merge (cmd : Merge)
  | withStatement (cmd : WithStatement)
  | declare (cmd : CursorDeclaration)
  | executeInto (cmd : ExecuteInto)
  | queryInto (cmd : QueryInto)
  | selectInto (target : SelectIntoTarget) (query : Query)
  | materialization (cmd : MaterializationDDL)
  | execute (name : Name) (args : List Expr)
  deriving Repr, BEq, Inhabited

inductive CursorDirection where
  | forward (count : Option Int)
  | backward (count : Option Int)
  | absolute (row : Int)
  | relative (offset : Int)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive CursorCommand where
  | declare (definition : CursorDeclaration)
  | fetch (move : Bool) (direction : CursorDirection) (name : Name)
  | close (name : Option Name)
  deriving Repr, BEq, Inhabited

/-- Column predicates in the independently typed publication row-filter fragment. -/
inductive PublicationFilter where
  | xmlExists (column : Name) (xpath : String)
  | xmlDocument (column : Name) (negated : Bool)
  | flag (column : Name) (negated : Bool := false)
  | nullTest (column : Name) (negated : Bool := false)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive PublicationObject where
  /-- A grammar continuation that PostgreSQL cannot classify in its preceding context.
  A missing relation denotes the CURRENT_SCHEMA token. -/
  | invalidContinuation (target : Option TruncateTarget) (columns : List Name) (predicate : Option Expr)
  | table (target : TruncateTarget) (columns : List Name) (predicate : Option Expr)
  | schema (name : Option Name)
  deriving Repr, BEq, Inhabited

inductive ReplicationMembershipEdit where
  | add | set | drop
  deriving Repr, BEq, DecidableEq, Inhabited

structure ReplicationOption where
  name : Name
  value : Option String
  integer : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ReplicationDDL where
  | publicationCreate (name : Name) (allTables : Bool) (objects : List PublicationObject) (options : List ReplicationOption)
  | publicationOptions (name : Name) (options : List ReplicationOption)
  | publicationMembers (name : Name) (action : ReplicationMembershipEdit) (objects : List PublicationObject)
  | subscriptionCreate (name : Name) (connection : String) (publications : List Name) (options : List ReplicationOption)
  | subscriptionConnection (name : Name) (connection : String)
  | subscriptionMembers (name : Name) (action : ReplicationMembershipEdit) (publications : List Name) (options : List ReplicationOption)
  | subscriptionSkip (name : Name) (options : List ReplicationOption)
  | subscriptionOptions (name : Name) (options : List ReplicationOption)
  | subscriptionEnabled (name : Name) (enabled : Bool)
  | subscriptionRefresh (name : Name) (options : List ReplicationOption)
  | subscriptionDrop (name : Name) (ifExists : Bool) (cascade : Bool)
  deriving Repr, BEq, Inhabited

inductive CallModifier where
  | ordinary | all | distinct | star
  deriving Repr, BEq, Inhabited

structure ProcedureCall where
  schema : Option Name
  name : Name
  arguments : List Expr
  variadic : Bool := false
  /-- Source argument position, formal name and written assignment notation. -/
  namedArguments : List (Nat × Name × NamedArgumentNotation) := []
  modifier : CallModifier := .ordinary
  orderBy : List OrderBy := []
  deriving Repr, BEq, Inhabited

/-- SQL-standard routines can analyze relational commands. Utility statements
have syntactic identity even where PostgreSQL rejects an unquoted body. -/
inductive RoutineCommand where
  | procedureCall (cmd : ProcedureCall)
  | cursor (cmd : CursorCommand)
  | role (cmd : RoleDDL)
  | privileges (cmd : ObjectPrivileges)
  | maintenance (cmd : Maintenance)
  | replication (cmd : ReplicationDDL)
  | queryInto (cmd : QueryInto)
  | materialization (cmd : MaterializationDDL)
  | ordinary (cmd : WithBody)
  | intermediateReturn (expr : Expr)
  | merge (cmd : Merge)
  | withStatement (cmd : WithStatement)
  | explain (options : List ExplainOption) (query : Query)
  | explainCommand (options : List ExplainOption) (child : ExplainChild)
  | createTable (cmd : CreateTable)
  | alterTable (name : Name) (actions : List AlterAction)
  | dropTable (name : Name) (ifExists cascade : Bool)
  | utility (cmd : UtilityStatement)
  | guc (cmd : GucCommand)
  | transactionControl (cmd : TransactionControl)
  | transaction (cmd : TransactionStatement)
  | truncate (cmd : TruncateTable)
  deriving Repr, BEq, Inhabited

def RoutineCommand.ordinary? : RoutineCommand → Option WithBody
  | .ordinary cmd => some cmd
  | _ => none

inductive RoutineProperty where
  | volatility (level : Name)
  | strict (enabled : Bool)
  | security (definer : Bool)
  | leakproof (enabled : Bool)
  | parallelSafety (level : Name)
  | cost (literal : String)
  | rows (literal : String)
  | support (function : ConstraintRef)
  | config (edit : PersistentEdit)
  deriving Repr, BEq, Inhabited

inductive DroppedRelationKind where
  | table | index | sequence | view | materializedView | foreignTable
  deriving Repr, BEq, Inhabited

def DroppedRelationKind.sql : DroppedRelationKind → String
  | .table => "TABLE" | .index => "INDEX" | .sequence => "SEQUENCE" | .view => "VIEW" | .materializedView => "MATERIALIZED VIEW" | .foreignTable => "FOREIGN TABLE"

inductive RenameAttachment where
  | rule | trigger | policy
  deriving Repr, BEq, Inhabited

/-- Namespace use for the catalog-object variants of PostgreSQL DropStmt. -/
def LabelNamedKind.dropScope? : LabelNamedKind → Option Bool
  | .collation | .conversion | .statistics | .tsConfig | .tsDictionary | .tsParser | .tsTemplate => some true
  | .schema | .language | .accessMethod | .eventTrigger | .publication | .server | .fdw => some false
  | _ => none

inductive ObjectRemovalTargets where
  | types (domain : Bool) (names : List RoutineTargetType)
  | extensions (names : List Name)
  | named (kind : LabelNamedKind) (paths : List (List Name))
  | attached (kind : RenameAttachment) (table : List Name) (name : Name)
  | relations (kind : DroppedRelationKind) (concurrently : Bool) (paths : List (List Name))
  deriving Repr, BEq, Inhabited

structure ObjectRemoval where
  targets : ObjectRemovalTargets
  ifExists : Bool
  cascade : Bool
  deriving Repr, BEq, Inhabited

inductive RoutineTypePosition where
  | argument (index : Nat)
  | result
  | tableColumn (index : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- AS takes one source literal, or an object file and link symbol. -/
structure RoutineSource where
  first : String
  second : Option String := none
  deriving Repr, BEq, Inhabited

inductive RoutineClause where
  | language (name : Name)
  | source (value : RoutineSource)
  | property (value : RoutineProperty)
  | transforms (types : List DataType)
  | writtenTransforms (types : List RoutineTargetType)
  | window
  deriving Repr, BEq, Inhabited

inductive DroppedRoutineKind where
  | function | procedure | routine
  deriving Repr, BEq, DecidableEq, Inhabited

inductive AlterIdentity where
  | relation (kind : CommentKind) (target : TruncateTarget) (ifExists : Bool)
  | routine (kind : DroppedRoutineKind) (identity : ConversionFunction)
  | trigger (name : Name) (relation : ConstraintRef)
  deriving Repr, BEq, Inhabited

inductive ObjectAlteration where
  | setSchema (destination : Name)
  | extensionDependency (remove : Bool) (extensionName : Name)
  deriving Repr, BEq, DecidableEq, Inhabited

structure AlterRoutineProperties where
  kind : DroppedRoutineKind
  identity : ConversionFunction
  properties : List RoutineProperty
  deriving Repr, BEq, Inhabited

structure AlterObject where
  target : AlterIdentity
  action : ObjectAlteration
  deriving Repr, BEq, Inhabited

structure DropRoutine where
  kind : DroppedRoutineKind
  schema : Option Name
  name : Name
  types : List DataType
  ifExists : Bool
  cascade : Bool
  deriving Repr, BEq, Inhabited

inductive PreparedBody where
  | query (q : Query)
  | mutation (tree : MutationTree)
  | selectInto (target : SelectIntoTarget) (q : Query)
  deriving Repr, BEq, Inhabited

instance : Coe Query PreparedBody := ⟨PreparedBody.query⟩

structure PreparedQuery where
  name : Name
  types : List DataType
  body : PreparedBody
  /-- SQL parameter declarations with expression typmods. The prepared signature stores OIDs. -/
  writtenTypes : List RoutineTargetType := []
  deriving Repr, BEq, Inhabited

inductive PreparedCommand where
  | prepare (definition : PreparedQuery)
  | execute (name : Name) (arguments : List Expr)
  | deallocate (name : Option Name)
  deriving Repr, BEq, Inhabited

structure CreateAssertion where
  name : Name
  remainingNames : List Name
  condition : Expr
  attributes : List AssertionAttribute
  deriving Repr, BEq, Inhabited

inductive StatisticsElement where
  | column (name : Name)
  | expression (value : Expr)
  deriving Repr, BEq, Inhabited

structure StatisticsSample where
  method : List Name
  arguments : List Expr
  repeatable : Option Expr
  deriving Repr, BEq, Inhabited

inductive StatisticsSource where
  | ordinary (source : From)
  | relation (target : TruncateTarget) (alias : Option Name) (columns : List Name) (sample : Option StatisticsSample)
  | grouped (source : StatisticsSource) (alias : Name) (columns : List Name)
  | join (kind : JoinKind) (left right : StatisticsSource) (condition : JoinCondition)
  deriving Repr, BEq, Inhabited

inductive StatisticsDDL where
  | createSources (name : List Name) (ifNotExists : Bool) (kinds : List Name)
      (elements : List StatisticsElement) (sources : List StatisticsSource)
  | create (name : List Name) (ifNotExists : Bool) (kinds : List Name)
      (elements : List StatisticsElement) (source : From)
  | alter (name : List Name) (ifExists : Bool) (target : Int)
  deriving Repr, BEq, Inhabited

inductive PolicyCommand where | all | select | insert | update | delete
  deriving Repr, BEq, Inhabited

structure PolicyDDL where
  name : Name
  schema : Option Name
  table : Name
  /-- CREATE carries permissiveness and command; ALTER retains both catalog fields. -/
  definition : Option (Bool × PolicyCommand)
  roles : Option (List SchemaRole)
  usingExpr : Option Expr
  checkExpr : Option Expr
  deriving Repr, BEq, Inhabited

inductive CopyEndpoint where
  | stdin | stdout | file (path : String) | program (command : String)
  deriving Repr, BEq, Inhabited


inductive CopySubject where
  | selectInto (persistence : IntoPersistence) (target : ConstraintRef) (query : Query)
  | relation (id : ConstraintRef) (columns : List Name)
  | statement (body : WithBody)
  | merge (command : Merge)
  | mutation (tree : MutationTree)
  deriving Repr, BEq, Inhabited

inductive CopyValue where
  | scalar (value : MaintenanceValue)
  | all
  | names (values : List String)
  deriving Repr, BEq, Inhabited

structure CopyCommand where
  subject : CopySubject
  fromInput : Bool
  endpoint : CopyEndpoint
  options : List (Name × CopyValue)
  predicate : Option Expr
  deriving Repr, BEq, Inhabited

inductive MappingEdit where
  | assign (override : Bool) (tokens : List Name) (dicts : List ConstraintRef)
  | replace (tokens : List Name) (old new : ConstraintRef)
  | drop (ifExists : Bool) (tokens : List Name)
  deriving Repr, BEq, Inhabited

inductive TextSearchEdit where
  | dictionary (target : ConstraintRef) (changes : List (Name × MaintenanceValue))
  | configuration (target : ConstraintRef) (edit : MappingEdit)
  deriving Repr, BEq, Inhabited

inductive HandlerDDL where
  | language (replace trusted : Bool) (name : Name) (call : ConstraintRef) (inlineFn validator : Option ConstraintRef)
  | accessMethod (table : Bool) (name : Name) (handler : ConstraintRef)
  | conversion (preferred : Bool) (name : ConstraintRef) (source target : String) (handler : ConstraintRef)
  deriving Repr, BEq, Inhabited

inductive TriggerTiming where | before | after | insteadOf deriving Repr, BEq, Inhabited
inductive TriggerEvent where
  | insert | delete | truncate | update (columns : List Name)
  deriving Repr, BEq, Inhabited

structure TriggerTransition where
  old : Bool
  table : Bool
  name : Name
  deriving Repr, BEq, Inhabited

inductive TriggerWhen where
  | expression (predicate : Expr)
  | rowNull (old negated : Bool)
  | compareRows (oldFirst notDistinct : Bool)
  deriving Repr, BEq, Inhabited

structure TriggerDefinition where
  name : Name
  relation : ConstraintRef
  replace : Bool
  constraint : Bool
  timing : TriggerTiming
  rowLevel : Bool
  events : List TriggerEvent
  transitions : List TriggerTransition
  fromRelation : Option ConstraintRef
  attributes : List AssertionAttribute
  condition : Option TriggerWhen
  function : ConstraintRef
  arguments : List String
  deriving Repr, BEq, Inhabited

inductive RelationCommandKind where
  | table | index | sequence | view | materializedView | foreignTable
  deriving Repr, BEq, Inhabited

inductive RenameMember where
  | relation | column (old : Name) | constraint (old : Name)
  deriving Repr, BEq, Inhabited

inductive RenameTarget where
  | writtenRoutine (kind : LabelRoutineKind) (path : List Name) (direct ordered : Option (List RoutineTargetArg))
  | catalog (target : OwnerTarget)
  | routine (kind : LabelRoutineKind) (names : List Name)
      (arguments ordered : Option (List RenameArgument))
  | relation (kind : RelationCommandKind) (ifExists : Bool) (target : TruncateTarget) (member : RenameMember)
  | attached (kind : RenameAttachment) (ifExists : Bool) (relation : List Name) (old : Name)
  | typeMember (domain : Bool) (type : List Name) (old : Name) (cascade : Bool)
  deriving Repr, BEq, Inhabited

structure RoutineTarget where
  path : List Name
  arguments : Option (List RoutineTargetArg)
  indirection : List RoutineNameStep := []
  deriving Repr, BEq, Inhabited

inductive ExtendedPrivilegeTargets where
  | routines (kind : DroppedRoutineKind) (targets : List RoutineTarget)
  | routinesInSchemas (kind : DroppedRoutineKind) (schemas : List Name)
  | parameters (paths : List (List Name))
  | largeObjects (oids : List String)
  deriving Repr, BEq, Inhabited

structure ExtendedPrivileges where
  edit : PrivilegeEdit
  privileges : PrivilegeSelection
  targets : ExtendedPrivilegeTargets
  grantees : List SchemaRole
  grantor : Option SchemaRole
  deriving Repr, BEq, Inhabited

inductive OperatorFamilyMember where
  | operator (number : Nat) (name : List Name) (arguments : Option (Option RoutineTargetType × Option RoutineTargetType))
      (orderBy : Option (List Name))
  | support (number : Nat) (associated : Option (List RoutineTargetType)) (routine : RoutineTarget)
  | storage (type : RoutineTargetType)
  deriving Repr, BEq, Inhabited

inductive OperatorFamilyChange where
  | drop (isClass ifExists cascade : Bool)
  | createFamily
  | createClass (defaultClass : Bool) (input : RoutineTargetType) (family : Option (List Name)) (members : List OperatorFamilyMember)
  | add (members : List OperatorFamilyMember)
  | remove (members : List (DropFamilyItem RoutineTargetType))
  deriving Repr, BEq, Inhabited

structure OperatorFamilyDefinition where
  name : List Name
  method : Name
  change : OperatorFamilyChange
  deriving Repr, BEq, Inhabited

inductive CastMethod where
  | inout | binary | function (identity : RoutineTarget)
  deriving Repr, BEq, Inhabited

inductive CastContext where
  | explicit | assignment | implicit
  deriving Repr, BEq, Inhabited

inductive ConversionDDL where
  | createCast (source target : RoutineTargetType) (method : CastMethod) (context : CastContext)
  | dropCast (guarded : Bool) (source target : RoutineTargetType) (cascade : Bool)
  | createTransform (replace : Bool) (type : RoutineTargetType) (language : Name) (fromSql toSql : Option RoutineTarget)
  | dropTransform (guarded : Bool) (type : RoutineTargetType) (language : Name) (cascade : Bool)
  deriving Repr, BEq, Inhabited

structure RoutineRemoval where
  kind : DroppedRoutineKind
  first : RoutineTarget
  rest : List RoutineTarget
  ifExists : Bool
  cascade : Bool
  deriving Repr, BEq, Inhabited

def DropRoutine.asRemoval (c : DropRoutine) : RoutineRemoval :=
  ⟨c.kind,⟨c.schema.toList ++ [c.name],some (c.types.map fun t => ⟨none,.unspecified,.named ⟨t,false,false,[]⟩⟩),[]⟩,[],c.ifExists,c.cascade⟩

def RoutineRemoval.legacy? (c : RoutineRemoval) : Option DropRoutine := do
  guard (c.rest.isEmpty && c.first.indirection.isEmpty)
  let (schema,name) ← match c.first.path with | [n] => some (none,n) | [s,n] => some (some s,n) | _ => none
  let types ← (← c.first.arguments).mapM fun a => do
    guard (a.name.isNone && a.mode == .unspecified)
    let .named t := a.type | none
    guard (!t.setOf && !t.arrayKeyword && t.bounds.all Option.isNone)
    return {t.base with name := t.bounds.foldl (fun n _ => .array n) t.base.name}
  return ⟨c.kind,schema,name,types,c.ifExists,c.cascade⟩

structure WrittenOperatorIdentity where
  path : List Name
  left : Option RoutineTargetType
  right : Option RoutineTargetType
  deriving Repr, BEq, Inhabited

/-- Object identities shared by COMMENT and ALTER EXTENSION membership. -/
inductive ObjectReference where
  | named (kind : LabelNamedKind) (path : List Name)
  | routine (kind : LabelRoutineKind) (path : List Name) (direct ordered : Option (List RenameArgument))
  | writtenRoutine (kind : LabelRoutineKind) (path : List Name) (direct ordered : Option (List RoutineTargetArg))
  | typeName (domain : Bool) (type : RoutineTargetType)
  | writtenOperator (id : WrittenOperatorIdentity)
  | operator (id : OperatorIdentity DataType)
  | shortOperator (ref : OpMemberRef) (onlyType : DataType)
  | operatorGroup (isClass : Bool) (ref : OpMemberRef) (method : Name)
  | attached (catalog : RenameAttachment) (parent : List Name) (name : Name)
  | constraint (domain : Bool) (parent : List Name) (name : Name)
  | largeObject (oid : String)
  | cast (source target : RoutineTargetType)
  | transform (type : RoutineTargetType) (language : Name)
  deriving Repr, BEq, Inhabited

/-- ALTER TYPE/DOMAIN uses any_name, whose final identifier is a catalog spelling. -/
inductive SchemaMoveTarget where
  | typePath (domain : Bool) (path : List Name)
  | catalog (target : ObjectReference)
  deriving Repr, BEq, Inhabited

structure SchemaMove where
  target : SchemaMoveTarget
  destination : Name
  deriving Repr, BEq, Inhabited

inductive CatalogObjectCommand where
  | comment (target : ObjectReference) (value : Option String)
  | extensionMember (name : Name) (add : Bool) (target : ObjectReference)
  deriving Repr, BEq, Inhabited

inductive RenameCommand where
  | rename (target : RenameTarget) (fresh : Name)
  | reservedRole (form : RoleAlias) (old fresh : SchemaRole)
  deriving Repr, BEq, Inhabited

inductive TriggerSelection where | named (n : Name) | all | user deriving Repr, BEq, Inhabited
inductive ReplicaIdentity where | standard | nothing | full | index (n : Name) deriving Repr, BEq, Inhabited
inductive StatisticColumn where | named (n : Name) | numbered (ordinal : Nat) deriving Repr, BEq, Inhabited

inductive RelationSetting where
  | trigger (sel : TriggerSelection) (mode : EventEnable)
  | rule (n : Name) (mode : EventEnable)
  | rowSecurity (force enabled : Bool)
  | replicaIdentity (identity : ReplicaIdentity)
  | withoutOids
  | logged (enabled : Bool)
  | statistics (column : StatisticColumn) (target : Int)
  | storage (column : Name) (strategy : Option Name)
  | compression (column : Name) (method : Option Name)
  deriving Repr, BEq, Inhabited

structure AlterRelationSettings where
  kind : RelationCommandKind
  ifExists : Bool
  relation : TruncateTarget
  settings : List RelationSetting
  deriving Repr, BEq, Inhabited

/-- Definition arguments retain the distinction between SQL keywords, quoted
identifiers, string constants, numeric literals and operator spellings. -/
structure CreateIndexDefinition where
  unique : Bool
  concurrently : Bool
  ifNotExists : Bool
  name : Option Name
  target : TruncateTarget
  method : Option Name
  keys : List WrittenIndexKey
  includes : List WrittenIndexKey
  nullsNotDistinct : Option Bool
  storage : List IndexParameter
  tablespace : Option Name
  predicate : Option Expr
  deriving Repr, BEq, Inhabited

structure WrittenAggregateIdentity where
  path : List Name
  direct : List RoutineTargetArg
  ordered : Option (List RoutineTargetArg)
  deriving Repr, BEq, Inhabited

structure WrittenOperatorAlter where
  target : WrittenOperatorIdentity
  options : List DefinitionOption
  deriving Repr, BEq, Inhabited

abbrev WrittenOperatorObjectDDL :=
  OperatorObjectDDL DataType WrittenOperatorAlter WrittenAggregateIdentity WrittenOperatorIdentity

inductive BaseTypeEdit where
  | shell
  | define (options : List DefinitionOption)
  | settings (options : List DefinitionOption)
  deriving Repr, BEq, Inhabited

structure BaseTypeDDL where
  target : List Name
  edit : BaseTypeEdit
  deriving Repr, BEq, Inhabited

inductive AggregateDeclaration where
  | legacy
  | arguments (direct : List RoutineTargetArg) (ordered : Option (List RoutineTargetArg))
  deriving Repr, BEq, Inhabited

inductive CallableDefinition where
  | aggregate (replace : Bool) (name : List Name) (arguments : AggregateDeclaration) (options : List DefinitionOption)
  | operator (name : List Name) (options : List DefinitionOption)
  deriving Repr, BEq, Inhabited

/-- The six statement families allowed by gram.y's schema_stmt. -/
inductive SchemaElement where
  | table (command : CreateTable)
  | index (command : CreateIndex)
  | indexDefinition (command : CreateIndexDefinition)
  | sequence (command : SequenceDDL)
  | trigger (command : TriggerDefinition)
  | grant (command : ObjectPrivileges)
  | extendedGrant (command : ExtendedPrivileges)
  | view (definition : ViewDefinition)
  deriving Repr, BEq, Inhabited

structure CompositeAttributeDefinition where
  name : Name
  type : RoutineTargetType
  collation : Option (List Name)
  deriving Repr, BEq, Inhabited

inductive CompositeAttributeEdit where
  | add (field : CompositeAttributeDefinition)
  | drop (name : Name) (ifExists : Bool)
  | change (field : CompositeAttributeDefinition)
  deriving Repr, BEq, Inhabited

structure CompositeAttributeCommand where
  edit : CompositeAttributeEdit
  cascade : Bool
  deriving Repr, BEq, Inhabited

inductive StructuredTypeDDL where
  | range (name : List Name) (options : List DefinitionOption)
  | composite (name : List Name) (columns : List CompositeAttributeDefinition)
  | alterComposite (name : List Name) (commands : List CompositeAttributeCommand)
  deriving Repr, BEq, Inhabited

inductive SearchDefinitionKind where
  | parser | dictionary | template | configuration
  deriving Repr, BEq, DecidableEq, Inhabited

def SearchDefinitionKind.sql : SearchDefinitionKind → String
  | .parser => "PARSER" | .dictionary => "DICTIONARY" | .template => "TEMPLATE" | .configuration => "CONFIGURATION"

inductive CollationSource where
  | copy (source : List Name)
  | options (values : List DefinitionOption)
  deriving Repr, BEq, Inhabited

structure CreateCollation where
  name : List Name
  ifNotExists : Bool
  source : CollationSource
  deriving Repr, BEq, Inhabited

structure SearchDefinition where
  kind : SearchDefinitionKind
  name : List Name
  options : List DefinitionOption
  deriving Repr, BEq, Inhabited

inductive WrittenDomainClause where
  | rule (value : TableRule)
  | key (name : Option Name) (primary : Bool) (nullsDistinct : Option Bool)
      (target : DomainKeyTarget) (attributes : List AssertionAttribute)
      (includes : List Name := []) (tablespace : Option Name := none) (options : List RelationOption := [])
  deriving Repr, BEq, Inhabited

inductive WrittenDomainEdit where
  | create (base : RoutineTargetType) (clauses : List WrittenDomainClause)
  | setDefault (value : Expr)
  | add (constraint : WrittenDomainClause)
  | alter (action : DomainAlter)
  deriving Repr, BEq, Inhabited

structure WrittenDomain where
  path : List Name
  edit : WrittenDomainEdit
  deriving Repr, BEq, Inhabited

inductive ColumnIdentityEdit where
  | generated (always : Bool)
  | restart (value : Option Int) | numericRestart (literal : String)
  | numericLiteral (kind : SequenceNumberKind) (literal : String)
  | logged (enabled : Bool) | sequenceName (path : List Name)
  | increment (value : Int) | start (value : Int) | cache (value : Int)
  | minimum (value : Option Int) | maximum (value : Option Int) | cycle (value : Bool)
  deriving Repr, BEq, Inhabited

inductive RelationConstraint where
  | check (rule : TableRule)
  | key (name : Option Name) (primary : Bool) (nullsDistinct : Option Bool)
      (target : DomainKeyTarget) (includes : List Name) (attributes : List AssertionAttribute)
      (options : List RelationOption := []) (tablespace : Option Name := none)
  | foreignKey (name : Option Name) (columns : List Name) (target : ForeignRelationName)
      (keys : List Name) (matchType : Option ForeignKeyMatch) (actions : List (Bool × ReferenceAction))
      (attributes : List AssertionAttribute)
  | exclusion (name method : Option Name) (elements : List (WrittenIndexKey × ExpressionOperator)) (index : ConstraintIndexOptions)
      (predicate : Option Expr) (attributes : List AssertionAttribute)
  deriving Repr, BEq, Inhabited

inductive RelationAlterStep where
  | logged (enabled : Bool)
  | cluster (index : Option Name)
  | inherit (add : Bool) (parent : ForeignRelationName)
  | ofType (type : Option (List Name))
  | column (ifNotExists : Bool) (definition : ForeignTableElement)
  | changeType (name : Name) (type : RoutineTargetType) (collation : Option (List Name)) (usingExpr : Option Expr)
  | dropExpression (name : Name) (ifExists : Bool)
  | addIdentity (name : Name) (always : Bool) (options : List ColumnIdentityEdit)
  | changeIdentity (name : Name) (options : List ColumnIdentityEdit)
  | dropIdentity (name : Name) (ifExists : Bool)
  | statistics (column : StatisticColumn) (target : Int)
  | setting (value : RelationSetting)
  | reloptions (column : Option Name) (reset : Bool) (options : List RelationOption)
  | foreignOptions (column : Option Name) (options : List ForeignOption)
  | constraint (constraint : RelationConstraint)
  | alterConstraint (name : Name) (attributes : List AssertionAttribute)
  | validateConstraint (name : Name)
  | dropConstraint (name : Name) (ifExists cascade : Bool)
  | attach (child : ForeignRelationName) (bound : Option ForeignBound)
  | detach (child : ForeignRelationName) (concurrently finalize : Bool)
  | owner (target : SchemaRole)
  | accessMethod (name : Name)
  | tablespace (name : Name)
  | legacy (action : AlterAction)
  deriving Repr, BEq, Inhabited

inductive RelationAlterTarget where
  | relation (guarded : Bool) (inheritance : TruncateInheritance) (name : ForeignRelationName) (steps : List RelationAlterStep)
  | allInTablespace (source : Name) (roles : List SchemaRole) (target : Name) (nowait : Bool)
  deriving Repr, BEq, Inhabited

structure RelationAlteration where
  kind : RelationCommandKind
  target : RelationAlterTarget
  deriving Repr, BEq, Inhabited

structure PLRoutineHeader where
  name : Name
  schema : Option Name
  arguments : List RoutineArgument
  result : RoutineResult
  replace : Bool := false
  properties : List RoutineProperty := []
  /-- For an anchored position its DataType names the relation, and this
      selector names the attribute in PostgreSQL's relation.column%TYPE. -/
  typeColumns : List (RoutineTypePosition × Name) := []
  writtenTypes : List (RoutineTypePosition × RoutineTargetType) := []
  defaults : List (Nat × Expr) := []
  deriving Repr, BEq, Inhabited

inductive PLTableCommand where
  | create (cmd : CreateTable)
  | drop (name : Name) (ifExists cascade : Bool)
  deriving Repr, BEq, Inhabited

structure PLKeyConstraint where
  table : TableDefinitionRef
  label : Option Name
  key : TableConstraint
  deriving Repr, BEq, Inhabited

/-- SQL-language bodies embedded in a PL/pgSQL utility. Relational
commands use RoutineCommand.ordinary, just as in mixed top-level bodies.
A quoted body and SQL-standard RETURN have different binding times. -/
inductive SQLRoutineBody where
  | quoted (commands : List RoutineCommand)
  | directReturn (value : Expr)
  | atomic (commands : List RoutineCommand) (finalReturn : Option Expr)
  deriving Repr, BEq, Inhabited

inductive PLSQLStatement where
  | privileges (command : ObjectPrivileges)
  | tablespace (command : TablespaceDDL)
  /-- An external routine carries its typed signature and ordered clauses.
      Its AS strings denote link identities. No code is loaded by parsing. -/
  | linkRoutine (header : PLRoutineHeader) (clauses : List RoutineClause)
  | conversion (command : ConversionDDL)
  /-- The outer utility parses, but the embedded command has no PostgreSQL SQL derivation. -/
  | rejectedSQL (source : String)
  | deallocate (name : Option Name)
  | dropView (schema : Option Name) (name : Name) (ifExists cascade : Bool)
  | foreignTable (command : ForeignTableCommand DataType)
  | extension (command : ExtensionDDL)
  | callable (command : CallableDefinition)
  | catalog (command : CatalogObjectCommand)
  | view (definition : ViewDefinition)
  | index (command : CreateIndex)
  | key (constraint : PLKeyConstraint)
  | table (command : PLTableCommand)
  | truncate (command : TruncateTable)
  | maintenance (command : Maintenance)
  | queryInto (command : QueryInto)
  | materialization (command : MaterializationDDL)
  | merge (command : Merge)
  | alterTable (name : Name) (actions : List AlterAction)
  | setting (command : GucCommand)
  | sqlRoutine (header : PLRoutineHeader) (body : SQLRoutineBody)
  deriving Repr, BEq, Inhabited

structure PLRoutineComment where
  kind : LabelRoutineKind
  path : List Name
  arguments : Option (List RenameArgument)
  ordered : Option (List RenameArgument)
  value : Option String
  deriving Repr, BEq, Inhabited

/-- Additional clauses on a cursor-positioned statement. The source belongs
before CURRENT OF. RETURNING and the PL destination follow the cursor name. -/
structure PLPositionedClauses where
  inheritance : TruncateInheritance := .descendants
  source : Option From := none
  returning : List SelectItem := []
  into : Option (Bool × List (Name × Option Name)) := none
  deriving Repr, BEq, Inhabited

inductive PLPositionedWrite where
  | update (schema : Option Name) (table : Name) (alias : Option Name) (assignments : List Assignment)
  | delete (schema : Option Name) (table : Name) (alias : Option Name)
  | updateRows (schema : Option Name) (table : Name) (alias : Option Name) (assignments : List Assignment)
      (clauses : PLPositionedClauses)
  | deleteRows (schema : Option Name) (table : Name) (alias : Option Name) (clauses : PLPositionedClauses)
  deriving Repr, BEq, Inhabited

def PLPositionedWrite.clauses : PLPositionedWrite → PLPositionedClauses
  | .updateRows _ _ _ _ c | .deleteRows _ _ _ c => c
  | .update .. | .delete .. => {}

def PLPositionedWrite.command (write : PLPositionedWrite) (withReturning : Bool := true) : WithBody :=
  let returning := if withReturning then write.clauses.returning else []
  match write with
  | .update schema table alias assignments | .updateRows schema table alias assignments _ =>
    .update {schema,table,alias,assignments,returning,fromSource := write.clauses.source}
  | .delete schema table alias | .deleteRows schema table alias _ =>
    .delete {schema,table,alias,returning,usingSource := write.clauses.source}

/-- A parsed literal and a runtime expression have different static obligations.
The parsed form stores its SQL AST as the single source for canonical SQL. -/
inductive PLCommand where
  | template (body : WithBody)
  | runtime (expression : Expr)
  /-- At least two commands. EXECUTE INTO observes only the last descriptor. -/
  | batch (first : WithBody) (middle : List WithBody) (last : WithBody)
  deriving Repr, BEq, Inhabited

inductive PLRowSource where
  /-- Rich mutation sources shared by record loops, cursor declarations and OPEN FOR. -/
  | mutationRows (tree : MutationTree)
  | withCommand (command : WithStatement)
  | setting (showCommand : GucCommand)
  | statement (command : WithBody)
  | plan (options : List ExplainOption) (query : Query)
  | dynamic (command : PLCommand) (arguments : List Expr)
  deriving Repr, BEq, Inhabited

inductive PLQualifiedCursor where
  | action (command : PLCursorAction)
  | openFor (scroll : Option Bool) (source : PLRowSource)
  deriving Repr, BEq, Inhabited

/-- A cursor parameter may inherit a local type, a column type, or a
relation descriptor. Keep the reference until declaration scope is known. -/
inductive PLCursorType where
  | ordinary (type : DataType)
  | typeRef (parts : List Name)
  | rowType (schema : Option Name) (table : Name)
  deriving Repr, BEq, Inhabited

inductive PLDeclaration where
  | misplacedLabel (label : Name)
  /-- Distinct declaration syntax preserves array extents and PL query-expression defaults. -/
  | specified (name : Name) (type : ObjectTypeName) (collation : Option (List Name)) (constant notNull : Bool) (initial : Option (Expr ⊕ Query))
  | aliasVar (name : Name) (target : List Name)
  | rowType (name : Name) (schema : Option Name) (table : Name)
  | recordVar (name : Name)
  | scalar (decl : PLLocalDecl)
  | typeRef (name : Name) (parts : List Name) (constant notNull : Bool) (initializer : Option Expr) (collation : Option (List Name) := none)
  | cursorStatement (name : Name) (scroll : Option Bool) (source : PLRowSource) (formals : List (Name × DataType))
  | cursor (name : Name) (scroll : Option Bool) (query : Query) (formals : List (Name × DataType) := [])
  | rowSpecified (name : Name) (schema : Option Name) (table : Name)
      (collation : Option (List Name)) (constant notNull : Bool) (initial : Option (Expr ⊕ Query))
  | anchoredCursor (name : Name) (scroll : Option Bool) (source : PLRowSource)
      (formals : List (Name × PLCursorType))
  deriving Repr, BEq, Inhabited

instance : Coe PLLocalDecl PLDeclaration := ⟨PLDeclaration.scalar⟩
instance : Coe (List PLLocalDecl) (List PLDeclaration) := ⟨List.map PLDeclaration.scalar⟩

inductive PLDestination where
  | intoFields (strict : Bool) (targets : List (Name × Option Name))
  | qualifiedInto (strict : Bool) (targets : List PLLoopTarget)
  | discard | into (strict : Bool) (targets : List Name) | returnRows
  deriving Repr, BEq, Inhabited

mutual
  /-- A sequence inside a PL/pgSQL block. IF and nested blocks keep their own
  statement sequences; RETURN retains following source statements for checking. -/
  inductive PLProgram where
    | done
    | namedBlock (label : Name) (decls : List PLDeclaration) (body next : PLProgram)
    | configured (options : List PLDirective) (body : PLProgram)
    | handled (declarations : List PLDeclaration) (body : PLProgram) (handlers : PLHandlers) (next : PLProgram)
    | installRoutine (header : PLRoutineHeader) (block next : PLProgram)
    | sqlStatement (command : PLSQLStatement) (next : PLProgram)
    | routineComment (comment : PLRoutineComment) (next : PLProgram)
    | positioned (write : PLPositionedWrite) (cursor : Name) (next : PLProgram)
    | fieldInto (command : WithBody) (strict : Bool) (targets : List (Name × Option Name)) (next : PLProgram)
    | qualifiedInto (command : WithBody) (strict : Bool) (targets : List PLLoopTarget) (next : PLProgram)
    | mutation (command : WithBody) (into : Option (Bool × List Name)) (next : PLProgram)
    | executeSQL (command : PLCommand) (args : List Expr) (dest : PLDestination) (next : PLProgram)
    | forExecute (label : Option Name) (targets : List Name) (command : PLCommand) (args : List Expr) (body next : PLProgram)
    | rethrow (next : PLProgram)
    | diagnosticFields (stacked : Bool) (entries : List ((Name × Option Name) × PLDiagnostic)) (next : PLProgram)
    | qualifiedDiagnostics (stacked : Bool) (entries : List (PLLoopTarget × PLDiagnostic)) (next : PLProgram)
    | diagnostics (stacked : Bool) (entries : List (Name × PLDiagnostic)) (next : PLProgram)
    | openRows (name : Name) (scroll : Option Bool) (source : PLRowSource) (next : PLProgram)
    | openQuery (name : Name) (scroll : Option Bool) (query : Query) (next : PLProgram)
    | openExecute (name : Name) (scroll : Option Bool) (command : PLCommand) (usingArgs : List Expr) (next : PLProgram)
    | qualifiedCursor (label name : Name) (command : PLQualifiedCursor) (next : PLProgram)
    | cursorAction (name : Name) (action : PLCursorAction) (next : PLProgram)
    | forCursor (label : Option Name) (recordName cursor : Name) (body next : PLProgram) (actuals : List CallArgument := [])
    | forQualifiedCursor (label : Option Name) (recordName blockName cursor : Name) (body next : PLProgram) (actuals : List CallArgument := [])
    | forQualifiedRows (label : Option Name) (targets : List PLLoopTarget) (source : PLRowSource) (body next : PLProgram)
    | forQualifiedEach (label : Option Name) (targets : List PLLoopTarget) (slice : Nat) (array : Expr) (body next : PLProgram)
    | rejectedForQuery (label : Option Name) (targets : List Name) (source : String) (body next : PLProgram)
    | forExplain (label : Option Name) (targets : List Name) (options : List ExplainOption) (query : Query) (body next : PLProgram)
    | forRows (label : Option Name) (targets : List (Name × Option Name)) (source : PLRowSource) (body next : PLProgram)
    | forEachTargets (label : Option Name) (targets : List (Name × Option Name)) (slice : Nat) (array : Expr) (body next : PLProgram)
    | forQuery (label : Option Name) (targets : List Name) (query : Query) (body next : PLProgram)
    | forEach (label : Option Name) (target : Name) (slice : Nat) (array : Expr) (body next : PLProgram) (remaining : List Name := [])
    | forRange (label : Option Name) (indexName : Name) (reverse : Bool) (first last : Expr)
        (step : Option Expr) (body next : PLProgram)
    | loopStmt (label : Option Name) (condition : Option Expr) (body next : PLProgram)
    | transfer (continuing : Bool) (target : Option Name) (condition : Option Expr) (next : PLProgram)
    | skip (next : PLProgram)
    | performRows (query : Query) (next : PLProgram)
    | perform (value : Expr) (next : PLProgram)
    | selectInto (values : List Expr) (strict : Bool) (targets : List Name) (predicate : Option Expr) (next : PLProgram)
    | raiseStructured (level : PLSeverity) (form : PLRaiseForm) (options : List (PLRaiseOption × Expr)) (next : PLProgram)
    | raiseMessage (level : PLSeverity) (message : String) (args : List Expr) (next : PLProgram)
    | procedureCall (cmd : ProcedureCall) (next : PLProgram)
    | anonymous (body next : PLProgram)
    | caseStmt (subject : Option Expr) (arms : PLCaseArms) (next : PLProgram)
    | transaction (commit : Bool) (chain : Option Bool) (next : PLProgram)
    | assignQuery (name : Name) (field : Option Name) (query : Query) (next : PLProgram)
    | branchQuery (query : Query) (yes no next : PLProgram)
    | branch (condition : Expr) (yes no next : PLProgram)
    | block (body next : PLProgram)
    | declared (locals : List PLDeclaration) (body next : PLProgram)
    | assign (name : Name) (value : Expr) (next : PLProgram)
    /-- A PL assignment whose target needs a sequence of field and index steps. -/
    | assignPath (target : MutationColumnTarget) (value : Expr) (next : PLProgram)
    | assignSubscript (name : Name) (field : Option Name) (indices : List Subscript) (value : Expr) (next : PLProgram)
    | assignField (name field : Name) (value : Expr) (next : PLProgram)
    | assertion (condition : Expr) (message : Option Expr) (next : PLProgram)
    | returnNextOutputs (next : PLProgram)
    | returnNext (value : Expr) (next : PLProgram)
    | returnIntoRelation (target : SelectIntoTarget) (query : Query) (next : PLProgram)
    | returnRows (query : Query) (next : PLProgram)
    | intoRows (query : Query) (strict : Bool) (targets : List Name) (next : PLProgram)
    | returnQuery (value : Expr) (predicate : Option Expr) (next : PLProgram)
    | returnValue (value : Expr) (next : PLProgram)
    | returnSource (query : Query) (next : PLProgram)
    | returnVoid (next : PLProgram)
    /-- Direct UPDATE or DELETE whose target modifiers or assignment groups
    need the written SQL tree. INTO is a PL/pgSQL destination. -/
    | writeTree (command : MutationTree) (into : Option (Bool × List (Name × Option Name))) (next : PLProgram)
    /-- RETURN QUERY or a PL destination consuming a written SQL mutation tree. -/
    | mutationRows (tree : MutationTree) (dest : PLDestination) (next : PLProgram)
    deriving Repr, BEq, Inhabited

  inductive PLCaseArms where
    | whenArm (values : List Expr) (action : PLProgram) (rest : PLCaseArms)
    | elseArm (action : PLProgram)
    | missing
    deriving Repr, BEq, Inhabited

  inductive PLHandlers where
    | last (conditions : List PLCondition) (action : PLProgram)
    | more (conditions : List PLCondition) (action : PLProgram) (next : PLHandlers)
    deriving Repr, BEq, Inhabited
end

def PLProgram.options : PLProgram → List PLDirective
  | .configured opts _ => opts | _ => []

def PLProgram.core : PLProgram → PLProgram
  | .configured opts body => if opts.any (fun | .invalidStrictParams _ => true | _ => false) then .configured opts body else body
  | p => p

def PLRoutineComment.command (c : PLRoutineComment) : CatalogObjectCommand :=
  .comment (.routine c.kind c.path c.arguments c.ordered) c.value

inductive RoutineBody where
  | directReturn (value : Expr)
  | atomic (commands : List WithBody) (finalReturn : Option Expr)
  | quoted (commands : List WithBody)
  | atomicCommands (commands : List RoutineCommand) (finalReturn : Option Expr)
  | quotedCommands (commands : List RoutineCommand)
  | plpgsql (block : PLProgram)
  deriving Repr, BEq, Inhabited

def RoutineBody.sql? : RoutineBody → Option SQLRoutineBody
  | .directReturn value => some (.directReturn value)
  | .quoted cmds => some (.quoted (cmds.map RoutineCommand.ordinary))
  | .quotedCommands cmds => some (.quoted cmds)
  | .atomic cmds ret => some (.atomic (cmds.map RoutineCommand.ordinary) ret)
  | .atomicCommands cmds ret => some (.atomic cmds ret)
  | .plpgsql _ => none

structure Routine where
  name : Name
  schema : Option Name
  arguments : List RoutineArgument
  result : RoutineResult
  body : RoutineBody
  replace : Bool := false
  properties : List RoutineProperty := []
  /-- For an anchored position its DataType names the relation, and this
      selector names the attribute in PostgreSQL's relation.column%TYPE. -/
  typeColumns : List (RoutineTypePosition × Name) := []
  writtenTypes : List (RoutineTypePosition × RoutineTargetType) := []
  defaults : List (Nat × Expr) := []
  deriving Repr, BEq, Inhabited

def Routine.plHeader (r : Routine) : PLRoutineHeader :=
  ⟨r.name,r.schema,r.arguments,r.result,r.replace,r.properties,r.typeColumns,r.writtenTypes,r.defaults⟩

def PLRoutineHeader.definition (h : PLRoutineHeader) (b : PLProgram) : Routine :=
  ⟨h.name,h.schema,h.arguments,h.result,.plpgsql b,h.replace,h.properties,h.typeColumns,h.writtenTypes,h.defaults⟩

structure RoutineDeclaration where
  schema : Option Name
  name : Name
  arguments : List RoutineArgument
  result : RoutineResult
  replace : Bool
  clauses : List RoutineClause
  typeColumns : List (RoutineTypePosition × Name) := []
  writtenTypes : List (RoutineTypePosition × RoutineTargetType) := []
  defaults : List (Nat × Expr) := []
  parsedBody : Option RoutineBody := none
  deriving Repr, BEq, Inhabited

def RoutineDeclaration.languages (r : RoutineDeclaration) := r.clauses.filterMap fun | .language n => some n | _ => none
def RoutineDeclaration.language (r : RoutineDeclaration) := r.languages.head?
def RoutineDeclaration.sources (r : RoutineDeclaration) := r.clauses.filterMap fun | .source v => some v | _ => none
def RoutineDeclaration.source (r : RoutineDeclaration) := r.sources.head?
def RoutineDeclaration.properties (r : RoutineDeclaration) := r.clauses.filterMap fun | .property v => some v | _ => none
def RoutineDeclaration.isWindow (r : RoutineDeclaration) := r.clauses.any fun | .window => true | _ => false
def RoutineDeclaration.hasInlineBody (r : RoutineDeclaration) := r.parsedBody.any fun
  | .atomic .. | .atomicCommands .. | .directReturn _ => true | _ => false

inductive DoOption where
  | language (name : Name) | body (source : String)
  deriving Repr, BEq, Inhabited

/-- A PL/pgSQL program consisting of an ordinary unquoted identifier cannot
supply the required block in pl_function, even if the identifier is BEGIN. -/
def missingPLBlock (source : String) : Bool :=
  let text := source.trimAscii.toString
  text.isEmpty || text.toList.all (fun c => c.isAlphanum || c == '_')

/-- RETURN is local to an SQL-standard routine body. -/
inductive AtomicStep (α : Type) where
  | command (statement : α)
  | returnValue (expression : Expr)
  deriving Repr, BEq, Inhabited

inductive IntoPlacement where
  | scalar (alias : Option Name)
  | right (left : Query) (op : SetOp) (all : Bool)
  deriving Repr, BEq, Inhabited

inductive Statement where
  | misplacedInto (site : IntoPlacement) (target : SelectIntoTarget) (child : Query)
  | schemaMove (cmd : SchemaMove)
  | catalogObject (cmd : CatalogObjectCommand)
  | guc (command : GucCommand)
  | transactionControl (command : TransactionControl)
  | cursor (command : CursorCommand)
  | createIndex (command : CreateIndex)
  | indexDefinition (command : CreateIndexDefinition)
  | dropRoutine (command : DropRoutine)
  | objectRemoval (command : ObjectRemoval)
  | routineRemoval (command : RoutineRemoval)
  | procedureCall (command : ProcedureCall)
  | createSchema (command : CreateSchema)
  | schemaElements (header : CreateSchema) (elements : List SchemaElement)
  | createAssertion (statement : CreateAssertion)
  | prepared (command : PreparedCommand)
  | routineDeclaration (definition : RoutineDeclaration)
  /-- A quoted SQL body containing ordinary top-level utilities or nested routine declarations. -/
  | quotedRoutine (definition : RoutineDeclaration) (commands : List Statement)
  | atomicRoutine (definition : RoutineDeclaration) (commands : List (AtomicStep Statement))
  | doOptions (options : List DoOption)
  | view (command : ViewStatement)
  | selectInto (target : SelectIntoTarget) (query : Query)
  | withStatement (command : WithStatement)
  | truncate (command : TruncateTable)
  | textSearch (cmd : TextSearchEdit)
  | securityLabel (cmd : SecurityLabel)
  | rule (cmd : RuleDefinition ConstraintRef Expr WithBody MutationTree)
  | relationSettings (cmd : AlterRelationSettings)
  | objectRename (cmd : RenameCommand)
  | objectOwner (cmd : AlterOwner)
  | createTrigger (cmd : TriggerDefinition)
  | handlerDDL (cmd : HandlerDDL)
  | copyCommand (cmd : CopyCommand)
  | callableDefinition (command : CallableDefinition)
  | createCollation (command : CreateCollation)
  | searchDefinition (command : SearchDefinition)
  | structuredType (command : StructuredTypeDDL)
  | baseType (command : BaseTypeDDL)
  | mutationTree (program : MutationTree)
  | relationAlteration (command : RelationAlteration)
  | writtenDomain (command : WrittenDomain)
  | typeDefinition (command : TypeDefinition)
  | executeInto (cmd : ExecuteInto)
  | queryInto (cmd : QueryInto)
  | materialization (command : MaterializationDDL)
  | conversionDDL (command : ConversionDDL)
  | extensionDDL (command : ExtensionDDL)
  | tablespaceDDL (command : TablespaceDDL)
  | commentOn (command : CommentOn)
  | defaultPrivileges (command : DefaultPrivileges)
  | systemConfig (command : SystemConfig)
  | statistics (command : StatisticsDDL)
  | rowPolicy (command : PolicyDDL)
  | eventTrigger (command : EventTriggerDDL)
  | replicationDDL (command : ReplicationDDL)
  | operatorObject (command : WrittenOperatorObjectDDL)
  | writtenOpFamily (command : OperatorFamilyDefinition)
  | opFamily (command : OpFamilyDDL DataType)
  | foreignTable (command : ForeignTableCommand DataType)
  | foreignDDL (command : ForeignDDL)
  | indexMaintenance (command : IndexMaintenance)
  | maintenance (command : Maintenance)
  | objectPrivileges (command : ObjectPrivileges)
  | extendedPrivileges (command : ExtendedPrivileges)
  | sequenceDDL (command : SequenceDDL)
  | databaseDDL (command : DatabaseDDL)
  | refreshCollation (target : ConstraintRef)
  | loadLibrary (filename : String)
  | routineProperties (command : AlterRoutineProperties)
  | alterObject (command : AlterObject)
  | ownedCommand (command : OwnedCommand)
  | roleDDL (command : RoleDDL)
  | enumDDL (command : EnumDDL)
  | routine (definition : Routine)
  | doBlock (body : PLProgram)
  | explain (options : List ExplainOption) (query : Query)
  | explainCommand (options : List ExplainOption) (child : ExplainChild)
  | merge (statement : Merge)
  | twoPhase (command : TwoPhaseCommand)
  | transaction (command : TransactionStatement)
  | utility (command : UtilityStatement)
  | query (query : Query)
  | insert (insert : Insert)
  | update (update : Update)
  | delete (delete : Delete)
  | createTable (create : CreateTable)
  | alterTable (name : Name) (actions : List AlterAction)
  | dropTable (name : Name) (ifExists : Bool := false) (cascade : Bool := false)
  deriving Repr, BEq, Inhabited

def WithBody.statement : WithBody → Statement
  | .query q => .query q | .insert i => .insert i | .update u => .update u | .delete d => .delete d

end SQLean.Advanced
