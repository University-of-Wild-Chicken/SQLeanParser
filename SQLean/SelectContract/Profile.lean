import SQLean.CatalogSyntax

/-! The closed, normative PostgreSQL 16 scalar profile for the independent SELECT
contract. These tables describe the language; they do not run an expression
checker. Concrete types and declaration modifiers are retained.

Reference tables: PostgreSQL REL_16_STABLE src/include/catalog/pg_cast.dat and
pg_operator.dat; explicit string conversion follows find_coercion_pathway in
src/backend/parser/parse_coerce.c. This finite signature inventory is not a
formalization of PostgreSQL's general overload-resolution algorithm. -/
namespace SQLean.SelectContract

/-- Result metadata of a positional function as visible to the caller.
Anonymous RECORD needs a descriptor at its call site. Named composite and
multiple-OUT functions supply their own column names, types, and collations. -/
inductive TableFunctionResult where
  | record
  | scalar (type : Advanced.DataType) (outName : Option Name)
  | composite (columns : List Advanced.FunctionResultColumn)
  deriving Repr, BEq, DecidableEq, Inhabited

structure EffectiveTableFunction where
  schema : Name
  name : Name
  exposeUnqualified : Bool
  inputs : List Advanced.DataType
  result : TableFunctionResult
  deriving Repr, BEq, DecidableEq, Inhabited

structure Profile where
  collations : CollationEnv := .builtin
  tableFunctions : List EffectiveTableFunction := []
  /-- Each listed spelling has a complete effective positional function
  inventory. There are no variadics, defaults, type-name casts, or
  additional visible candidates for that spelling. -/
  closedTableFunctions : List (List Name) := []
  deriving Repr, BEq, DecidableEq, Inhabited

def Profile.basicV37 : Profile := {}

/-- Compatibility spelling for the preceding VALUES query profile. -/
abbrev Profile.basicV36 : Profile := .basicV37

/-- Compatibility spelling for the preceding quantified-query profile. -/
abbrev Profile.basicV35 : Profile := .basicV36

/-- Compatibility spelling for the preceding row-IN query profile. -/
abbrev Profile.basicV34 : Profile := .basicV35

/-- Compatibility spelling for the preceding uncorrelated-subquery profile. -/
abbrev Profile.basicV33 : Profile := .basicV34

/-- Compatibility spelling for clients migrating the explicit profile name. -/
abbrev Profile.basicV32 : Profile := .basicV33

def Profile.withCollations (profile : Profile) (collations : CollationEnv) : Profile :=
  {profile with collations}

def Profile.name (_profile : Profile) : String := "sqlean-basic-select-v0.37"

/-- Well-formed metadata is distinct from support by the chosen scalar profile. -/
def DataTypeWellFormed (type : Advanced.DataType) : Prop :=
  match type.name.inStockCatalog.scalarBase, type.modifiers with
  | .bit, [] | .varbit, [] => True
  | .bit, [n] | .varbit, [n] => 0 < n ∧ n ≤ 83886080
  | .bit, _ | .varbit, _ => False
  | .varchar, [] | .char, [] | .numeric, [] => True
  | .varchar, [n] | .char, [n] => 0 < n ∧ n ≤ 10485760
  | .numeric, [p] => 0 < p ∧ p ≤ 1000
  | .negativeScaleNumeric p m, [] => 0 < p ∧ p ≤ 1000 ∧ 0 < m ∧ m ≤ 1000
  | .numeric, [p, s] => 0 < p ∧ p ≤ 1000 ∧ s ≤ 1000
  | .time, [] | .timeTZ, [] | .timestamp, [] | .timestampTZ, [] | .interval, [] => True
  | .time, [p] | .timeTZ, [p] | .timestamp, [p] | .timestampTZ, [p] | .interval, [p] => p ≤ 6
  | .intervalRange _, [] => True
  | .intervalRange fields, [p] => fields.allowsPrecision = true ∧ p ≤ 6
  | .intervalRange _, _ => False
  | .varchar, _ | .char, _ | .numeric, _
  | .time, _ | .timeTZ, _ | .timestamp, _ | .timestampTZ, _ | .interval, _ => False
  | .named .., _ => True
  | _, modifiers => modifiers = []

instance (type : Advanced.DataType) : Decidable (DataTypeWellFormed type) := by
  unfold DataTypeWellFormed
  split <;> infer_instance

/-- Additional native identities carried by PostgreSQL's system relation rows.
The internal one-byte "char" has OID 18, distinct from SQL CHAR / bpchar. -/
inductive CatalogAtom where
  | tid | oid | internalChar | xid | aclitem | nodeTree | inet | regclass | refcursor | xml
  /-- Exact catalog field and built-in result OIDs. The void pseudo-type
  is output-only. Other atoms still need independent conversion rules. -/
  | money | macaddr | macaddr8
  | pgLsn | xid8 | voidResult | regproc | int2vector | oidvector
  /-- Additional stock relation and lookup result identities. Deliberately
  absent from `fromName`: projecting a catalog value does not license a type
  declaration, input conversion, or operator on an opaque pseudo-type. -/
  | anyarray | anyrange | pgNdistinct | pgDependencies | pgMcvList | pgStatistic
  | regrole | regnamespace | regoperator | regprocedure | regoper | regcollation
  | int4range | int8range | numrange | tsrange | tstzrange | daterange | anonymousRecord
  | point | line | lseg | box | path | polygon | circle
  | regconfig | regdictionary | tsquery | tsvector | regtype | jsonpath
  | int4multirange | int8multirange | nummultirange | tsmultirange | tstzmultirange | datemultirange
  deriving Repr, BEq, DecidableEq, Inhabited

def CatalogAtom.geometry : CatalogAtom → Bool
  | .point | .line | .lseg | .box | .path | .polygon | .circle => true
  | _ => false

def CatalogAtom.name : CatalogAtom → Name
  | .money => "money" | .macaddr => "macaddr" | .macaddr8 => "macaddr8"
  | .pgLsn => "pg_lsn" | .xid8 => "xid8" | .voidResult => "void"
  | .regproc => "regproc" | .int2vector => "int2vector" | .oidvector => "oidvector"
  | .anyarray => "anyarray" | .anyrange => "anyrange" | .pgNdistinct => "pg_ndistinct" | .pgDependencies => "pg_dependencies"
  | .pgMcvList => "pg_mcv_list" | .pgStatistic => "pg_statistic"
  | .regrole => "regrole" | .regnamespace => "regnamespace" | .regoperator => "regoperator"
  | .regprocedure => "regprocedure" | .regoper => "regoper" | .regcollation => "regcollation"
  | .regconfig => "regconfig"
  | .regdictionary => "regdictionary"
  | .tsquery => "tsquery"
  | .tsvector => "tsvector"
  | .regtype => "regtype"
  | .jsonpath => "jsonpath"
  | .int4multirange => "int4multirange"
  | .int8multirange => "int8multirange"
  | .nummultirange => "nummultirange"
  | .tsmultirange => "tsmultirange"
  | .tstzmultirange => "tstzmultirange"
  | .datemultirange => "datemultirange"
  | .anonymousRecord => "record"
  | .int4range => "int4range" | .int8range => "int8range" | .numrange => "numrange"
  | .tsrange => "tsrange" | .tstzrange => "tstzrange" | .daterange => "daterange"
  | .point => "point"
  | .line => "line"
  | .lseg => "lseg"
  | .box => "box"
  | .path => "path"
  | .polygon => "polygon"
  | .circle => "circle"
  | .tid => "tid" | .xml => "xml" | .refcursor => "refcursor"
  | .oid => "oid" | .internalChar => "char" | .xid => "xid"
  | .aclitem => "aclitem" | .nodeTree => "pg_node_tree" | .inet => "inet" | .regclass => "regclass"

/-- Regclass input casts use the nominal catalog judgment; to_regclass supplies its result OID. -/
def CatalogAtom.fromName : Name → Option CatalogAtom
  | "money" => some .money | "macaddr" => some .macaddr | "macaddr8" => some .macaddr8
  | "pg_lsn" => some .pgLsn | "xid8" => some .xid8
  | "regproc" => some .regproc | "int2vector" => some .int2vector | "oidvector" => some .oidvector
  | "regconfig" => some .regconfig
  | "regdictionary" => some .regdictionary
  | "tsquery" => some .tsquery
  | "tsvector" => some .tsvector
  | "regtype" => some .regtype
  | "jsonpath" => some .jsonpath
  | "int4multirange" => some .int4multirange
  | "int8multirange" => some .int8multirange
  | "nummultirange" => some .nummultirange
  | "tsmultirange" => some .tsmultirange
  | "tstzmultirange" => some .tstzmultirange
  | "datemultirange" => some .datemultirange
  | "int4range" => some .int4range | "int8range" => some .int8range | "numrange" => some .numrange
  | "tsrange" => some .tsrange | "tstzrange" => some .tstzrange | "daterange" => some .daterange
  | "point" => some .point
  | "line" => some .line
  | "lseg" => some .lseg
  | "box" => some .box
  | "path" => some .path
  | "polygon" => some .polygon
  | "circle" => some .circle
  | "tid" => some .tid | "xml" => some .xml | "refcursor" => some .refcursor
  | "oid" => some .oid | "char" => some .internalChar | "xid" => some .xid
  | "aclitem" => some .aclitem | "pg_node_tree" => some .nodeTree | "inet" => some .inet
  | _ => none

/-- Concrete PostgreSQL built-ins. Modifiers are retained on declarations and
casts; operator-result types deliberately discard modifiers. Bare CHAR denotes
CHAR(1). The exact source spelling remains in the indexed catalog/query. -/
inductive ScalarType where
  | smallInt | int32 | int64 | text | name | bool | real | doublePrecision
  | negativeScaleNumeric (precision magnitude : Nat)
  | numeric (modifiers : List Nat := [])
  | varchar (modifiers : List Nat := [])
  | char (modifiers : List Nat := [])
  | date
  | time (modifiers : List Nat := [])
  | timeTZ (modifiers : List Nat := [])
  | timestamp (modifiers : List Nat := [])
  | timestampTZ (modifiers : List Nat := [])
  | interval (modifiers : List Nat := [])
  /-- Explicit interval field masks are exact typmods, not distinct base OIDs. -/
  | intervalRange (fields : Advanced.IntervalFields) (modifiers : List Nat := [])
  | uuid | json | jsonb | bytea
  | catalogAtom (atom : CatalogAtom)
  | bit (modifiers : List Nat := []) | varbit (modifiers : List Nat := [])
  | array (element : ScalarType)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The built-in pg_range rows in PostgreSQL 16. -/
def ScalarType.rangeSubtype? : ScalarType → Option ScalarType
  | .catalogAtom .int4range => some .int32
  | .catalogAtom .int8range => some .int64
  | .catalogAtom .numrange => some (.numeric [])
  | .catalogAtom .tsrange => some (.timestamp [])
  | .catalogAtom .tstzrange => some (.timestampTZ [])
  | .catalogAtom .daterange => some .date
  | _ => none

/-- Each built-in range and its multirange share exactly one pg_range row.
Two ranges with the same element type need not share an operator family. -/
def ScalarType.singleRange? : ScalarType → Option ScalarType
  | .catalogAtom .int4multirange => some (.catalogAtom .int4range)
  | .catalogAtom .int8multirange => some (.catalogAtom .int8range)
  | .catalogAtom .nummultirange => some (.catalogAtom .numrange)
  | .catalogAtom .tsmultirange => some (.catalogAtom .tsrange)
  | .catalogAtom .tstzmultirange => some (.catalogAtom .tstzrange)
  | .catalogAtom .datemultirange => some (.catalogAtom .daterange)
  | t => if t.rangeSubtype?.isSome then some t else none

def ScalarType.sameRangeFamily (a b : ScalarType) : Bool :=
  a.singleRange?.any fun r => b.singleRange? == some r

/-- Array rank is syntax/value information, not a PostgreSQL type identity.
Certified array types contain precisely one wrapper around a scalar leaf. -/
def ScalarType.arrayElement : ScalarType → ScalarType
  | .array element => element.arrayElement
  | type => type

def ScalarType.asArray (type : ScalarType) : ScalarType := .array type.arrayElement

def ScalarType.isArray : ScalarType → Bool
  | .array _ => true
  | _ => false

@[simp] theorem ScalarType.arrayElement_not_array (type : ScalarType) :
    type.arrayElement.isArray = false := by
  induction type <;> simp_all [arrayElement, isArray]

@[simp] theorem ScalarType.arrayElement_idempotent (type : ScalarType) :
    type.arrayElement.arrayElement = type.arrayElement := by
  induction type <;> simp_all [arrayElement]

@[simp] theorem ScalarType.asArray_idempotent (type : ScalarType) :
    type.asArray.asArray = type.asArray := by
  simp [asArray, arrayElement]

/-- Declaration-shaped view, not a universal inverse of `concreteType`.
In particular, an unmodified `.char []` result is PostgreSQL `bpchar`, whereas
the declaration `CHAR` implies length one. Result reports distinguish these. -/
def ScalarType.dataType : ScalarType → Advanced.DataType
  | .smallInt => ⟨.smallInt, []⟩ | .int32 => ⟨.int, []⟩ | .int64 => ⟨.bigInt, []⟩
  | .name => ⟨.name, []⟩ | .text => ⟨.text, []⟩ | .bool => ⟨.bool, []⟩ | .real => ⟨.real, []⟩
  | .doublePrecision => ⟨.doublePrecision, []⟩
  | .bit m => ⟨.bit, m⟩ | .varbit m => ⟨.varbit, m⟩
  | .negativeScaleNumeric p m => ⟨.negativeScaleNumeric p m,[]⟩
  | .numeric m => ⟨.numeric, m⟩ | .varchar m => ⟨.varchar, m⟩ | .char m => ⟨.char, m⟩
  | .date => ⟨.date, []⟩ | .time m => ⟨.time, m⟩ | .timeTZ m => ⟨.timeTZ, m⟩
  | .timestamp m => ⟨.timestamp, m⟩ | .timestampTZ m => ⟨.timestampTZ, m⟩
  | .interval m => ⟨.interval, m⟩
  | .intervalRange fields m => ⟨.intervalRange fields, m⟩
  | .uuid => ⟨.uuid, []⟩ | .json => ⟨.json, []⟩ | .jsonb => ⟨.jsonb, []⟩ | .bytea => ⟨.bytea, []⟩
  | .catalogAtom atom => ⟨.named (some "pg_catalog") atom.name, []⟩
  | .array element => let type := element.dataType; ⟨.array type.name, type.modifiers⟩

def ScalarType.unmodified : ScalarType → ScalarType
  | .bit _ => .bit [] | .varbit _ => .varbit []
  | .negativeScaleNumeric .. | .numeric _ => .numeric [] | .varchar _ => .varchar [] | .char _ => .char []
  | .time _ => .time [] | .timeTZ _ => .timeTZ []
  | .timestamp _ => .timestamp [] | .timestampTZ _ => .timestampTZ []
  | .interval _ | .intervalRange .. => .interval []
  | .array element => element.unmodified.asArray
  | type => type

def ScalarType.numericRank : ScalarType → Option Nat
  | .smallInt => some 0 | .int32 => some 1 | .int64 => some 2
  | .negativeScaleNumeric .. | .numeric _ => some 3 | .real => some 4 | .doublePrecision => some 5 | _ => none

def ScalarType.isBitString : ScalarType → Bool
  | .bit _ | .varbit _ => true | _ => false

def ScalarType.isString : ScalarType → Bool
  | .name | .text | .varchar _ | .char _ => true | _ => false

def ScalarType.orderable : ScalarType → Bool
  | .json => false
  | .catalogAtom .tid | .catalogAtom .oid | .catalogAtom .internalChar | .catalogAtom .anonymousRecord => true
  | .catalogAtom .money | .catalogAtom .macaddr | .catalogAtom .macaddr8
  | .catalogAtom .int2vector | .catalogAtom .oidvector | .catalogAtom .inet
  | .catalogAtom .pgLsn | .catalogAtom .regtype | .catalogAtom .xid8
  | .catalogAtom .tsvector | .catalogAtom .tsquery => true
  | .catalogAtom atom => (ScalarType.catalogAtom atom).singleRange?.isSome
  | .array element => element.orderable
  | _ => true

/-- PostgreSQL resolves polymorphic array operators before checking element
operator availability. This profile does not certify that later runtime gap. -/
def ScalarType.arrayOperatorGap (type : ScalarType) : Bool :=
  type.isArray && !type.orderable

/-- Native typcollation, used for a fresh constant or parameter. It is not an
expression's collation: coercions and operators can retain another identity. -/
def ScalarType.defaultCollation : ScalarType → Option CollationId
  | .name => some .c
  | .catalogAtom .nodeTree | .catalogAtom .pgNdistinct | .catalogAtom .pgDependencies
  | .catalogAtom .pgMcvList => some .databaseDefault
  | .text | .varchar _ | .char _ => some .databaseDefault
  | .array element => element.defaultCollation
  | _ => none

def ScalarType.collatable (type : ScalarType) : Bool :=
  type.defaultCollation.isSome

def ScalarType.collationResult (type : ScalarType)
    (input : CollationDerivation) : CollationDerivation :=
  match type.defaultCollation with
  | none => .none
  | some id => match input with
    | .none => .implicit id
    | other => other

structure ExactType where
  base : ScalarType
  nullable : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An unknown literal NULL has no concrete type until a contextual rule applies. -/
abbrev ExprType := Option ExactType

structure ParameterBinding where
  index : Nat
  type : Advanced.DataType
  nullable : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

abbrev ParameterEnv := List ParameterBinding

structure OutputColumn where
  name : Name
  type : ExactType
  collation : Option CollationId := type.base.defaultCollation
  deriving Repr, BEq, DecidableEq, Inhabited

inductive TraversalScope where
  | ordinary
  | generated (width : Nat) (nested : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- CTEs carry certified row metadata, never invented physical catalog entries. -/
structure CTEBinding where
  name : Name
  output : List OutputColumn
  traversal : TraversalScope := .ordinary
  deriving Repr, BEq, DecidableEq, Inhabited

abbrev CTEEnv := List CTEBinding

def CTEBinding.ordinaryWidth (b : CTEBinding) := match b.traversal with
  | .ordinary => b.output.length
  | .generated width _ => b.output.length - width

def CTEEnv.nested (env : CTEEnv) : CTEEnv := env.map fun b => match b.traversal with
  | .ordinary => b
  | .generated width _ => {b with traversal := .generated width true}

/-- Nearest completed definition wins; shadowed outer definitions remain behind it. -/
def CTEEnv.lookup (env : CTEEnv) (name : Name) : Option CTEBinding :=
  env.find? (fun binding => binding.name == name)

inductive RelationOrigin where
  | base (identity : Advanced.RelationIdentity)
  | derived
  | tableFunction
  | cte
  | traversalCTE (starWidth : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

def RelationOrigin.base? : RelationOrigin → Option Advanced.RelationIdentity
  | .base identity => some identity
  | _ => none

def RelationOrigin.isBase (origin : RelationOrigin) : Bool := origin.base?.isSome

/-- Namespace provenance distinguishes physical sources, derived queries, and
WITH references. An explicit alias hides the original physical qualification. -/
structure RelationNamespace where
  name : Name
  origin : RelationOrigin
  aliased : Bool
  columns : List OutputColumn
  nullable : Bool := false
  /-- Anonymous derived sources retain lock provenance without a visible name. -/
  visible : Bool := true
  deriving Repr, BEq, DecidableEq, Inhabited

structure Scope where
  relations : List RelationNamespace := []
  output : List OutputColumn := []
  /-- A separate expansion list is needed for generated SEARCH/CYCLE columns in nested scopes. -/
  starOutput : Option (List OutputColumn) := none
  deriving Repr, BEq, DecidableEq, Inhabited

def Scope.empty : Scope := ⟨[], [], none⟩

def Scope.ofTable (identity : Advanced.RelationIdentity) (alias : Option Name)
    (output : List OutputColumn) : Scope :=
  ⟨[⟨alias.getD identity.name, .base identity, alias.isSome, output, false, true⟩], output, none⟩

/-- PostgreSQL 16 anonymous derived sources expose their columns to unqualified
lookup and star expansion. A non-visible derived marker retains the row-lock
propagation boundary without creating a qualified namespace or alias. -/
def Scope.ofAnonymousOutput (output : List OutputColumn) : Scope :=
  ⟨[⟨"", .derived, true, output, false, false⟩], output, none⟩

def Scope.ofOutput (qualifier : Name) (output : List OutputColumn) : Scope :=
  ⟨[⟨qualifier, .derived, true, output, false, true⟩], output, none⟩

def Scope.ofFunction (name : Name) (aliased : Bool) (output : List OutputColumn) : Scope :=
  ⟨[⟨name, .tableFunction, aliased, output, false, true⟩], output, none⟩

def Scope.ofCTE (name : Name) (alias : Option Name) (output : List OutputColumn) : Scope :=
  ⟨[⟨alias.getD name, .cte, alias.isSome, output, false, true⟩], output, none⟩

def Scope.append (left right : Scope) : Scope :=
  let expansion := if left.starOutput.isSome || right.starOutput.isSome then
    some (left.starOutput.getD left.output ++ right.starOutput.getD right.output)
    else none
  ⟨left.relations ++ right.relations, left.output ++ right.output, expansion⟩

instance : Append Scope := ⟨Scope.append⟩

def RelationNamespace.matches (relation : RelationNamespace) (name : Name)
    (schema : Option Name := none) : Bool :=
  relation.visible && match schema with
  | none => relation.name == name
  | some schema => !relation.aliased && relation.origin.base?.any (fun identity =>
      identity.schema == some schema && identity.name == name)

def Scope.matchingRelations (scope : Scope) (name : Name) (schema : Option Name := none) :
    List RelationNamespace :=
  scope.relations.filter (fun relation => relation.matches name schema)

/-- Select the relation before its column. Two same-basename namespaces are
ambiguous even if only one contains the requested column. -/
def Scope.columns (scope : Scope) (qualifier : Option Name) (schema : Option Name := none) :
    List OutputColumn :=
  match qualifier, schema with
  | none, none => scope.output
  | some qualifier, schema => match scope.matchingRelations qualifier schema with
    | [relation] => relation.columns
    | _ => []
  | none, some _ => []

def Scope.starColumns (scope : Scope) (qualifier : Option Name) (schema : Option Name := none) : List OutputColumn :=
  match qualifier, schema with
  | none, none => scope.starOutput.getD scope.output
  | some q, ns => match scope.matchingRelations q ns with
    | [r] => match r.origin with
      | .traversalCTE width => r.columns.take width
      | _ => r.columns
    | _ => []
  | none, some _ => []

/-- Built-in names used by PostgreSQL's raw TypeName after grammar aliases
are normalized. Array suffixes and modifiers do not change the label. -/
def typeNameLabel : Advanced.TypeName → Name
  | .bit => "bit" | .varbit => "varbit"
  | .named _ id => id
  | .smallInt => "int2" | .int => "int4" | .bigInt => "int8"
  | .name => "name" | .text => "text" | .varchar => "varchar" | .char => "bpchar"
  | .bool => "bool" | .real => "float4" | .doublePrecision => "float8"
  | .negativeScaleNumeric .. | .numeric => "numeric" | .date => "date" | .time => "time"
  | .timeTZ => "timetz" | .timestamp => "timestamp" | .timestampTZ => "timestamptz"
  | .interval | .intervalRange _ => "interval" | .uuid => "uuid" | .json => "json"
  | .jsonb => "jsonb" | .bytea => "bytea"
  | .array element | .declaredArray element .. => typeNameLabel element

/-- Stock types for which an immediate unknown string requires an input
judgment even when the unqualified type name is visible in pg_catalog. -/
def CatalogAtom.stockInput : CatalogAtom → Bool
  | .int2vector | .oidvector | .pgLsn | .xid8 | .internalChar | .inet | .macaddr | .macaddr8
  | .money | .regtype | .tsquery | .tsvector | .jsonpath => true
  | _ => false

/-- Concrete conversion preserves declaration modifiers. Well-formedness is a
separate prerequisite, not a family-level erasure through DataType.sqlType. -/
def concreteTypeName : Advanced.TypeName → List Nat → Option ScalarType
  | .array element, modifiers | .declaredArray element .., modifiers => (concreteTypeName element modifiers).map ScalarType.asArray
  | .bit, [] => some (.bit [1]) | .bit, m => some (.bit m) | .varbit, m => some (.varbit m)
  | .named (some "pg_catalog") "bpchar", [] => some (.char [])
  | .named (some "pg_catalog") "bit", [] => some (.bit [])
  | .named none "tid", [] => some (.catalogAtom .tid)
  | .named none "point", [] => some (.catalogAtom .point)
  | .named none "line", [] => some (.catalogAtom .line)
  | .named none "lseg", [] => some (.catalogAtom .lseg)
  | .named none "box", [] => some (.catalogAtom .box)
  | .named none "path", [] => some (.catalogAtom .path)
  | .named none "polygon", [] => some (.catalogAtom .polygon)
  | .named none "circle", [] => some (.catalogAtom .circle)

  | .named none id, [] => do
      let atom ← CatalogAtom.fromName id
      let t := ScalarType.catalogAtom atom
      guard (t.singleRange?.isSome || atom.stockInput)
      return t
  | .named (some "pg_catalog") id, [] => (CatalogAtom.fromName id).map .catalogAtom
  | .smallInt, [] => some .smallInt
  | .int, [] => some .int32 | .bigInt, [] => some .int64
  | .name, [] => some .name
  | .text, [] => some .text | .bool, [] => some .bool
  | .real, [] => some .real | .doublePrecision, [] => some .doublePrecision
  | .negativeScaleNumeric p m, [] => some (.negativeScaleNumeric p m)
  | .numeric, m => some (.numeric m) | .varchar, m => some (.varchar m)
  | .char, [] => some (.char [1]) | .char, m => some (.char m)
  | .date, [] => some .date | .time, m => some (.time m)
  | .timeTZ, m => some (.timeTZ m) | .timestamp, m => some (.timestamp m)
  | .timestampTZ, m => some (.timestampTZ m) | .interval, m => some (.interval m)
  | .intervalRange fields, m => some (.intervalRange fields m)
  | .uuid, [] => some .uuid | .json, [] => some .json
  | .jsonb, [] => some .jsonb | .bytea, [] => some .bytea
  | _, _ => none

def concreteType (type : Advanced.DataType) : Option ScalarType :=
  concreteTypeName type.name.inStockCatalog type.modifiers

/-- Repeated declared dimensions do not create a different concrete type. -/
theorem concreteType_array_rank (element : Advanced.TypeName) (modifiers : List Nat) :
    concreteType ⟨.array (.array element), modifiers⟩ =
      concreteType ⟨.array element, modifiers⟩ := by
  simp only [concreteType, Advanced.TypeName.inStockCatalog, concreteTypeName]
  cases concreteTypeName element.inStockCatalog modifiers <;> simp

def ExprType.nullable : ExprType → Bool
  | none => true | some type => type.nullable

def ExprType.orderable : ExprType → Bool
  | none => true | some type => type.base.orderable

/-- Untyped projected NULL defaults to nullable TEXT. -/
def projectedType : ExprType → ExactType
  | none => ⟨.text, true⟩ | some type => type

/-- Numeric overload results from PostgreSQL 16 pg_operator.dat. Mixed REAL
with an integer or NUMERIC chooses FLOAT8 through overload preference, whereas
REAL/REAL has an exact FLOAT4 overload. Every arithmetic result loses typmods. -/
def numericResult (a b : ScalarType) : Option ScalarType := do
  let ra ← a.numericRank
  let rb ← b.numericRank
  if a.unmodified = b.unmodified then return a.unmodified
  if ra ≥ 4 || rb ≥ 4 then return .doublePrecision
  if ra = 3 || rb = 3 then return .numeric []
  if ra = 2 || rb = 2 then return .int64
  if ra = 1 || rb = 1 then return .int32
  return .smallInt

/-- Comparison compatibility is distinct from explicit casts. In particular,
TEXT and DATE are not interchangeable, and JSON has no equality/ordering. -/
def comparisonBase (a b : ScalarType) : Option ScalarType :=
  if !a.orderable || !b.orderable then none
  else if a.unmodified = b.unmodified then some a.unmodified
  else if (a == .catalogAtom .internalChar && b == .text) ||
      (a == .text && b == .catalogAtom .internalChar) then some .text
  else if a.isString && b.isString then some .text
  else match numericResult a b with
    | some type => some type
    | none => match a.unmodified, b.unmodified with
      | .date, .timestamp _ | .timestamp _, .date => some (.timestamp [])
      | .date, .timestampTZ _ | .timestampTZ _, .date
      | .timestamp _, .timestampTZ _ | .timestampTZ _, .timestamp _ => some (.timestampTZ [])
      | .time _, .timeTZ _ | .timeTZ _, .time _ => some (.timeTZ [])
      | .time _, .interval _ | .interval _, .time _ => some (.interval [])
      | _, _ => none

def commonBase : ExprType → ExprType → Option ScalarType
  | none, none => some .text
  | none, some t | some t, none => if t.base.orderable then some t.base.unmodified else none
  | some a, some b => comparisonBase a.base b.base

def acceptsBase (base : ScalarType) : ExprType → Bool
  | none => true | some type => type.base == base

/-- Selected exact temporal arithmetic overloads. No arbitrary transitive cast
path is used to invent additional signatures. -/
def temporalResult (op : BinOp) (a b : ScalarType) : Option ScalarType :=
  match op, a.unmodified, b.unmodified with
  | .add, .date, .int32 | .add, .int32, .date | .sub, .date, .int32
  | .add, .date, .smallInt | .add, .smallInt, .date | .sub, .date, .smallInt => some .date
  | .sub, .date, .date => some .int32
  | .add, .date, .interval _ | .sub, .date, .interval _ | .add, .interval _, .date => some (.timestamp [])
  | .add, .date, .time _ | .add, .time _, .date | .sub, .date, .time _ => some (.timestamp [])
  | .add, .date, .timeTZ _ | .add, .timeTZ _, .date => some (.timestampTZ [])
  | .add, .timestamp _, .interval _ | .sub, .timestamp _, .interval _
  | .add, .interval _, .timestamp _ => some (.timestamp [])
  | .add, .timestampTZ _, .interval _ | .sub, .timestampTZ _, .interval _
  | .add, .interval _, .timestampTZ _ => some (.timestampTZ [])
  | .sub, .timestamp _, .timestamp _ | .sub, .timestampTZ _, .timestampTZ _
  | .sub, .time _, .time _ => some (.interval [])
  | .add, .interval _, .interval _ | .sub, .interval _, .interval _ => some (.interval [])
  | .add, .time _, .interval _ | .sub, .time _, .interval _ | .add, .interval _, .time _ => some (.time [])
  | .add, .timeTZ _, .interval _ | .sub, .timeTZ _, .interval _ | .add, .interval _, .timeTZ _ => some (.timeTZ [])
  -- Multiplication and division select the float8 signature for
  -- numeric operands, even when evaluating the result would overflow.
  | .mul, .interval _, t | .div, .interval _, t | .mul, t, .interval _ =>
    if t.numericRank.isSome then some (.interval []) else none
  | .add, .catalogAtom .money, .catalogAtom .money
  | .sub, .catalogAtom .money, .catalogAtom .money => some (.catalogAtom .money)
  | .div, .catalogAtom .money, .catalogAtom .money => some .doublePrecision
  | .mul, .catalogAtom .money, t | .div, .catalogAtom .money, t | .mul, t, .catalogAtom .money =>
    if t.numericRank.isSome then some (.catalogAtom .money) else none
  | _, _, _ => none

def arithmeticBase (op : BinOp) : ExprType → ExprType → Option ScalarType
  | none, none => none
  | none, some t | some t, none => numericResult t.base t.base
  | some a, some b => match numericResult a.base b.base with
    | some result => some result
    | none => temporalResult op a.base b.base

/-- Normative signatures, including conservative SQL nullability. -/
def binarySignature (op : BinOp) (a b : ExprType) : Option ExprType :=
  let nullable := a.nullable || b.nullable
  match op with
  | .and | .or =>
      if acceptsBase .bool a && acceptsBase .bool b then some (some ⟨.bool, nullable⟩) else none
  | .mod => do
      -- pg_operator supplies integer and NUMERIC remainder, with no
      -- floating-point implementation or implicit float-to-NUMERIC cast.
      let base ← arithmeticBase op a b
      guard ([ScalarType.smallInt, .int32, .int64, .numeric []].contains base)
      return some ⟨base, nullable⟩
  | .add | .sub | .mul | .div =>
      match a, b with
      | some x, some y =>
        if op != .div && x.base == y.base && x.base.singleRange?.isSome then
          some (some ⟨x.base, nullable⟩)
        else (arithmeticBase op a b).map (fun base => some ⟨base, nullable⟩)
      | some x, none | none, some x =>
        if op != .div && x.base.singleRange?.isSome then some (some ⟨x.base, true⟩)
        else (arithmeticBase op a b).map (fun base => some ⟨base, nullable⟩)
      | none, none => (arithmeticBase op a b).map (fun base => some ⟨base, nullable⟩)
  | .eq | .ne | .lt | .le | .gt | .ge =>
      match a.map ExactType.base, b.map ExactType.base with
      -- The integral family has implicit pg_cast edges to oid. Keep
      -- these comparison-only coercions out of arithmetic and common types.
      | some (.catalogAtom .regtype), some .smallInt | some .smallInt, some (.catalogAtom .regtype)
      | some (.catalogAtom .regtype), some .int32 | some .int32, some (.catalogAtom .regtype)
      | some (.catalogAtom .regtype), some .int64 | some .int64, some (.catalogAtom .regtype)
      | some (.catalogAtom .oid), some .smallInt | some .smallInt, some (.catalogAtom .oid)
      | some (.catalogAtom .oid), some .int32 | some .int32, some (.catalogAtom .oid)
      | some (.catalogAtom .oid), some .int64 | some .int64, some (.catalogAtom .oid)
      | some (.catalogAtom .regclass), some (.catalogAtom .oid)
      | some (.catalogAtom .oid), some (.catalogAtom .regclass)
      | some (.catalogAtom .regclass), some (.catalogAtom .regclass) => some (some ⟨.bool, nullable⟩)
      | _, _ => (commonBase a b).map (fun _ => some ⟨.bool, nullable⟩)

def unarySignature (op : UnOp) (arg : ExprType) : Option ExprType :=
  match op with
  | .not => if acceptsBase .bool arg then some (some ⟨.bool, arg.nullable⟩) else none
  | .pos | .neg => match arg with
    | some type => if type.base.numericRank.isSome then
        some (some ⟨type.base.unmodified, type.nullable⟩)
      else if op == .neg && type.base.unmodified == .interval [] then
        some (some ⟨.interval [], type.nullable⟩)
      else none
    | none => if op == .pos then some (some ⟨.doublePrecision, true⟩) else none

/-- PostgreSQL folds a raw chain of minus signs before selecting the integer
constant's type. Unary plus, casts and every other expression constructor are
barriers: their values already undergo ordinary expression transformation. -/
def rawIntegerValue : Advanced.Expr → Option Int
  | .literal (.int n) => some (Int.ofNat n)
  | .unary .neg arg => (rawIntegerValue arg).map Int.neg
  | _ => none

/-- The entire folded value determines the concrete constant type. In
particular, negating a raw minimum constant twice can cross the positive
boundary and widen the result to BIGINT or NUMERIC. -/
def foldedIntegerType (value : Int) : ScalarType :=
  if -2147483648 ≤ value ∧ value ≤ 2147483647 then .int32
  else if -9223372036854775808 ≤ value ∧ value ≤ 9223372036854775807 then .int64
  else .numeric []

/-- A raw minus-literal spine has no ordinary unary-operator derivation.
Excluding the entire family prevents a narrow intermediate minimum from
producing an incorrect type for an enclosing folded minus. -/
def OrdinaryUnary : UnOp → Advanced.Expr → Prop
  | .neg, arg => rawIntegerValue arg = none
  | _, _ => True

instance (op : UnOp) (arg : Advanced.Expr) : Decidable (OrdinaryUnary op arg) := by
  unfold OrdinaryUnary
  split <;> infer_instance

/-- Raw NULL and direct row constructors use distinct native analysis paths.
This guard prevents an ordinary equality derivation from hiding either path. -/
def OrdinaryDistinctOperand : Advanced.Expr → Prop
  | .null | .row _ => False
  | _ => True

instance (expr : Advanced.Expr) : Decidable (OrdinaryDistinctOperand expr) := by
  unfold OrdinaryDistinctOperand
  split <;> infer_instance

/-- Explicit casts from pg_cast.dat, plus PostgreSQL's documented CoerceViaIO
rule for string-category sources or targets. This is not a common-type rule. -/
def explicitCastAllowed (source target : ScalarType) : Bool :=
  match source, target with
  | .array sourceElement, .array targetElement => explicitCastAllowed sourceElement targetElement
  | .catalogAtom .int2vector, .array t => explicitCastAllowed .smallInt t
  | .catalogAtom .oidvector, .array t => explicitCastAllowed (.catalogAtom .oid) t
  | .catalogAtom .oid, .int32 | .catalogAtom .oid, .int64
  | .smallInt, .catalogAtom .oid | .int32, .catalogAtom .oid | .int64, .catalogAtom .oid => true
  | .int32, .catalogAtom .internalChar | .catalogAtom .internalChar, .int32
  | .int32, .catalogAtom .money | .int64, .catalogAtom .money
  | .numeric _, .catalogAtom .money | .negativeScaleNumeric .., .catalogAtom .money
  | .catalogAtom .money, .numeric _ | .catalogAtom .money, .negativeScaleNumeric ..
  | .smallInt, .catalogAtom .regtype | .int32, .catalogAtom .regtype | .int64, .catalogAtom .regtype
  | .catalogAtom .regtype, .int32 | .catalogAtom .regtype, .int64
  | .catalogAtom .oid, .catalogAtom .regtype | .catalogAtom .regtype, .catalogAtom .oid
  | .catalogAtom .macaddr, .catalogAtom .macaddr8 | .catalogAtom .macaddr8, .catalogAtom .macaddr => true
  | .catalogAtom a, .catalogAtom b =>
    a == b || (ScalarType.catalogAtom b).singleRange? == some (.catalogAtom a)
  | .catalogAtom _, out => out.isString
  | source, .catalogAtom .xml | source, .catalogAtom .tid => source.isString
  | source, .catalogAtom other =>
    (other.geometry || (ScalarType.catalogAtom other).singleRange?.isSome ||
      other.stockInput || other == .regconfig || other == .regdictionary) && source.isString
  | _, _ =>
    source.unmodified == target.unmodified ||
    (source.numericRank.isSome && target.numericRank.isSome) ||
    source.isString || target.isString ||
    match source.unmodified, target.unmodified with
    | .int32, .bit _ | .int64, .bit _ | .bit _, .int32 | .bit _, .int64
    | .varbit _, .bit _ | .bit _, .varbit _ => true
    | .int32, .bool | .bool, .int32 => true
    | .date, .timestamp _ | .date, .timestampTZ _
    | .time _, .interval _ | .time _, .timeTZ _
    | .timestamp _, .date | .timestamp _, .time _ | .timestamp _, .timestampTZ _
    | .timestampTZ _, .date | .timestampTZ _, .time _ | .timestampTZ _, .timestamp _ | .timestampTZ _, .timeTZ _
    | .interval _, .time _ | .timeTZ _, .time _
    | .json, .jsonb | .jsonb, .json
    | .jsonb, .bool | .jsonb, .smallInt | .jsonb, .int32 | .jsonb, .int64
    | .jsonb, .numeric _ | .jsonb, .real | .jsonb, .doublePrecision => true
    | _, _ => false

def castAllowed (arg : ExprType) (target : ScalarType) : Bool :=
  match arg with | none => true | some type => explicitCastAllowed type.base target

/-- Scalar JSONB conversion keeps a conservative nullable result flag.
PostgreSQL 16 rejects JSON null in numeric/Boolean conversion at execution;
the flag does not promise successful conversion. Array casts propagate only
the outer array's nullability, independently of SQL NULL elements. -/
def castSignature (arg : ExprType) (target : ScalarType) : ExprType :=
  let jsonNull := match arg with
    | some type => type.base == .jsonb && (target == .bool || target.numericRank.isSome)
    | none => false
  some ⟨target, arg.nullable || jsonNull⟩

def patternSignature (a b : ExprType) : Option ExprType :=
  let accepts : ExprType → Bool := fun type => match type with | none => true | some t => t.base.isString
  if (accepts a && accepts b) || (acceptsBase .bytea a && acceptsBase .bytea b) then
    some (some ⟨.bool, a.nullable || b.nullable⟩) else none

/-- A conservative common comparison type, available separately from the
pairwise predicate signatures below. -/
def commonListBase (types : List ExprType) : Option ScalarType :=
  let concrete := types.filterMap (fun type => type.map ExactType.base)
  match concrete with
  | [] => some .text
  | first :: rest => rest.foldlM comparisonBase first

def comparisonListSignature (types : List ExprType) : Option ExprType :=
  match types with
  | [] => none
  | arg :: values =>
      -- Use the same pairwise operators as scalar comparisons, including
      -- integral operands compared with OID aliases.
      if values.all (fun value => (binarySignature .eq arg value).isSome) then
        some (some ⟨.bool, types.any ExprType.nullable⟩)
      else none

/-- Decimal token grammar, independent of the lexer/checker. The expression
judgment checks numeric storage separately. Arithmetic can still overflow
at execution time. -/
def decimalLexeme (text : String) : Bool := Id.run do
  let chars := text.toList
  let initial := chars.takeWhile Char.isDigit
  let mut rest := chars.dropWhile Char.isDigit
  let mut marker := false
  if rest.head? == some '.' then
    marker := true
    rest := rest.drop 1
    let fraction := rest.takeWhile Char.isDigit
    if initial.isEmpty && fraction.isEmpty then return false
    rest := rest.dropWhile Char.isDigit
  else if initial.isEmpty then return false
  if rest.head? == some 'e' || rest.head? == some 'E' then
    marker := true
    rest := rest.drop 1
    if rest.head? == some '+' || rest.head? == some '-' then rest := rest.drop 1
    if rest.isEmpty then return false
    rest := rest.dropWhile Char.isDigit
  return marker && rest.isEmpty

structure Diagnostic where
  code : String
  message : String
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Failure where
  | invalid (diagnostic : Diagnostic)
  | unsupported (diagnostic : Diagnostic)
  | inconclusive (diagnostic : Diagnostic)
  deriving Repr, BEq, DecidableEq, Inhabited

end SQLean.SelectContract
