import SQLean.SelectContract.Recursion
import SQLean.SelectContract.LiteralInput
import SQLean.SelectContract.Collation

/-! Independent declarative rules for the first SELECT contract milestone.
There is deliberately no import of any SELECT checker or expression inference
procedure. The judgments below are inductive derivations over the original AST.
They use the fixed scalar signature tables in Profile, never checker success.

The current milestone covers source-free and base-table join queries. More advanced
syntax retains the older assurance tiers until its own independent rules land.
-/
namespace SQLean.SelectContract
open Advanced

/-- AND and OR transform and coerce each operand in source order. Unknown
strings invoke boolin, while a concrete TEXT operand is a type mismatch. -/
def booleanOperand (literal : Option String) (type : ExprType) : LiteralInput.Outcome :=
  match literal with
  | some raw => LiteralInput.classify .bool raw
  | none => if acceptsBase .bool type then .accepted else .refused "42804"

/-- PostgreSQL resolves row comparisons one field at a time. Validate unknown
strings at each selected operator's input types. A subquery supplies already
typed columns on the right, represented here by absent input literals. -/
def rowLiteralInputs : List FunctionOverload → List (Option String) → List (Option String) → LiteralInput.Outcome
  | [], [], [] => .accepted
  | op :: ops, a :: as, b :: bs =>
      match comparisonLiteralInputs op.inputs false a b with
      | .accepted => rowLiteralInputs ops as bs
      | other => other
  | _, _, _ => .outside

def KeyWellFormed (names key : List Name) : Prop :=
  key ≠ [] ∧ key.Nodup ∧ ∀ name ∈ key, name ∈ names

instance (names key : List Name) : Decidable (KeyWellFormed names key) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def TableWellFormed (table : CatalogTable) : Prop :=
  table.name ≠ "" ∧ (∀ schema ∈ table.schema, schema ≠ "") ∧
  (table.columns.map Advanced.Column.name).Nodup ∧
  (∀ column ∈ table.columns, column.name ≠ "" ∧ DataTypeWellFormed column.type) ∧
  (∀ key ∈ table.uniqueKeys, KeyWellFormed (table.columns.map Advanced.Column.name) key) ∧
  (table.primaryKey = [] ∨ KeyWellFormed (table.columns.map Advanced.Column.name) table.primaryKey) ∧
  (table.namedKeys.map Prod.fst).Nodup ∧
  (∀ key ∈ table.namedKeys, key.1 ≠ "" ∧ KeyWellFormed (table.columns.map Advanced.Column.name) key.2) ∧
  ((table.columns.filter (·.primaryKey)).length ≤ 1) ∧
  ((table.columns.filter (·.primaryKey)).map Advanced.Column.name = [] ∨ table.primaryKey = [] ∨
    (table.columns.filter (·.primaryKey)).map Advanced.Column.name = table.primaryKey)

instance (table : CatalogTable) : Decidable (TableWellFormed table) :=
  by unfold TableWellFormed; infer_instance

/-- Catalog keys and exposed unqualified names are independently unique.
A legacy unknown-schema entry cannot double-register a qualified object. -/
def CatalogWellFormed (catalog : Catalog) : Prop :=
  (catalog.map CatalogTable.identity).Nodup ∧
  ((catalog.filter (·.exposeUnqualified)).map CatalogTable.name).Nodup ∧
  (∀ table ∈ catalog, ∀ other ∈ catalog,
    table.name = other.name → table.schema.isSome = other.schema.isSome) ∧
  ∀ table ∈ catalog, TableWellFormed table

instance (catalog : Catalog) : Decidable (CatalogWellFormed catalog) := by
  unfold CatalogWellFormed
  infer_instance

def ParametersWellFormed (params : ParameterEnv) : Prop :=
  (params.map ParameterBinding.index).Nodup ∧
  ∀ param ∈ params, 0 < param.index ∧ DataTypeWellFormed param.type

instance (params : ParameterEnv) : Decidable (ParametersWellFormed params) :=
  inferInstanceAs (Decidable (_ ∧ _))

def WellFormedEnvironment (catalog : Catalog) (params : ParameterEnv) : Prop :=
  CatalogWellFormed catalog ∧ ParametersWellFormed params

instance (catalog : Catalog) (params : ParameterEnv) : Decidable (WellFormedEnvironment catalog params) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- ALL supplied concrete types must belong to the fixed profile. Unsupported
metadata is not silently coerced through Advanced.DataType.sqlType. -/
def SupportedEnvironment (catalog : Catalog) (params : ParameterEnv) : Prop :=
  (∀ table ∈ catalog, table.schema ≠ some "pg_temp") ∧
  (∀ table ∈ catalog, ∀ col ∈ table.columns, concreteType col.type ≠ none) ∧
  (∀ param ∈ params, concreteType param.type ≠ none)

instance (catalog : Catalog) (params : ParameterEnv) : Decidable (SupportedEnvironment catalog params) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Parameter notation is a query-wide property. Numbered references can repeat;
anonymous references must be exactly 1,2,... in AST source order. -/
def NumberedPositive : Parameter → Prop
  | .numbered n => 0 < n
  | .anonymous _ => False

instance (parameter : Parameter) : Decidable (NumberedPositive parameter) := by
  cases parameter <;> unfold NumberedPositive <;> infer_instance

def ParameterOrder (uses : List Parameter) : Prop :=
  (∀ use ∈ uses, NumberedPositive use) ∨
  uses = (List.range uses.length).map (fun n => Parameter.anonymous (n + 1))

instance (uses : List Parameter) : Decidable (ParameterOrder uses) :=
  inferInstanceAs (Decidable (_ ∨ _))

def parameterIndex : Parameter → Nat
  | .numbered n | .anonymous n => n

/-- Nullability comes from explicit declarations and explicit primary-key
metadata. Predicate-based refinements are absent. -/
def columnNullable (table : CatalogTable) (col : Advanced.Column) : Bool :=
  !(col.primaryKey || table.primaryKey.contains col.name || col.nullable == some false)

inductive TableColumns (table : CatalogTable) : List Advanced.Column → List OutputColumn → Prop where
  | nil : TableColumns table [] []
  | cons (supported : concreteType col.type = some base)
      (tail : TableColumns table cols bindings) :
      TableColumns table (col :: cols)
        (⟨col.name, ⟨base, columnNullable table col⟩, tableColumnCollation table col base⟩ :: bindings)

/-- A unique relation namespace is selected before looking up its column. -/
def Resolves (scope : Scope) (qualifier : Option Name) (name : Name) (column : OutputColumn)
    (schema : Option Name := none) : Prop :=
  (scope.columns qualifier schema).filter (fun col => col.name == name) = [column]

instance (scope : Scope) (qualifier : Option Name) (name : Name) (column : OutputColumn)
    (schema : Option Name) : Decidable (Resolves scope qualifier name column schema) :=
  inferInstanceAs (Decidable (_ = _))

/-- Only a derived range or ordinary CTE supplies an anonymous whole row.
A physical table has a named composite type. A range function may instead
denote its sole scalar result. In both cases OID 2249 would be premature. -/
def anonymousWholeRow (scope : Scope) (qualifier : Option Name) (name : Name)
    (schema : Option Name) : Option ExactType := do
  guard (qualifier.isNone && schema.isNone && !scope.output.any (·.name == name))
  let [relation] := scope.matchingRelations name | none
  guard (relation.origin == .derived || relation.origin == .cte)
  return ⟨.catalogAtom .anonymousRecord,relation.nullable⟩

/-- ROW uses the generated field names f1, f2, ... . A direct projection
can expose a concrete field without looking up an external tuple descriptor.
Unknown and collatable fields need their own descriptor and collation rules. -/
def constructorField (name : Name) (fields : List ScalarInput) : Option ExactType := do
  let (input,_) ← fields.zipIdx.find? (fun entry => name == "f" ++ toString (entry.2+1))
  let .known t := input | none
  guard (!t.base.collatable)
  return t

/-- Fail only after the first argument fixes the polymorphic type.
For the two-argument form there is exactly one stock JSON or JSONB
input. An explicit TEXT argument cannot replace the unknown literal.
A bad literal in a set-returning call fails before column binding. -/
def populateRecordError? (name : Name) (inputs : List ScalarInput)
    (literals : List (Option String)) : Option String := do
  let binary := ["jsonb_populate_record","jsonb_populate_recordset"].contains name
  guard (binary || ["json_populate_record","json_populate_recordset"].contains name)
  let [first,document] := inputs | none
  guard (first.base.any fun t => t.arrayElement == .catalogAtom .anonymousRecord)
  let target := if binary then ScalarType.jsonb else .json
  if document.base.any (fun t => [ScalarType.text,.json,.jsonb].contains t && t != target) then
    return "42883"
  guard (document == .unknown false)
  let [none,some text] := literals | none
  let .refused state := LiteralInput.classify target text | none
  return state

def rowConstructor : Advanced.Expr → Bool
  | .row _ => true
  | _ => false

/-- transformAExprOp recognizes a bare sublink on the right of a row
constructor before transforming either operand to an ordinary scalar.
This transformation is intentionally asymmetric. -/
def rowComparisonRight : Advanced.Expr → Bool
  | .row _ | .scalarQuery _ => true
  | _ => false

def rowComparisonOperator : BinOp → Option ComparisonOp
  | .eq => some .eq | .ne => some .ne
  | .lt => some .lt | .le => some .le | .gt => some .gt | .ge => some .ge
  | _ => none

/-- Transient tuple types are admitted in expression casts and in a
function's column definition list. They do not become available to
persistent declarations through concreteType. -/
def recordTarget (target : DataType) : Bool :=
  match target.name.scalarBase with
  | .named ns "record" => ns.all (· == "pg_catalog")
  | _ => false

/-- An identity cast can leave a RowExpr after transformation. Such an
operand needs tuple-specific analysis in DISTINCT, IN and ANY/ALL even
though ordinary binary operators distinguish the raw cast syntax. -/
def possibleRowSource : Advanced.Expr → Bool
  | .row _ | .cast .. => true
  | _ => false

def identityRowCast : Advanced.Expr → Bool
  | .cast arg target => recordTarget target && !target.name.isArray && possibleRowSource arg
  | _ => false

def distinctScalarOperator (a b : Advanced.Expr) (selected : Option FunctionOverload) :=
  if identityRowCast a && identityRowCast b then none else selected

/-- A bare left constructor in IN and ANY/ALL requires a separate
comparison for every field, even when the child returns just one record. -/
def scalarSubqueryOperator (arg : Advanced.Expr) (selected : Option FunctionOverload) :=
  if rowConstructor arg || identityRowCast arg then none else selected

/-- Record OID equality alone never justifies constructor pair comparisons.
For IN lists of fully typed integer fields every pair has a strict equality
operator, including mixed integer widths. All other constructor lists remain
outside this rule. -/
def rowIntegerLiteral : Advanced.Expr → Bool
  | .literal v => match v with | .int n => n ≤ 9223372036854775807 | _ => false
  | _ => false

def integerRowField : Advanced.Expr → Bool
  | .cast arg target =>
    rowIntegerLiteral arg && (concreteType target).any (fun t => [ScalarType.smallInt,.int32,.int64].contains t)
  | e => rowIntegerLiteral e

def integerRowWidth : Advanced.Expr → Option Nat
  | .row fields => if !fields.isEmpty && fields.all integerRowField then some fields.length else none
  | _ => none

def comparisonListShape (exprs : List Advanced.Expr) (types : List ExprType) : Bool :=
  if types.any (fun t => t.any (·.base == .catalogAtom .anonymousRecord)) then
    match exprs.map integerRowWidth with
    | some n :: tail => tail.all (· == some n)
    | _ => false
  else true

/-- Direct array-to-array casts must use target-directed element coercion.
Allowing the ordinary inferred-array route would invent transitive casts. -/
def validBitLiteral (value : Value) (target : DataType) : Bool :=
  match value, target.name.inStockCatalog with
  | .text s, .bit | .text s, .varbit | .text s, .named (some "pg_catalog") "bit" => LiteralInput.bitDigits s
  | .text _, .array elem | .text _, .declaredArray elem .. => !(elem.scalarBase matches .bit | .varbit)
  | _, _ => true

/-- Decimal block and offset components within PostgreSQL's unsigned storage widths. -/
def tidLiteral (s : String) : Bool := Id.run do
  let s := s.trimAscii.toString
  unless s.startsWith "(" && s.endsWith ")" do return false
  let [block,offset] := ((s.drop 1).dropEnd 1).toString.splitOn "," | return false
  let dec := fun (x : String) (limit : Nat) => x.trimAsciiStart.toString.toNat?.any (· < limit)
  return dec block 4294967296 && dec offset 65536

/-- Coercion through text invokes regclassin at execution. Only known text
expressions qualify. A bare string instead requires immediate relation lookup
in the nominal catalog, and is deliberately excluded from this rule. -/
def isRegclassTarget (target : DataType) : Bool :=
  target.modifiers.isEmpty && match target.name with
    | .named none "regclass" | .named (some "pg_catalog") "regclass" => true
    | _ => false

/-- Explicit, unmodified pg_catalog cast targets have a known identity even
when the same spelling would name a domain in a routine declaration.
Use these names for transient expressions and FROM result descriptors.
Persistent declarations still require their own catalog bindings. The one-byte pg_catalog."char" is distinct from SQL CHAR. -/
def expressionScalarType (target : DataType) : Option ScalarType :=
  (concreteType target).orElse fun _ => match target.name, target.modifiers with
  | .named (some "pg_catalog") "numeric", [] => some (.numeric [])
  | .named (some "pg_catalog") "varchar", [] => some (.varchar [])
  | .named (some "pg_catalog") "text", [] => some .text
  | .named (some "pg_catalog") "name", [] => some .name
  | .named (some "pg_catalog") "bytea", [] => some .bytea
  | .named (some "pg_catalog") "date", [] => some .date
  | .named (some "pg_catalog") "time", [] => some (.time [])
  | .named (some "pg_catalog") "timestamp", [] => some (.timestamp [])
  | .named (some "pg_catalog") "interval", [] => some (.interval [])
  | .named (some "pg_catalog") "json", [] => some .json
  | .named (some "pg_catalog") "jsonb", [] => some .jsonb
  | .named (some "pg_catalog") "uuid", [] => some .uuid
  | _, _ => none

def transientType (target : DataType) : Option ScalarType :=
  (expressionScalarType target).orElse fun _ => do
    guard (recordTarget target && target.modifiers.isEmpty)
    let row := ScalarType.catalogAtom .anonymousRecord
    return if target.name.isArray then row.asArray else row

/-- An already typed string can invoke record_in at execution. Unknown
string constants instead undergo analysis-time input and require a tuple
descriptor. In particular, an unknown SQL NULL is distinct from text. -/
def recordInput (input : ScalarInput) (target : ScalarType) : Bool :=
  match input with
  | .unknown nullable => nullable
  | .known value => value.base == target || value.base.isString ||
      (target.isArray && value.base.isArray && value.base.arrayElement.isString)

def expressionCastAllowed (raw : ExprType) (input : ScalarInput) (target : ScalarType) : Bool :=
  if target.arrayElement == .catalogAtom .anonymousRecord then recordInput input target
  else if target == .catalogAtom .oid && raw.any (·.base.isString) then true
  else castAllowed raw target

def expressionArrayCast (target : ScalarType) (inputs : List ScalarInput) : Bool :=
  if let some elem := vectorElement? target then
    inputs.all fun input => input.base.all fun source =>
      explicitCastAllowed source elem ||
        (elem == .catalogAtom .oid &&
          (source.isString || [ScalarType.smallInt,.int32,.int64,.catalogAtom .regclass].contains source))
  else if target.arrayElement == .catalogAtom .anonymousRecord then
    let element := if inputs.any (fun a => a.base.any ScalarType.isArray) then target else target.arrayElement
    target.isArray && inputs.all (recordInput · element)
  else arrayCastSignature target inputs

def collationCastTarget (target : DataType) : Option ScalarType :=
  (transientType target).orElse fun _ => if isRegclassTarget target then some (.catalogAtom .regclass) else none

/-- COLLATE preserves the unknown literal until coercion. An intervening
explicit type conversion ends the literal input obligation. -/
def collatedCastInput (expr : Advanced.Expr) (target : DataType) : LiteralInput.Outcome :=
  match functionStringLiteral expr, expressionScalarType target with
  | some text, some base => LiteralInput.classify base text
  | _, _ => .accepted

def OrdinaryCast : Advanced.Expr → DataType → Prop
  | .collate child _, target => collatedCastInput child target = .accepted
  | .array _, target => target.name.isArray = false ∧
      ((concreteType target).bind vectorElement?).isNone = true
  | .literal value, target =>
    if target.name.inStockCatalog.scalarBase matches .bit | .varbit | .named (some "pg_catalog") "bit" then
      validBitLiteral value target = true
    else if let some (.catalogAtom atom) := concreteType target then
      if atom.geometry then match value with
        | .text s => atom == .point ∧ pointLiteral s = true
        | _ => True
      else if (ScalarType.catalogAtom atom).singleRange?.isSome ||
          atom.stockInput || atom == .oid || atom == .regconfig || atom == .regdictionary then
        match value with
        | .text s => LiteralInput.classify (.catalogAtom atom) s = .accepted
        | _ => True
      else if atom == .tid then match value with | .text s => tidLiteral s = true | _ => True
      else if atom == .xml then match value with | .text s => simpleXmlDocument s = true | _ => True
      else True
    else if target.name.scalarBase == .named (some "pg_catalog") "xml" then
      match value with | .text s => target.name.isArray = false ∧ simpleXmlDocument s = true | _ => True
    else match value, expressionScalarType target with
      | .text s, some ty => LiteralInput.classify ty s = .accepted
      | _, _ => True
  | _, _ => True

instance (expr : Advanced.Expr) (target : DataType) : Decidable (OrdinaryCast expr target) := by
  unfold OrdinaryCast
  repeat' first | split | infer_instance

/-- Cast context reaches raw nested constructors, not arbitrary expressions. -/
def OrdinaryArrayElement : Advanced.Expr → Prop
  | .array _ => False
  | _ => True

instance (expr : Advanced.Expr) : Decidable (OrdinaryArrayElement expr) := by
  unfold OrdinaryArrayElement
  split <;> infer_instance

/-- FOR-only SUBSTRING inserts an explicit INT32 cast. This conversion is
not an implicit positional-argument coercion and carries its own evidence. -/
inductive SubstringLengthValid : ScalarInput → ExactType → Prop where
  | unknown (nullable : Bool) :
      SubstringLengthValid (.unknown nullable) ⟨.int32, nullable⟩
  | known (allowed : explicitCastAllowed input.base .int32 = true)
      (result : castSignature (some input) .int32 = some target) :
      SubstringLengthValid (.known input) target

/-- Native call argument order is separate from lexical expression order.
Only FOR-only inserts arguments/conversion; FOR/FROM permutes typed inputs,
while the independent expression derivation retains original parameter uses. -/
inductive SubstringArguments : Advanced.SubstringForm → List ScalarInput → List ScalarInput → Prop where
  | from : SubstringArguments .from [subject, start] [subject, start]
  | fromFor : SubstringArguments .fromFor [subject, start, length] [subject, start, length]
  | forFrom : SubstringArguments .forFrom [subject, length, start] [subject, start, length]
  | similar : SubstringArguments .similar [subject, pattern, escape] [subject, pattern, escape]
  | forOnly (conversion : SubstringLengthValid length target) :
      SubstringArguments .forOnly [subject, length]
        [subject, .known ⟨.int32, false⟩, .known target]

/-- Lexical arguments select declared slots. The positional counter advances
only across the initial positional prefix; once a named argument occurs no
later positional constructor applies. Names are matched exactly. -/
inductive ArgumentAssignments (parameters : List Name) :
    Nat → Bool → List (Option Name) → List ScalarInput → List (Nat × ScalarInput) → Prop where
  | nil : ArgumentAssignments parameters next namedSeen [] [] []
  | positional (range : next < parameters.length)
      (tail : ArgumentAssignments parameters (next + 1) false names inputs assignments) :
      ArgumentAssignments parameters next false (none :: names) (input :: inputs)
        ((next, input) :: assignments)
  | named (identity : parameters[index]? = some name)
      (tail : ArgumentAssignments parameters next true names inputs assignments) :
      ArgumentAssignments parameters next namedSeen (some name :: names) (input :: inputs)
        ((index, input) :: assignments)

/-- A declared slot is either explicitly supplied or obtains its catalog
constant default. Only absent slots may use defaults. -/
inductive ArgumentSlot (assignments : List (Nat × ScalarInput)) (index : Nat)
    (parameter : FunctionParameter) : ScalarInput → Prop where
  | supplied (found : assignments.find? (fun entry => entry.1 == index) = some (index, input)) :
      ArgumentSlot assignments index parameter input
  | defaulted (absent : assignments.find? (fun entry => entry.1 == index) = none)
      (defaultValue : parameter.defaultValue = some value) :
      ArgumentSlot assignments index parameter value.input

inductive ArgumentSlots (assignments : List (Nat × ScalarInput)) :
    Nat → List FunctionParameter → List ScalarInput → Prop where
  | nil : ArgumentSlots assignments next [] []
  | cons (head : ArgumentSlot assignments next parameter input)
      (tail : ArgumentSlots assignments (next + 1) parameters inputs) :
      ArgumentSlots assignments next (parameter :: parameters) (input :: inputs)

/-- Unique slot assignment rules out duplicate names and a named argument
colliding with a positional prefix. Slot order never changes lexical uses. -/
inductive ArgumentsBound (parameters : List FunctionParameter)
    (names : List (Option Name)) (inputs : List ScalarInput) : List ScalarInput → Prop where
  | intro (assignment : ArgumentAssignments (parameters.map FunctionParameter.name)
        0 false names inputs assignments)
      (unique : (assignments.map Prod.fst).Nodup)
      (slots : ArgumentSlots assignments 0 parameters callInputs) :
      ArgumentsBound parameters names inputs callInputs

/-- The query relation is a strictly positive parameter. Its CTE environment
is an index, so nested expression queries inherit exactly the visible bindings. -/
abbrev SubqueryJudgment := CTEEnv → Advanced.Query → List OutputColumn → List Parameter → Prop

/-- Legacy expression-only entry points have no child-query capability. -/
def NoSubqueries : SubqueryJudgment := fun _ _ _ _ => False

set_option inductive.autoPromoteIndices false in
mutual
  inductive ExprValidCore (subqueries : SubqueryJudgment) (params : ParameterEnv) :
      CTEEnv → Scope → Advanced.Expr → ExprType → List Parameter → Prop where
    | int (range : n ≤ 2147483647) : ExprValidCore subqueries params env scope (.literal (.int n)) (some ⟨.int32, false⟩) []
    | bigInt (large : 2147483647 < n) (range : n ≤ 9223372036854775807) :
        ExprValidCore subqueries params env scope (.literal (.int n)) (some ⟨.int64, false⟩) []
    | numericInt (large : 9223372036854775807 < n) :
        ExprValidCore subqueries params env scope (.literal (.int n)) (some ⟨.numeric [], false⟩) []
    | decimal (lexical : decimalLexeme lexeme = true) (fits : LiteralInput.numericFits lexeme = true) :
        ExprValidCore subqueries params env scope (.decimal lexeme) (some ⟨.numeric [], false⟩) []
    | minInt32 : ExprValidCore subqueries params env scope (.unary .neg (.literal (.int 2147483648)))
        (some ⟨.int32, false⟩) []
    | minInt64 : ExprValidCore subqueries params env scope (.unary .neg (.literal (.int 9223372036854775808)))
        (some ⟨.int64, false⟩) []
    | foldedInteger (folded : rawIntegerValue expr = some value) :
        ExprValidCore subqueries params env scope expr (some ⟨foldedIntegerType value, false⟩) []
    | text : ExprValidCore subqueries params env scope (.literal (.text value)) (some ⟨.text, false⟩) []
    | bool : ExprValidCore subqueries params env scope (.literal (.bool value)) (some ⟨.bool, false⟩) []
    | null : ExprValidCore subqueries params env scope .null none []
    | contextValue : ExprValidCore subqueries params env scope (.contextValue value) (some (contextValueType value)) []
    | parameter (present : binding ∈ params) (identity : binding.index = parameterIndex parameter)
        (supported : concreteType binding.type = some base) :
        ExprValidCore subqueries params env scope (.parameter parameter) (some ⟨base.unmodified, binding.nullable⟩) [parameter]
    | column (resolved : Resolves scope qualifier name column schema) :
        ExprValidCore subqueries params env scope (.column qualifier name schema) (some column.type) []
    | wholeRow (binding : anonymousWholeRow scope qualifier name schema = some t) :
        ExprValidCore subqueries params env scope (.column qualifier name schema) (some t) []
    | constructedRow (args : ExprListValidCore subqueries params env scope es ts uses)
        (width : es.length ≤ 1664) :
        ExprValidCore subqueries params env scope (.row es) (some ⟨.catalogAtom .anonymousRecord,false⟩) uses
    | constructorProjection (args : ExprListValidCore subqueries params env scope es ts uses)
        (width : es.length ≤ 1664) (field : constructorField name (scalarInputs es ts) = some t) :
        ExprValidCore subqueries params env scope (.fieldSelect (.row es) name) (some t) uses
    | binary (left : ExprValidCore subqueries params env scope a ta ua) (right : ExprValidCore subqueries params env scope b tb ub)
        (ordinary : (rowConstructor a && rowComparisonRight b) = false)
        (signature : binarySignature op ta tb = some result) :
        ExprValidCore subqueries params env scope (.binary op a b) result (ua ++ ub)
    | logical (opValid : op = .and ∨ op = .or)
        (left : ExprValidCore subqueries params env scope a ta ua)
        (right : ExprValidCore subqueries params env scope b tb ub)
        (first : booleanOperand (functionStringLiteral a) ta = .accepted)
        (second : booleanOperand (functionStringLiteral b) tb = .accepted) :
        ExprValidCore subqueries params env scope (.binary op a b)
          (some ⟨.bool, ta.nullable || tb.nullable⟩) (ua ++ ub)
    | notLiteral (admitted : LiteralInput.boolean raw = true) :
        ExprValidCore subqueries params env scope (.unary .not (.literal (.text raw)))
          (some ⟨.bool, false⟩) []
    | literalArithmetic (left : ExprValidCore subqueries params env scope a ta ua)
        (right : ExprValidCore subqueries params env scope b tb ub)
        (signature : literalArithmeticSignature op (pgStringLiteral a) (pgStringLiteral b) ta tb = some base) :
        ExprValidCore subqueries params env scope (.binary op a b)
          (some ⟨base, ta.nullable || tb.nullable⟩) (ua ++ ub)
    | literalComparison (left : ExprValidCore subqueries params env scope a ta ua)
        (right : ExprValidCore subqueries params env scope b tb ub)
        (signature : literalComparisonInput op (pgStringLiteral a) (pgStringLiteral b) ta tb = .accepted) :
        ExprValidCore subqueries params env scope (.binary op a b)
          (some ⟨.bool, ta.nullable || tb.nullable⟩) (ua ++ ub)
    | concat (left : ExprValidCore subqueries params env scope a ta ua) (right : ExprValidCore subqueries params env scope b tb ub)
        (signature : concatSignature (scalarInput a ta) (scalarInput b tb) = some selected)
        (literals : comparisonLiteralInputs selected.inputs false (pgStringLiteral a) (pgStringLiteral b) = .accepted) :
        ExprValidCore subqueries params env scope (.concat a b)
          (some ⟨selected.output, (scalarInput a ta).nullable || (scalarInput b tb).nullable⟩)
          (ua ++ ub)
    | arrayConcat (left : ExprValidCore subqueries params env scope a ta ua) (right : ExprValidCore subqueries params env scope b tb ub)
        (signature : arrayConcatSignature (scalarInput a ta) (scalarInput b tb) = some selected)
        (literals : commonLiteralInputs selected.output [pgStringLiteral a, pgStringLiteral b] = .accepted) :
        ExprValidCore subqueries params env scope (.concat a b)
          (some ⟨selected.output,
            selected.operator.nullable (scalarInput a ta).nullable (scalarInput b tb).nullable⟩)
          (ua ++ ub)
    | rowComparison (left : ExprListValidCore subqueries params env scope a ta ua)
        (right : ExprListValidCore subqueries params env scope b tb ub)
        (signature : rowComparisonSignature op (scalarInputs a ta) (scalarInputs b tb) = some selected)
        (literals : rowLiteralInputs selected (a.map functionStringLiteral) (b.map functionStringLiteral) = .accepted) :
        ExprValidCore subqueries params env scope (.binary op.toBinOp (.row a) (.row b))
          (some ⟨.bool, true⟩) (ua ++ ub)
    | distinctScalar (left : ExprValidCore subqueries params env scope a ta ua)
        (right : ExprValidCore subqueries params env scope b tb ub)
        (ordinaryLeft : OrdinaryDistinctOperand a) (ordinaryRight : OrdinaryDistinctOperand b)
        (signature : distinctScalarOperator a b (distinctSignature (scalarInput a ta) (scalarInput b tb)) = some selected)
        (literals : comparisonLiteralInputs selected.inputs false (functionStringLiteral a) (functionStringLiteral b) = .accepted) :
        ExprValidCore subqueries params env scope (.distinctFrom a b negated) (some ⟨.bool, false⟩) (ua ++ ub)
    | distinctNullLeft (arg : ExprValidCore subqueries params env scope a ta uses) :
        ExprValidCore subqueries params env scope (.distinctFrom .null a negated) (some ⟨.bool, false⟩) uses
    | distinctNullRight (arg : ExprValidCore subqueries params env scope a ta uses) :
        ExprValidCore subqueries params env scope (.distinctFrom a .null negated) (some ⟨.bool, false⟩) uses
    | distinctRows (left : ExprListValidCore subqueries params env scope a ta ua)
        (right : ExprListValidCore subqueries params env scope b tb ub)
        (signature : rowDistinctSignature (scalarInputs a ta) (scalarInputs b tb) = some selected)
        (literals : rowLiteralInputs selected (a.map functionStringLiteral) (b.map functionStringLiteral) = .accepted) :
        ExprValidCore subqueries params env scope (.distinctFrom (.row a) (.row b) negated)
          (some ⟨.bool, false⟩) (ua ++ ub)
    /-- The native raw-NULL rewrite tests the whole constructed row, not its fields. -/
    | distinctRowNullLeft (args : ExprListValidCore subqueries params env scope es ts uses) :
        ExprValidCore subqueries params env scope (.distinctFrom .null (.row es) negated) (some ⟨.bool, false⟩) uses
    | distinctRowNullRight (args : ExprListValidCore subqueries params env scope es ts uses) :
        ExprValidCore subqueries params env scope (.distinctFrom (.row es) .null negated) (some ⟨.bool, false⟩) uses
    | unary (arg : ExprValidCore subqueries params env scope a ta uses) (signature : unarySignature op ta = some result)
        (ordinary : OrdinaryUnary op a) :
        ExprValidCore subqueries params env scope (.unary op a) result uses
    | isNull (arg : ExprValidCore subqueries params env scope a ta uses) :
        ExprValidCore subqueries params env scope (.isNull a negated) (some ⟨.bool, false⟩) uses
    /-- Field-sensitive row null tests. The negated form is native IS NOT NULL,
    not Boolean negation of IS NULL when fields mix NULL and non-NULL values. -/
    | isNullRow (args : ExprListValidCore subqueries params env scope es ts uses) :
        ExprValidCore subqueries params env scope (.isNull (.row es) negated) (some ⟨.bool, false⟩) uses
    | pattern (arg : ExprValidCore subqueries params env scope a ta ua) (pattern : ExprValidCore subqueries params env scope b tb ub)
        (signature : patternSignature ta tb = some result) :
        ExprValidCore subqueries params env scope (.pattern a b false) result (ua ++ ub)
    | ilike (arg : ExprValidCore subqueries params env scope a ta ua) (pattern : ExprValidCore subqueries params env scope b tb ub)
        (signature : stringMatchSignature (scalarInput a ta) (scalarInput b tb) = some selected) :
        ExprValidCore subqueries params env scope (.pattern a b true)
          (some ⟨.bool, (scalarInput a ta).nullable || (scalarInput b tb).nullable⟩) (ua ++ ub)
    | regex (arg : ExprValidCore subqueries params env scope a ta ua) (pattern : ExprValidCore subqueries params env scope b tb ub)
        (signature : stringMatchSignature (scalarInput a ta) (scalarInput b tb) = some selected) :
        ExprValidCore subqueries params env scope (.regex a b insensitive negated)
          (some ⟨.bool, (scalarInput a ta).nullable || (scalarInput b tb).nullable⟩) (ua ++ ub)
    | extract (arg : ExprValidCore subqueries params env scope a ta uses)
        (signature : extractSignature (scalarInput a ta) = some selected) :
        ExprValidCore subqueries params env scope (.extract field a)
          (some ⟨selected.output, extractNullable (scalarInput a ta)⟩) uses
    | jsonAccess (arg : ExprValidCore subqueries params env scope a ta ua) (key : ExprValidCore subqueries params env scope b tb ub)
        (signature : jsonAccessSignature op (scalarInput a ta) (scalarInput b tb) = some selected)
        (literals : comparisonLiteralInputs selected.inputs false (pgStringLiteral a) (pgStringLiteral b) = .accepted) :
        ExprValidCore subqueries params env scope (.jsonAccess op a b) (some ⟨selected.output, true⟩) (ua ++ ub)
    | jsonExistence (arg : ExprValidCore subqueries params env scope a ta ua) (keys : ExprValidCore subqueries params env scope b tb ub)
        (signature : jsonExistenceSignature op (scalarInput a ta) (scalarInput b tb) = some selected)
        (literals : comparisonLiteralInputs selected.inputs false (pgStringLiteral a) (pgStringLiteral b) = .accepted) :
        ExprValidCore subqueries params env scope (.jsonExistence op a b)
          (some ⟨selected.output, (scalarInput a ta).nullable || (scalarInput b tb).nullable⟩) (ua ++ ub)
    | containment (left : ExprValidCore subqueries params env scope a ta ua) (right : ExprValidCore subqueries params env scope b tb ub)
        (signature : jsonContainmentSignature (scalarInput a ta) (scalarInput b tb) = some selected)
        (literals : comparisonLiteralInputs selected.inputs false (pgStringLiteral a) (pgStringLiteral b) = .accepted) :
        ExprValidCore subqueries params env scope (.containment a b containedBy)
          (some ⟨.bool, (scalarInput a ta).nullable || (scalarInput b tb).nullable⟩) (ua ++ ub)
    | arrayContainment (left : ExprValidCore subqueries params env scope a ta ua) (right : ExprValidCore subqueries params env scope b tb ub)
        (signature : collectionPredicateSignature (some containedBy) (scalarInput a ta) (scalarInput b tb) = some selected)
        (literals : comparisonLiteralInputs selected.inputs false (pgStringLiteral a) (pgStringLiteral b) = .accepted) :
        ExprValidCore subqueries params env scope (.containment a b containedBy)
          (some ⟨.bool, (scalarInput a ta).nullable || (scalarInput b tb).nullable⟩) (ua ++ ub)
    | overlap (left : ExprValidCore subqueries params env scope a ta ua) (right : ExprValidCore subqueries params env scope b tb ub)
        (signature : collectionPredicateSignature none (scalarInput a ta) (scalarInput b tb) = some selected)
        (literals : comparisonLiteralInputs selected.inputs false (pgStringLiteral a) (pgStringLiteral b) = .accepted) :
        ExprValidCore subqueries params env scope (.overlap a b)
          (some ⟨selected.output, (scalarInput a ta).nullable || (scalarInput b tb).nullable⟩) (ua ++ ub)
    | regclassCast (arg : ExprValidCore subqueries params env scope a ta uses)
        (typed : (scalarInput a ta).base = some .text)
        (declaration : DataTypeWellFormed target) (stock : isRegclassTarget target = true) :
        ExprValidCore subqueries params env scope (.cast a target) (castSignature ta (.catalogAtom .regclass)) uses
    | cast (arg : ExprValidCore subqueries params env scope a ta uses) (supported : transientType target = some base)
        (declaration : DataTypeWellFormed target) (allowed : expressionCastAllowed ta (scalarInput a ta) base = true)
        (ordinary : OrdinaryCast a target) :
        ExprValidCore subqueries params env scope (.cast a target) (castSignature ta base) uses
    /-- Name lookup and collatability are certified by the paired independent
    collation judgment. This judgment records only the preserved scalar type. -/
    | collate (arg : ExprValidCore subqueries params env scope a ta uses) :
        ExprValidCore subqueries params env scope (.collate a name) ta uses
    | array (args : ExprListValidCore subqueries params env scope es ts uses)
        (signature : arraySignature (scalarInputs es ts) = some result)
        (literals : arrayLiteralInputs result.base (scalarInputs es ts) (es.map pgStringLiteral) = .accepted) :
        ExprValidCore subqueries params env scope (.array es) (some result) uses
    | castArray (args : ArrayValidCore subqueries params env scope base es uses)
        (supported : transientType target = some base) (declaration : DataTypeWellFormed target) :
        ExprValidCore subqueries params env scope (.cast (.array es) target) (some ⟨base, false⟩) uses
    | pgScalar (args : ExprListValidCore subqueries params env scope es ts uses)
        (signature : pgFormSelection form (scalarInputs es ts) (es.map pgStringLiteral) (es.map pgColumnName) = .ok selected) :
        ExprValidCore subqueries params env scope (.pgScalar form es) (some selected.result) uses
    | substring (args : ExprListValidCore subqueries params env scope es ts uses)
        (arguments : SubstringArguments form (scalarInputs es ts) callInputs)
        (signature : resolveOverload substringCatalog callInputs = some selected)
        (literals : substringLiteralInputs form selected.inputs (es.map pgStringLiteral) = .accepted) :
        ExprValidCore subqueries params env scope (.substring form es)
          (some ⟨selected.output, substringNullable selected callInputs⟩) uses
    | defaultCall (args : ExprListValidCore subqueries params env scope es ts uses)
        (callee : builtinName name = some "make_interval")
        (binding : ArgumentsBound makeIntervalParameters (es.map fun _ => none)
          (scalarInputs es ts) callInputs)
        (signature : makeIntervalSignature callInputs = some result)
        (literals : intervalLiteralInputs (es.map fun _ => none) (es.map pgStringLiteral) = .accepted) :
        ExprValidCore subqueries params env scope (.call name es) (some result) uses
    | pathNamed (args : ExprListValidCore subqueries params env scope (arguments.map CallArgument.expression) ts uses)
        (callee : builtinName name = some functionName)
        (signature : namedScalarSignature functionName (arguments.map CallArgument.name?)
          (scalarInputs (arguments.map CallArgument.expression) ts) = some selected)
        (literals : positionalLiteralInputs selected.inputs
          ((arguments.map CallArgument.expression).map pgStringLiteral) = .accepted) :
        ExprValidCore subqueries params env scope (.namedCall name arguments) (some ⟨selected.output,true⟩) uses
    | namedCall (args : ExprListValidCore subqueries params env scope (arguments.map CallArgument.expression) ts uses)
        (callee : builtinName name = some "make_interval")
        (binding : ArgumentsBound makeIntervalParameters (arguments.map CallArgument.name?)
          (scalarInputs (arguments.map CallArgument.expression) ts) callInputs)
        (signature : makeIntervalSignature callInputs = some result)
        (literals : intervalLiteralInputs (arguments.map CallArgument.name?)
          ((arguments.map CallArgument.expression).map pgStringLiteral) = .accepted) :
        ExprValidCore subqueries params env scope (.namedCall name arguments) (some result) uses
    | call (args : ExprListValidCore subqueries params env scope es ts uses)
        (signature : callSignature name (scalarInputs es ts) = some result)
        (literals : functionLiteralInputs name (scalarInputs es ts)
          (es.map functionStringLiteral) (es.all castOperand) = .accepted) :
        ExprValidCore subqueries params env scope (.call name es) (some result) uses
    | coalesce (args : ExprListValidCore subqueries params env scope es ts uses)
        (signature : coalesceSignature (scalarInputs es ts) = some result)
        (literals : commonLiteralInputs result.base (es.map pgStringLiteral) = .accepted) :
        ExprValidCore subqueries params env scope (.coalesce es) (some result) uses
    | greatest (args : ExprListValidCore subqueries params env scope es ts uses)
        (signature : extremumSignature (scalarInputs es ts) = some result)
        (literals : commonLiteralInputs result.base (es.map pgStringLiteral) = .accepted) :
        ExprValidCore subqueries params env scope (.greatest es) (some result) uses
    | least (args : ExprListValidCore subqueries params env scope es ts uses)
        (signature : extremumSignature (scalarInputs es ts) = some result)
        (literals : commonLiteralInputs result.base (es.map pgStringLiteral) = .accepted) :
        ExprValidCore subqueries params env scope (.least es) (some result) uses
    | nullIf (left : ExprValidCore subqueries params env scope a ta ua) (right : ExprValidCore subqueries params env scope b tb ub)
        (signature : nullIfSignature (scalarInput a ta) (scalarInput b tb) = some result)
        (literals : commonLiteralInputs result.base [pgStringLiteral a, pgStringLiteral b] = .accepted) :
        ExprValidCore subqueries params env scope (.nullIf a b) (some result) (ua ++ ub)
    | caseExpr (operand : OptionalExprValidCore subqueries params env scope a ta ua)
        (branches : BranchesValidCore subqueries params env scope bs conditions results ub)
        (otherwise : OptionalExprValidCore subqueries params env scope e te ue)
        (signature : caseSignature (a.map fun expr => scalarInput expr ta)
          (scalarInputs (bs.map Prod.fst) conditions) (scalarInputs (bs.map Prod.snd) results)
          ((e.map fun expr => scalarInput expr te).getD (.unknown true)) = some result)
        (literals : caseLiteralInputs (a.map fun expr => scalarInput expr ta)
          (bs.map fun pair => pgStringLiteral pair.1) result.base (e.bind pgStringLiteral)
          (bs.map fun pair => pgStringLiteral pair.2) = .accepted) :
        ExprValidCore subqueries params env scope (.caseExpr a bs e) (some result) (ua ++ ub ++ ue)
    | quantifiedComparison (left : ExprValidCore subqueries params env scope a ta ua)
        (right : ExprValidCore subqueries params env scope b tb ub)
        (signature : quantifiedComparisonSignature op (scalarInput a ta) (scalarInput b tb) = some selected)
        (literals : comparisonLiteralInputs selected.inputs true (pgStringLiteral a) (pgStringLiteral b) = .accepted) :
        ExprValidCore subqueries params env scope (.quantifiedComparison op quantifier a b)
          (some ⟨.bool, true⟩) (ua ++ ub)
    | subscript (base : ExprValidCore subqueries params env scope a (some ⟨.array element, nullable⟩) ua)
        (bounds : SubscriptsValidCore subqueries params env scope indices ui)
        (nonempty : indices ≠ []) (dimensions : indices.length ≤ 6) :
        ExprValidCore subqueries params env scope (.subscript a indices)
          (some ⟨if indices.any Advanced.Subscript.isSlice then .array element else element, true⟩)
          (ua ++ ui)
    | inList (arg : ExprValidCore subqueries params env scope a ta ua) (values : ExprListValidCore subqueries params env scope es ts us)
        (nonempty : es ≠ []) (shape : comparisonListShape (a :: es) (ta :: ts) = true)
        (signature : comparisonListSignature (ta :: ts) = some result) :
        ExprValidCore subqueries params env scope (.inList a es) result (ua ++ us)
    | exists (query : subqueries (CTEEnv.nested env) child output uses) :
        ExprValidCore subqueries params env scope (.exists child) (some ⟨.bool, false⟩) uses
    | scalarQuery (query : subqueries (CTEEnv.nested env) child [column] uses) :
        ExprValidCore subqueries params env scope (.scalarQuery child)
          (some ⟨column.type.base, true⟩) uses
    | arrayQuery (query : subqueries (CTEEnv.nested env) child [column] uses) :
        ExprValidCore subqueries params env scope (.arrayQuery child)
          (some ⟨column.type.base.asArray, false⟩) uses
    | rowSubLink (operation : rowComparisonOperator binary = some op)
        (args : ExprListValidCore subqueries params env scope fields types ua)
        (query : subqueries (CTEEnv.nested env) child output uq)
        (nonempty : fields ≠ []) (arity : fields.length = output.length)
        (signature : quantifiedRowSignature op (scalarInputs fields types)
          (output.map (fun column => ScalarInput.known column.type)) = some selected)
        (literals : rowLiteralInputs selected (fields.map functionStringLiteral) (fields.map fun _ => none) = .accepted) :
        ExprValidCore subqueries params env scope (.binary binary (.row fields) (.scalarQuery child))
          (some ⟨.bool, true⟩) (ua ++ uq)
    | quantifiedRowQuery (args : ExprListValidCore subqueries params env scope fields types ua)
        (query : subqueries (CTEEnv.nested env) child output uq)
        (nonempty : fields ≠ []) (arity : fields.length = output.length)
        (signature : quantifiedRowSignature op (scalarInputs fields types)
          (output.map (fun column => ScalarInput.known column.type)) = some selected)
        (literals : rowLiteralInputs selected (fields.map functionStringLiteral) (fields.map fun _ => none) = .accepted) :
        ExprValidCore subqueries params env scope (.quantifiedQuery op quantifier (.row fields) child)
          (some ⟨.bool, true⟩) (ua ++ uq)
    | quantifiedQuery (arg : ExprValidCore subqueries params env scope a ta ua)
        (query : subqueries (CTEEnv.nested env) child [column] uq)
        (signature : scalarSubqueryOperator a (comparisonOverload op (scalarInput a ta) (.known column.type)) = some selected)
        (literals : comparisonLiteralInputs selected.inputs false (functionStringLiteral a) none = .accepted) :
        ExprValidCore subqueries params env scope (.quantifiedQuery op quantifier a child)
          (some ⟨.bool, (scalarInput a ta).nullable || column.type.nullable⟩) (ua ++ uq)
    | inQuery (arg : ExprValidCore subqueries params env scope a ta ua)
        (query : subqueries (CTEEnv.nested env) child [column] uq)
        (signature : scalarSubqueryOperator a (equalityOverload (scalarInput a ta) (.known column.type)) = some selected)
        (literals : comparisonLiteralInputs selected.inputs false (functionStringLiteral a) none = .accepted) :
        ExprValidCore subqueries params env scope (.inQuery a child)
          (some ⟨.bool, (scalarInput a ta).nullable || column.type.nullable⟩) (ua ++ uq)
    /-- A row SubLink compares already-transformed fields with the child's
    finalized output columns. Each field pair selects its own equality
    operator; no common type is chosen across different row positions. -/
    | inRowQuery (args : ExprListValidCore subqueries params env scope fields types ua)
        (query : subqueries (CTEEnv.nested env) child output uq)
        (nonempty : fields ≠ []) (arity : fields.length = output.length)
        (signature : rowDistinctSignature (scalarInputs fields types)
          (output.map (fun column => ScalarInput.known column.type)) = some selected)
        (literals : rowLiteralInputs selected (fields.map functionStringLiteral) (fields.map fun _ => none) = .accepted) :
        ExprValidCore subqueries params env scope (.inQuery (.row fields) child)
          (some ⟨.bool, true⟩) (ua ++ uq)
    | between (arg : ExprValidCore subqueries params env scope a ta ua) (lower : ExprValidCore subqueries params env scope b tb ub)
        (upper : ExprValidCore subqueries params env scope c tc uc)
        (shape : comparisonListShape [a,b,c] [ta,tb,tc] = true)
        (signature : comparisonListSignature [ta, tb, tc] = some result) :
        ExprValidCore subqueries params env scope (.between a b c negated) result (ua ++ ub ++ uc)

  inductive ExprListValidCore (subqueries : SubqueryJudgment) (params : ParameterEnv) :
      CTEEnv → Scope → List Advanced.Expr → List ExprType → List Parameter → Prop where
    | nil : ExprListValidCore subqueries params env scope [] [] []
    | cons (head : ExprValidCore subqueries params env scope e t u) (tail : ExprListValidCore subqueries params env scope es ts us) :
        ExprListValidCore subqueries params env scope (e :: es) (t :: ts) (u ++ us)

  /-- Target-directed constructor elaboration. The target is the complete
  concrete array type, including its element modifiers. -/
  inductive ArrayValidCore (subqueries : SubqueryJudgment) (params : ParameterEnv) :
      CTEEnv → Scope →
      ScalarType → List Advanced.Expr → List Parameter → Prop where
    | targeted (args : ArrayElementsValidCore subqueries params env scope target es ts uses)
        (signature : expressionArrayCast target (scalarInputs es ts) = true)
        (literals : arrayLiteralInputs target (scalarInputs es ts) (es.map pgStringLiteral) = .accepted) :
        ArrayValidCore subqueries params env scope target es uses

  inductive ArrayElementsValidCore (subqueries : SubqueryJudgment) (params : ParameterEnv) :
      CTEEnv → Scope →
      ScalarType → List Advanced.Expr → List ExprType → List Parameter → Prop where
    | nil : ArrayElementsValidCore subqueries params env scope target [] [] []
    | ordinary (category : OrdinaryArrayElement expr)
        (head : ExprValidCore subqueries params env scope expr type headUses)
        (tail : ArrayElementsValidCore subqueries params env scope target exprs types tailUses) :
        ArrayElementsValidCore subqueries params env scope target (expr :: exprs) (type :: types) (headUses ++ tailUses)
    | nested (head : ArrayValidCore subqueries params env scope target exprs headUses)
        (tail : ArrayElementsValidCore subqueries params env scope target rest types tailUses) :
        ArrayElementsValidCore subqueries params env scope target (.array exprs :: rest)
          (some ⟨target, false⟩ :: types) (headUses ++ tailUses)

  inductive OptionalExprValidCore (subqueries : SubqueryJudgment) (params : ParameterEnv) :
      CTEEnv → Scope →
      Option Advanced.Expr → ExprType → List Parameter → Prop where
    | absent : OptionalExprValidCore subqueries params env scope none none []
    | present (typed : ExprValidCore subqueries params env scope expr type uses) :
        OptionalExprValidCore subqueries params env scope (some expr) type uses

  /-- Adjacent dimensions belong to one operation. Bounds retain lexical
  lower-before-upper order; omitted endpoints consume no parameters. -/
  inductive SubscriptsValidCore (subqueries : SubqueryJudgment) (params : ParameterEnv) :
      CTEEnv → Scope →
      List Advanced.Subscript → List Parameter → Prop where
    | nil : SubscriptsValidCore subqueries params env scope [] []
    | index (bound : ExprValidCore subqueries params env scope expr type uses)
        (signature : subscriptBoundSignature (scalarInput expr type) = true)
        (literal : commonLiteralInputs .int32 [functionStringLiteral expr] = .accepted)
        (tail : SubscriptsValidCore subqueries params env scope rest remaining) :
        SubscriptsValidCore subqueries params env scope (.index expr :: rest) (uses ++ remaining)
    | slice (lower : OptionalExprValidCore subqueries params env scope lo tl ul)
        (upper : OptionalExprValidCore subqueries params env scope hi th uh)
        (lowerSignature : optionalSubscriptBoundSignature lo tl = true)
        (upperSignature : optionalSubscriptBoundSignature hi th = true)
        (lowerInput : commonLiteralInputs .int32 [lo.bind functionStringLiteral] = .accepted)
        (upperInput : commonLiteralInputs .int32 [hi.bind functionStringLiteral] = .accepted)
        (tail : SubscriptsValidCore subqueries params env scope rest remaining) :
        SubscriptsValidCore subqueries params env scope (.slice lo hi :: rest) (ul ++ uh ++ remaining)

  /-- WHEN and THEN occurrences remain interleaved in source order. -/
  inductive BranchesValidCore (subqueries : SubqueryJudgment) (params : ParameterEnv) :
      CTEEnv → Scope →
      List (Advanced.Expr × Advanced.Expr) → List ExprType → List ExprType → List Parameter → Prop where
    | nil : BranchesValidCore subqueries params env scope [] [] [] []
    | cons (conditionTyped : ExprValidCore subqueries params env scope condition tc uc)
        (resultTyped : ExprValidCore subqueries params env scope result tr ur)
        (tail : BranchesValidCore subqueries params env scope branches conditions results uses) :
        BranchesValidCore subqueries params env scope ((condition, result) :: branches)
          (tc :: conditions) (tr :: results) (uc ++ ur ++ uses)
end

/-- The SQL parameter environment starts at one. No choice of parameter
types can make the raw ParamRef $0 a well-typed SQL expression. A procedural
variable of the same name must be resolved before entering this judgment. -/
theorem zeroParameter_not_valid {params : ParameterEnv} {subqueries : SubqueryJudgment}
    {env : CTEEnv} {scope : Scope} {ty : ExprType} {uses : List Parameter}
    (wf : ParametersWellFormed params) :
    ¬ExprValidCore subqueries params env scope (.parameter (.numbered 0)) ty uses := by
  intro valid
  cases valid with
  | foldedInteger folded => simp [rawIntegerValue] at folded
  | parameter present identity _ =>
      have pos := (wf.2 _ present).1
      rw [identity] at pos
      exact Nat.lt_irrefl 0 pos

/-- A diagnostic witness includes the source operands' static typing and a closed
stock PostgreSQL rejection with the indicated SQLSTATE. Unmodeled cases cannot inhabit it. -/
structure PgFormRefuted (subqueries : SubqueryJudgment) (params : ParameterEnv) (env : CTEEnv)
    (scope : Scope) (form : PgScalarForm) (es : List Advanced.Expr) (code : String) : Prop where
  cause : ∃ ts uses reason, ExprListValidCore subqueries params env scope es ts uses ∧
    pgFormSelection form (scalarInputs es ts) (es.map pgStringLiteral) (es.map pgColumnName) = .error reason ∧ reason.sqlstate = some code

abbrev ExprValid (params : ParameterEnv) (scope : Scope) (expr : Advanced.Expr) (type : ExprType) (uses : List Parameter)
    (subqueries : SubqueryJudgment := NoSubqueries) (env : CTEEnv := []) : Prop :=
  ExprValidCore subqueries params env scope expr type uses

namespace ExprValid
export ExprValidCore (int bigInt numericInt decimal minInt32 minInt64 foldedInteger text bool null contextValue parameter column wholeRow constructedRow constructorProjection binary logical notLiteral literalArithmetic literalComparison concat arrayConcat rowComparison distinctScalar distinctNullLeft distinctNullRight distinctRows distinctRowNullLeft distinctRowNullRight unary isNull isNullRow pattern ilike regex extract jsonAccess jsonExistence containment arrayContainment overlap regclassCast cast collate array castArray pgScalar substring defaultCall pathNamed namedCall call coalesce greatest least nullIf caseExpr quantifiedComparison subscript inList «exists» scalarQuery arrayQuery inQuery quantifiedQuery quantifiedRowQuery rowSubLink inRowQuery between)
end ExprValid

abbrev ExprListValid (params : ParameterEnv) (scope : Scope) (exprs : List Advanced.Expr) (types : List ExprType) (uses : List Parameter)
    (subqueries : SubqueryJudgment := NoSubqueries) (env : CTEEnv := []) : Prop :=
  ExprListValidCore subqueries params env scope exprs types uses

namespace ExprListValid
export ExprListValidCore (nil cons)
end ExprListValid

abbrev ArrayValid (params : ParameterEnv) (scope : Scope) (target : ScalarType) (exprs : List Advanced.Expr) (uses : List Parameter)
    (subqueries : SubqueryJudgment := NoSubqueries) (env : CTEEnv := []) : Prop :=
  ArrayValidCore subqueries params env scope target exprs uses

namespace ArrayValid
export ArrayValidCore (targeted)
end ArrayValid

abbrev ArrayElementsValid (params : ParameterEnv) (scope : Scope) (target : ScalarType) (exprs : List Advanced.Expr) (types : List ExprType) (uses : List Parameter)
    (subqueries : SubqueryJudgment := NoSubqueries) (env : CTEEnv := []) : Prop :=
  ArrayElementsValidCore subqueries params env scope target exprs types uses

namespace ArrayElementsValid
export ArrayElementsValidCore (nil ordinary nested)
end ArrayElementsValid

abbrev OptionalExprValid (params : ParameterEnv) (scope : Scope) (expr : Option Advanced.Expr) (type : ExprType) (uses : List Parameter)
    (subqueries : SubqueryJudgment := NoSubqueries) (env : CTEEnv := []) : Prop :=
  OptionalExprValidCore subqueries params env scope expr type uses

namespace OptionalExprValid
export OptionalExprValidCore (absent present)
end OptionalExprValid

abbrev SubscriptsValid (params : ParameterEnv) (scope : Scope) (indices : List Advanced.Subscript) (uses : List Parameter)
    (subqueries : SubqueryJudgment := NoSubqueries) (env : CTEEnv := []) : Prop :=
  SubscriptsValidCore subqueries params env scope indices uses

namespace SubscriptsValid
export SubscriptsValidCore (nil index slice)
end SubscriptsValid

abbrev BranchesValid (params : ParameterEnv) (scope : Scope) (branches : List (Advanced.Expr × Advanced.Expr)) (conditions results : List ExprType) (uses : List Parameter)
    (subqueries : SubqueryJudgment := NoSubqueries) (env : CTEEnv := []) : Prop :=
  BranchesValidCore subqueries params env scope branches conditions results uses

namespace BranchesValid
export BranchesValidCore (nil cons)
end BranchesValid



end SQLean.SelectContract
