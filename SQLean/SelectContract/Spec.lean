import SQLean.SelectContract.Values

/-! Independent query, source, and namespace judgments. Scalar typing and
collation derivations are separate prerequisites of every expression context. -/
namespace SQLean.SelectContract

set_option inductive.autoPromoteIndices false
open Advanced

/-- Constructor-derived labels survive explicit cast chains. -/
def arrayOrigin : Advanced.Expr → Bool
  | .array _ => true
  | .cast arg _ => arrayOrigin arg
  | _ => false

/-- PostgreSQL FigureColnameInternal's strength distinction for the covered
expression forms: 0 is absent, 1 is a weak cast/CASE name, and 2 is inherited.
A cast replaces a weak name but retains a column/function/constructor name. -/
def outputLabel : Advanced.Expr → Nat × Name
  | .column _ name _ => (2, name)
  | .call name _ | .namedCall name _ => (2, name.getLastD "?column?")
  | .pgScalar (.quantifiedCall .variadic name ..) _ => (2, name.getLastD "?column?")
  | .fieldSelect _ name => (2, name)
  | .rowNumber _ => (2, "row_number")
  | .contextValue value => (2, contextValueLabel value)
  | .array _ | .arrayQuery _ => (2, "array")
  | .row _ => (2, "row")
  | .exists .. => (2, "exists")
  | .extract .. => (2, "extract")
  | .pgScalar (.treat target) _ | .pgScalar (.modifiedTreat target _) _ => (2, typeNameLabel target.base.name)
  | .pgScalar (.modifiedTypeLiteral target ..) _ => (1, typeNameLabel target)
  | .pgScalar (.groupingValue _) _ => (2, "grouping")
  | .pgScalar (.jsonArrayQuery ..) _ => (2, "json_array")
  | .pgScalar .position _ => (2, "position")
  | .pgScalar (.overlay _) _ => (2, "overlay")
  | .pgScalar (.normalize _) _ => (2, "normalize")
  | .pgScalar .collationFor _ => (2, "pg_collation_for")
  | .pgScalar (.normalized _ false) _ => (2, "is_normalized")
  | .pgScalar (.windowed w) _ => (2,w.function.label)
  | .pgScalar (.jsonConstruct j) _ => (2, j.label)
  | .pgScalar (.xml f) _ => (2, f.label)
  | .pgScalar .atTimeZone _ => (2, "timezone")
  | .pgScalar .periodOverlaps _ => (2, "overlaps")
  | .substring .. => (2, "substring")
  | .cast arg target =>
      let inherited := outputLabel arg
      if inherited.1 ≤ 1 then (1, typeNameLabel target.name) else inherited
  | .subscript arg _ | .collate arg _ => outputLabel arg
  | .caseExpr _ _ otherwise =>
      let inherited := match otherwise with
        | none => (0, "?column?")
        | some expr => outputLabel expr
      if inherited.1 ≤ 1 then (1, "case") else inherited
  | .coalesce .. => (2, "coalesce")
  | .nullIf .. => (2, "nullif")
  | .greatest .. => (2, "greatest")
  | .least .. => (2, "least")
  | _ => (0, "?column?")

/-- Labels are independent of expression typing. Duplicate labels remain
ordered outputs, and an explicit alias overrides every inferred label. -/
def outputName (expr : Advanced.Expr) (alias : Option Name) : Name :=
  alias.getD (outputLabel expr).2

/-- Only these label-inheriting paths require a child query's certified row. -/
def labelNeedsSubquery : Advanced.Expr → Bool
  | .scalarQuery _ => true
  | .cast arg _ | .subscript arg _ | .collate arg _ => labelNeedsSubquery arg
  | .caseExpr _ _ otherwise => match otherwise with
    | none => false
    | some arg => labelNeedsSubquery arg
  | _ => false

inductive ExprLabelValidCore (subqueries : SubqueryJudgment) :
    CTEEnv → Advanced.Expr → (Nat × Name) → Prop where
  | ordinary (closed : labelNeedsSubquery expr = false) :
      ExprLabelValidCore subqueries env expr (outputLabel expr)
  | scalarQuery (query : subqueries (CTEEnv.nested env) child [column] uses) :
      ExprLabelValidCore subqueries env (.scalarQuery child) (2, column.name)
  | cast (child : ExprLabelValidCore subqueries env arg label) :
      ExprLabelValidCore subqueries env (.cast arg target)
        (if label.1 ≤ 1 then (1, typeNameLabel target.name) else label)
  | subscript (child : ExprLabelValidCore subqueries env arg label) :
      ExprLabelValidCore subqueries env (.subscript arg indices) label
  | collate (child : ExprLabelValidCore subqueries env arg label) :
      ExprLabelValidCore subqueries env (.collate arg name) label
  | caseExpr (child : ExprLabelValidCore subqueries env arg label) :
      ExprLabelValidCore subqueries env (.caseExpr operand branches (some arg))
        (if label.1 ≤ 1 then (1, "case") else label)

/-- A relation can have zero visible columns. Unqualified star still needs a
FROM item, and a qualified star must resolve its relation unambiguously. -/
def wildcardBound (scope : Scope) (qualifier schema : Option Name) : Bool :=
  match qualifier with
  | none => schema.isNone && !scope.relations.isEmpty
  | some n => (scope.matchingRelations n schema).length == 1

inductive ItemsValidCore (subqueries : SubqueryJudgment) (profile : Profile) (params : ParameterEnv) :
    CTEEnv → Scope →
    List Advanced.SelectItem → List OutputColumn → List Parameter → Prop where
  | nil : ItemsValidCore subqueries profile params env scope [] [] []
  | expression (typed : ExprValidCore subqueries params env scope expr type uses)
      (collation : ExprCollationValidCore subqueries profile params env scope expr type derivation)
      (labelValid : ExprLabelValidCore subqueries env expr label)
      (aliasValid : ∀ name ∈ alias, name ≠ "")
      (tail : ItemsValidCore subqueries profile params env scope items output remaining) :
      ItemsValidCore subqueries profile params env scope (.expression expr alias :: items)
        (⟨alias.getD label.2, projectedType type, projectedCollation expr type derivation⟩ :: output) (uses ++ remaining)
  | all (bindings : scope.starColumns qualifier schema = selected)
      (bound : wildcardBound scope qualifier schema = true)
      (tail : ItemsValidCore subqueries profile params env scope items output uses) :
      ItemsValidCore subqueries profile params env scope (.all qualifier schema :: items) (selected ++ output) uses

/-- A set operand retains raw unknown literal inputs until its containing
binary set operation selects a type. Complete derived/CTE outputs are known. -/
structure PendingColumn where
  name : Name
  input : ScalarInput
  derivation : CollationDerivation := .none
  origin : PendingOrigin := .known
  sortKey : Option UnknownSortValue := none
  deriving Repr, BEq, DecidableEq

def knownColumns (output : List OutputColumn) : List PendingColumn :=
  output.map fun column => ⟨column.name, .known column.type, .stored column.collation, .known, none⟩

inductive ItemsInputValidCore (subqueries : SubqueryJudgment) (profile : Profile) (params : ParameterEnv) :
    CTEEnv → Scope →
    List Advanced.SelectItem → List PendingColumn → List Parameter → Prop where
  | nil : ItemsInputValidCore subqueries profile params env scope [] [] []
  | expression (typed : ExprValidCore subqueries params env scope expr type uses)
      (collation : ExprCollationValidCore subqueries profile params env scope expr type derivation)
      (labelValid : ExprLabelValidCore subqueries env expr label)
      (aliasValid : ∀ name ∈ alias, name ≠ "")
      (tail : ItemsInputValidCore subqueries profile params env scope items output remaining) :
      ItemsInputValidCore subqueries profile params env scope (.expression expr alias :: items)
        (⟨alias.getD label.2, scalarInput expr type, derivation, pendingOrigin expr type, unknownCollationSortKey profile expr⟩ :: output) (uses ++ remaining)
  | all (bindings : scope.starColumns qualifier schema = selected)
      (bound : wildcardBound scope qualifier schema = true)
      (tail : ItemsInputValidCore subqueries profile params env scope items output uses) :
      ItemsInputValidCore subqueries profile params env scope (.all qualifier schema :: items)
        (knownColumns selected ++ output) uses

inductive PredicateValidCore (subqueries : SubqueryJudgment) (profile : Profile) (params : ParameterEnv) :
    CTEEnv → Scope → Option Advanced.Expr → List Parameter → Prop where
  | absent : PredicateValidCore subqueries profile params env scope none []
  | booleanInput (typed : ExprValidCore subqueries params env scope expr type uses)
      (collation : ExprCollationValidCore subqueries profile params env scope expr type derivation)
      (literal : functionStringLiteral expr = some raw) (admitted : LiteralInput.boolean raw = true) :
      PredicateValidCore subqueries profile params env scope (some expr) uses
  | present (typed : ExprValidCore subqueries params env scope expr type uses)
      (collation : ExprCollationValidCore subqueries profile params env scope expr type derivation) (boolean : acceptsBase .bool type = true) :
      PredicateValidCore subqueries profile params env scope (some expr) uses

/-- Outer joins add possible NULL rows without changing names, order, concrete
types, or declaration modifiers. Existing nullability is retained. -/
def nullableColumn (column : OutputColumn) : OutputColumn :=
  { column with type := { column.type with nullable := true } }

def nullableScope (scope : Scope) : Scope :=
  ⟨scope.relations.map (fun relation =>
      {relation with columns := relation.columns.map nullableColumn, nullable := true}),
    scope.output.map nullableColumn, scope.starOutput.map (·.map nullableColumn)⟩

def joinScope (kind : JoinKind) (left right : Scope) : Scope :=
  (if kind == .right || kind == .full then nullableScope left else left) ++
  (if kind == .left || kind == .full then nullableScope right else right)

/-- Visible leaf relation names with the possibility of a NULL-extended row.
This is structural metadata, independent of column resolution or a checker. -/
def isRangeScalar (expr : Advanced.Expr) : Bool :=
  match expr with
  | .contextValue .. | .cast .. | .coalesce .. | .nullIf .. | .greatest .. | .least ..
  | .extract .. | .substring .. | .pgScalar .position _ | .pgScalar (.overlay _) _
  | .pgScalar (.normalize _) _ | .pgScalar .collationFor _ => true
  | _ => false

def rangeScalarName? (expr : Advanced.Expr) : Option Name :=
  if isRangeScalar expr then some (outputLabel expr).2 else none

def namedFunctionLabel? : Advanced.Expr → Option Name
  | .call names _ | .namedCall names _ => names.getLast?
  | _ => none

def rangeFunctionName (expr : Advanced.Expr) := namedFunctionLabel? expr <|> rangeScalarName? expr

def rangeFunctionAlias (call : Advanced.Expr) (alias : Option Name) := alias.orElse fun _ => rangeFunctionName call

def fromRelations : Advanced.From → List (Name × Bool)
  | .decorated _ (.alias n _) _ => [(n,false)]
  | .decorated base _ _ => fromRelations base
  | .table name alias _ _ => [(alias.getD name, false)]
  | .xmlTable _ _ alias .. => [(alias.getD "xmltable",false)]
  | .functionTable s calls => ((s.alias <|> calls.head?.bind rangeFunctionName).map (·, false)).toList
  | .rangeFunction call alias .. => ((rangeFunctionAlias call alias).map (·, false)).toList
  | .derivedAnonymous _ _ => []
  | .derived _ alias _ _ => [(alias, false)]
  | .join kind left right _ =>
      (fromRelations left).map (fun relation =>
        (relation.1, relation.2 || kind == .right || kind == .full)) ++
      (fromRelations right).map (fun relation =>
        (relation.1, relation.2 || kind == .left || kind == .full))

def sourceRelations (source : Option Advanced.From) : List (Name × Bool) :=
  source.toList.flatMap fromRelations

/-- XMLTABLE is implicitly lateral. A nested right-hand join can see
    additional columns from earlier FROM items beyond its immediate left child. -/
def containsXmlTable : Advanced.From → Bool
  | .decorated base _ _ => containsXmlTable base
  | .xmlTable .. => true
  | .join _ l r _ => containsXmlTable l || containsXmlTable r
  | _ => false

def independentJoinRight : Advanced.From → Bool
  | .join _ l r _ => !containsXmlTable l && !containsXmlTable r
  | _ => true

def fromDerivedNames : Advanced.From → List Name
  | .decorated _ (.alias n _) _ => [n]
  | .decorated base _ _ => fromDerivedNames base
  | .xmlTable .. => []
  | .functionTable .. | .rangeFunction .. => []
  | .table .. => []
  | .derivedAnonymous _ _ => []
  | .derived _ alias _ _ => [alias]
  | .join _ left right _ => fromDerivedNames left ++ fromDerivedNames right

def sourceDerivedNames (source : Option Advanced.From) : List Name :=
  source.toList.flatMap fromDerivedNames

/-- Equal visible names are legal only for distinct unaliased base relations.
Column lookup can still be ambiguous; the namespace itself remains well formed. -/
def NamespaceCompatible (left right : RelationNamespace) : Prop :=
  left.visible = false ∨ right.visible = false ∨ left.name ≠ right.name ∨
    (left.aliased = false ∧ right.aliased = false ∧
      left.origin.isBase = true ∧ right.origin.isBase = true ∧ left.origin ≠ right.origin)

instance (left right : RelationNamespace) : Decidable (NamespaceCompatible left right) := by
  unfold NamespaceCompatible
  infer_instance

def JoinAliasesDistinct (left right : Scope) : Prop :=
  ∀ l ∈ left.relations, ∀ r ∈ right.relations, NamespaceCompatible l r

instance (left right : Scope) : Decidable (JoinAliasesDistinct left right) := by
  unfold JoinAliasesDistinct
  infer_instance

abbrev JoinNamespacesValid (left right : Scope) (rightSource : Advanced.From) :=
  JoinAliasesDistinct left right ∧ independentJoinRight rightSource = true

/-- NATURAL discovers common names in the left exposed row's order. It does
not deduplicate names: ambiguous exposed keys must be rejected. -/
def naturalJoinKeys (left right : List OutputColumn) : List Name :=
  (left.filter (fun col => right.any (fun other => other.name == col.name))).map OutputColumn.name

/-- No equality-based nullability refinement is claimed. LEFT/RIGHT preserve
their retained side; INNER/FULL conservatively admit NULL from either input.
In particular FULL must not use COALESCE's pre-join conjunction rule. -/
def mergedKeyNullable (kind : JoinKind) (left right : ExactType) : Bool :=
  match kind with
  | .left => left.nullable
  | .right => right.nullable
  | _ => left.nullable || right.nullable

/-- Equality resolution and merged-column common-type resolution are separate
normative premises, as in PostgreSQL. Both inspect the original child types. -/
inductive JoinKeysValid (kind : JoinKind) (left right : List OutputColumn) :
    List Name → List OutputColumn → Prop where
  | nil : JoinKeysValid kind left right [] []
  | cons (leftResolved : left.filter (fun col => col.name == key) = [leftColumn])
      (rightResolved : right.filter (fun col => col.name == key) = [rightColumn])
      (equality : equalityOverload (.known leftColumn.type) (.known rightColumn.type) = some operator)
      (common : conditionalBase [.known leftColumn.type, .known rightColumn.type] = some base)
      (equalityCoercions : contextualCollations
        [.column none key, .column none key] [some leftColumn.type, some rightColumn.type]
        [.stored leftColumn.collation, .stored rightColumn.collation]
        (concreteCollationTargets operator.inputs) = some coerced)
      (equalityCollation : CollationDerivation.mergeList coerced = some inputCollation)
      (resultCollation : mergedKeyCollation kind leftColumn rightColumn base = some collation)
      (tail : JoinKeysValid kind left right keys merged) :
      JoinKeysValid kind left right (key :: keys)
        (⟨key, ⟨base, mergedKeyNullable kind leftColumn.type rightColumn.type⟩, collation⟩ :: merged)

/-- Qualified columns retain both child namespaces and their original order.
Only the exposed row is merged: keys first, then left and right nonkeys. -/
def mergedJoinScope (kind : JoinKind) (left right : Scope)
    (keys : List Name) (merged : List OutputColumn) : Scope :=
  let joined := joinScope kind left right
  let expandKey := fun (col : OutputColumn) =>
    let same (s : Scope) := (s.output.find? (·.name == col.name)).any (fun c => c.type.base == col.type.base)
    let exposed (s : Scope) := (s.starOutput.getD s.output).any (·.name == col.name)
    match kind with
    | .inner => if same left then exposed left else !same right || exposed right
    | .left => !same left || exposed left
    | .right => !same right || exposed right
    | _ => true
  let rest := fun (cs : List OutputColumn) => cs.filter (fun col => !keys.contains col.name)
  ⟨joined.relations, merged ++ rest joined.output, joined.starOutput.map (fun cs => merged.filter expandKey ++ rest cs)⟩

/-- An alias list renames a positional prefix; unnamed remaining columns keep
their certified labels. Repeated labels are legal and remain ambiguous when
referenced by name. The separate length premise forbids excess aliases. -/
def renameOutput : List Name → List OutputColumn → List OutputColumn
  | [], output => output
  | name :: names, column :: output => { column with name } :: renameOutput names output
  | _ :: _, [] => []

def CTEBinding.scope (binding : CTEBinding) (name : Name) (alias : Option Name) (aliases : List Name) : Scope :=
  let cols := renameOutput aliases binding.output
  match binding.traversal with
  | .generated width true =>
    let ordinary := cols.length - width
    ⟨[⟨alias.getD name,.traversalCTE ordinary,alias.isSome,cols,false,true⟩],cols,some (cols.take ordinary)⟩
  | _ => Scope.ofCTE name alias cols

def ColumnAliasesValid (names : List Name) (output : List OutputColumn) : Prop :=
  names.length ≤ output.length ∧ ∀ name ∈ names, name ≠ ""

instance (names : List Name) (output : List OutputColumn) : Decidable (ColumnAliasesValid names output) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- PostgreSQL SQL92 sort constants retain their raw token category.
Only signed chains of integer tokens that fit the scanner's INT4 category are
ordinals. Unary plus is an operator expression; it must not be folded here. -/
inductive SortSyntax where
  | integer (position : Int)
  | numericConstant
  | otherConstant
  | expression
  deriving Repr, BEq, DecidableEq

def sortSyntax : Advanced.Expr → SortSyntax
  | .literal (.int n) =>
      if n ≤ 2147483647 then .integer (Int.ofNat n) else .numericConstant
  | .decimal _ => .numericConstant
  | .null | .literal (.text _) | .literal (.bool _) => .otherConstant
  | .unary .neg arg => match sortSyntax arg with
      | .integer n => .integer (-n)
      | .numericConstant => .numericConstant
      | _ => .expression
  | _ => .expression

/-- SQL92 target references in the DISTINCT ON profile. Bare labels must
identify one output column. Positions are one-based PostgreSQL int4 constants. -/
def distinctOnTarget (pending : List PendingColumn) (expr : Advanced.Expr) : Option Nat :=
  match sortSyntax expr with
  | .integer n =>
    if 0 < n && n.toNat ≤ pending.length then some (n.toNat - 1) else none
  | _ => match expr with
    | .column none name none => match pending.zipIdx.filter (fun row => row.1.name == name) with
      | [row] => some row.2
      | _ => none
    | _ => none

def distinctOnTargets (pending : List PendingColumn) (exprs : List Advanced.Expr) :
    Option (List Nat) := exprs.mapM (distinctOnTarget pending)

/-- A key refers to an already typed target with an equality/sort operator and
a determinate collation. Unknown literals still awaiting set coercion are excluded. -/
def distinctOnKeyReady (pending : List PendingColumn) (index : Nat) : Bool :=
  pending[index]?.any fun column =>
    column.input.base.any ScalarType.orderable && column.derivation.determinate

/-- PostgreSQL can add unmentioned keys when ORDER BY ends inside the key
prefix. A tie-breaker requires every key to have occurred first. Repeated sort
references denote the same target entry and can be ignored. -/
def distinctOnPrefix (keys orders : List Nat) : Prop :=
  let distinctOrders := orders.eraseDups
  let leading := distinctOrders.takeWhile keys.contains
  leading = distinctOrders ∨ ∀ key ∈ keys, key ∈ leading

instance (keys orders : List Nat) : Decidable (distinctOnPrefix keys orders) := by
  unfold distinctOnPrefix
  infer_instance

/-- Independent DISTINCT ON premises for query and set-operand leaves. The
bounded profile uses output references, so the keys introduce no parameters. -/
def DistinctOnValid (distinct : Bool) (locking : List Advanced.LockingClause)
    (pending : List PendingColumn) (orders : List Advanced.OrderBy) (keys : List Advanced.Expr) : Prop :=
  match keys with
  | [] => keys = []
  | _ :: _ => distinct = false ∧ locking = [] ∧
    match distinctOnTargets pending keys, distinctOnTargets pending (orders.map Advanced.OrderBy.expr) with
    | some keyTargets, some orderTargets =>
      (∀ key ∈ keyTargets, distinctOnKeyReady pending key = true) ∧ distinctOnPrefix keyTargets orderTargets
    | _, _ => False

instance (distinct : Bool) (locking : List Advanced.LockingClause)
    (pending : List PendingColumn) (orders : List Advanced.OrderBy) (keys : List Advanced.Expr) :
    Decidable (DistinctOnValid distinct locking pending orders keys) := by
  unfold DistinctOnValid
  split
  · infer_instance
  · split <;> infer_instance

/-- Constants use the SQL92 rules above. Bare output names use name resolution;
all other admitted expressions use ordinary scalar typing. -/
def SortExpression (expr : Advanced.Expr) : Prop :=
  sortSyntax expr = .expression ∧ match expr with
    | .column none _ none => False
    | _ => True

instance (expr : Advanced.Expr) : Decidable (SortExpression expr) := by
  unfold SortExpression
  split <;> infer_instance

def OrdinalOrderable (output : List OutputColumn) (n : Nat) : Prop :=
  ((output[n - 1]?).map (fun column => column.type.base.orderable)).getD false = true

instance (output : List OutputColumn) (n : Nat) : Decidable (OrdinalOrderable output n) :=
  inferInstanceAs (Decidable (_ = _))

def DistinctAllowed (distinct : Bool) (output : List OutputColumn) : Prop :=
  distinct = false ∨ ∀ column ∈ output, column.type.base.orderable = true

instance (distinct : Bool) (output : List OutputColumn) : Decidable (DistinctAllowed distinct output) :=
  inferInstanceAs (Decidable (_ ∨ _))

def projectionExpressions (items : List Advanced.SelectItem) (names : List Name) (name : Name) : List Advanced.Expr :=
  (items.zip names).filterMap fun (item, outputName) => match item with
    | .expression expr _ => if outputName == name then some expr else none
    | .all .. => none

def pureProjection (items : List Advanced.SelectItem) : Bool :=
  items.all fun item => match item with | .expression .. => true | .all .. => false

/-- Syntactic identity and exact normalized unknown COLLATE trees justify
PostgreSQL's repeated-target-name exception. Other transformed identities
remain outside coverage. -/
def SameOutputExpressions (profile : Profile) (items : List Advanced.SelectItem) (output : List OutputColumn) (name : Name) : Prop :=
  pureProjection items = true ∧
    match projectionExpressions items (output.map OutputColumn.name) name with
    | [] => False
    | first :: rest => ∀ expr ∈ rest, expr = first ∨
        ((unknownCollationSortKey profile expr).isSome = true ∧
          unknownCollationSortKey profile expr = unknownCollationSortKey profile first)

/-- Output-name lookup takes precedence only for a bare name. Repeated names
need projection identity; compound expressions see input bindings, not aliases. -/
inductive SortValidCore (subqueries : SubqueryJudgment) (profile : Profile) (params : ParameterEnv) :
    CTEEnv → Scope → List Advanced.SelectItem → List OutputColumn → Bool →
    Advanced.Expr → List Parameter → Prop where
  | ordinal (constant : sortSyntax expr = .integer position)
      (positive : 0 < position) (inRange : position.toNat ≤ output.length)
      (orderable : OrdinalOrderable output position.toNat) :
      SortValidCore subqueries profile params env scope projection output distinct expr []
  | outputName (resolved : output.filter (·.name == name) = [column])
      (orderable : column.type.base.orderable = true) :
      SortValidCore subqueries profile params env scope projection output distinct (.column none name) []
  | repeatedName (same : SameOutputExpressions profile projection output name)
      (resolved : output.filter (·.name == name) = column :: remaining)
      (orderable : column.type.base.orderable = true) :
      SortValidCore subqueries profile params env scope projection output distinct (.column none name) []
  | inputName (noOutput : output.filter (·.name == name) = []) (ordinary : distinct = false)
      (typed : ExprValidCore subqueries params env scope (.column none name) type uses)
      (orderable : type.orderable = true) :
      SortValidCore subqueries profile params env scope projection output distinct (.column none name) uses
  | expression (ordinary : distinct = false) (typed : ExprValidCore subqueries params env scope expr type uses)
      (category : SortExpression expr) (orderable : type.orderable = true) :
      SortValidCore subqueries profile params env scope projection output distinct expr uses

/-- Raw unknown identity survives until its particular target entry is sorted.
The outer option distinguishes known expressions; the inner distinguishes NULL
from an unknown string payload. -/
def unknownSortKey (profile : Profile) (expr : Advanced.Expr) : Option UnknownSortValue :=
  unknownCollationSortKey profile expr

def projectionSortKeys (profile : Profile) (items : List Advanced.SelectItem)
    (output : List OutputColumn) : List (Name × Option UnknownSortValue) :=
  (items.zip output).map fun (item, column) => match item with
    | .expression expr _ => (column.name, unknownSortKey profile expr)
    | .all .. => (column.name, none)

def firstSortIndex (keys : List (Name × Option UnknownSortValue)) (name : Name) : Option Nat :=
  match keys with
  | [] => none
  | key :: rest => if key.1 == name then some 0 else (firstSortIndex rest name).map Nat.succ

def firstExpressionSortIndex (keys : List (Name × Option UnknownSortValue))
    (resolved : List Nat) (key : UnknownSortValue) : Option Nat :=
  ((keys.zipIdx).find? fun row => row.1.2 == some key && !resolved.contains row.2).map Prod.snd

def sortTargetIndex (profile : Profile) (keys : List (Name × Option UnknownSortValue))
    (resolved : List Nat) (expr : Advanced.Expr) : Option Nat :=
  match sortSyntax expr with
  | .integer position => if 0 < position then some (position.toNat - 1) else none
  | _ => match expr with
    | .column none name none => firstSortIndex keys name
    | _ => (unknownSortKey profile expr).bind (firstExpressionSortIndex keys resolved)

/-- SQL99 matches the remaining unknown target entries after preceding sort
items have resolved earlier matches. SQL92 names and ordinals can reuse them. -/
def orderResolvedIndices (profile : Profile) (keys : List (Name × Option UnknownSortValue))
    (resolved : List Nat) : List Advanced.OrderBy → List Nat
  | [] => resolved
  | order :: rest => orderResolvedIndices profile keys
      (match sortTargetIndex profile keys resolved order.expr with
        | none => resolved | some index => index :: resolved) rest

def unknownSortGroup (keys : List (Name × Option UnknownSortValue)) (name : Name) : List Nat :=
  let matching := keys.zipIdx.filter (fun row => row.1.1 == name)
  match matching with
  | [] => []
  | first :: _ =>
    match first.1.2 with
    | none => []
    | some key =>
      if matching.all (fun row => row.1.2 == some key) then matching.map Prod.snd else []

/-- PostgreSQL processes ORDER BY entries sequentially. Resolving just one of
several identical unknown projections can make a later name ambiguous. -/
def orderSequenceSafe (profile : Profile) (keys : List (Name × Option UnknownSortValue)) (resolved : List Nat) :
    List Advanced.OrderBy → Bool
  | [] => true
  | order :: rest =>
    let safe := match order.expr with
      | .column none name none =>
        let group := unknownSortGroup keys name
        group.all resolved.contains || group.all (fun index => !resolved.contains index)
      | _ => true
    safe && orderSequenceSafe profile keys
      (match sortTargetIndex profile keys resolved order.expr with | none => resolved | some index => index :: resolved) rest

def OrderSequenceSafe (profile : Profile) (projection : List Advanced.SelectItem) (output : List OutputColumn) (orders : List Advanced.OrderBy) : Prop :=
  pureProjection projection = false ∨ orderSequenceSafe profile (projectionSortKeys profile projection output) [] orders = true

instance (profile : Profile) (projection : List Advanced.SelectItem) (output : List OutputColumn) (orders : List Advanced.OrderBy) :
    Decidable (OrderSequenceSafe profile projection output orders) :=
  inferInstanceAs (Decidable (_ ∨ _))

inductive SortListValidCore (subqueries : SubqueryJudgment) (profile : Profile) (params : ParameterEnv) :
    CTEEnv → Scope → List Advanced.SelectItem → List OutputColumn → Bool →
    List Advanced.OrderBy → List Parameter → Prop where
  | nil : SortListValidCore subqueries profile params env scope projection output distinct [] []
  | cons (direction : item.direction.stock = true) (head : SortValidCore subqueries profile params env scope projection output distinct item.expr uses)
      (tail : SortListValidCore subqueries profile params env scope projection output distinct items remaining) :
      SortListValidCore subqueries profile params env scope projection output distinct (item :: items) (uses ++ remaining)

inductive OrdersValidCore (subqueries : SubqueryJudgment) (profile : Profile) (params : ParameterEnv) :
    CTEEnv → Scope → List Advanced.SelectItem →
    List OutputColumn → Bool → List Advanced.OrderBy → List Parameter → Prop where
  | nil : OrdersValidCore subqueries profile params env scope projection output distinct [] []
  | checked (items : SortListValidCore subqueries profile params env scope projection output distinct orders uses)
      (sequence : OrderSequenceSafe profile projection output orders) :
      OrdersValidCore subqueries profile params env scope projection output distinct orders uses

/-- A direct sort sees the derivation of its target expression. A stored
relation column has already lost explicit/conflict strength at its query boundary. -/
inductive SortCollationValidCore (subqueries : SubqueryJudgment) (profile : Profile) (params : ParameterEnv) :
    CTEEnv → Scope → List PendingColumn → Advanced.Expr → Prop where
  | ordinal (constant : sortSyntax expr = .integer position)
      (resolved : pending[position.toNat - 1]? = some column)
      (determinate : column.derivation.determinate = true) :
      SortCollationValidCore subqueries profile params env scope pending expr
  | outputName (resolved : pending.find? (fun column => column.name == name) = some column)
      (determinate : column.derivation.determinate = true) :
      SortCollationValidCore subqueries profile params env scope pending (.column none name)
  | inputName (noOutput : pending.find? (fun column => column.name == name) = none)
      (collation : ExprCollationValidCore subqueries profile params env scope (.column none name) type derivation)
      (determinate : derivation.determinate = true) :
      SortCollationValidCore subqueries profile params env scope pending (.column none name)
  | expression (category : SortExpression expr)
      (collation : ExprCollationValidCore subqueries profile params env scope expr type derivation)
      (determinate : derivation.determinate = true) :
      SortCollationValidCore subqueries profile params env scope pending expr

inductive OrdersCollationValidCore (subqueries : SubqueryJudgment) (profile : Profile) (params : ParameterEnv) :
    CTEEnv → Scope → List PendingColumn → List Advanced.OrderBy → Prop where
  | nil : OrdersCollationValidCore subqueries profile params env scope pending []
  | cons (head : SortCollationValidCore subqueries profile params env scope pending item.expr)
      (tail : OrdersCollationValidCore subqueries profile params env scope pending items) :
      OrdersCollationValidCore subqueries profile params env scope pending (item :: items)

def DistinctCollations (distinct : Bool) (pending : List PendingColumn) : Prop :=
  distinct = false ∨ ∀ column ∈ pending, column.derivation.determinate = true

instance (distinct : Bool) (pending : List PendingColumn) :
    Decidable (DistinctCollations distinct pending) := by
  unfold DistinctCollations
  infer_instance

/-- Sorting resolves the targets selected sequentially by SQL92 or SQL99.
DISTINCT then resolves every target. Pagination alone leaves them contextual. -/
def resolveLeafInputs (profile : Profile) (distinct : Bool) (orders : List Advanced.OrderBy)
    (columns : List PendingColumn) : List PendingColumn :=
  let resolved := orderResolvedIndices profile
    (columns.map fun column => (column.name, column.sortKey)) [] orders
  columns.zipIdx.map fun (column, index) =>
    if distinct || resolved.contains index then
      match column.input with
      | .unknown nullable => ⟨column.name, .known ⟨.text, nullable⟩,
          pendingCoercion column.origin column.input column.derivation .text, .known, column.sortKey⟩
      | .known _ => column
    else column

/-- Within the admitted built-in inventory, grouping requires scalar equality,
including element equality for arrays. JSON and JSON[] fail this requirement
at set analysis, unlike the deferred JSON[] comparison execution boundary. -/
def SetGroupingAllowed (op : Advanced.SetOp) (all : Bool) (type : ScalarType) : Prop :=
  (op = .union ∧ all = true) ∨ type.orderable = true

instance (op : Advanced.SetOp) (all : Bool) (type : ScalarType) :
    Decidable (SetGroupingAllowed op all type) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Set analysis replaces a raw UNKNOWN constant with a constant of the
chosen common type. The pending sort key retains its decoded spelling.
NULL, resolved outputs and COLLATE wrappers require no input function. -/
def setLiteralInput (column : PendingColumn) (target : ScalarType) : LiteralInput.Outcome :=
  match column.origin, column.input, column.sortKey with
  | .unknownConstant, .unknown false, some (some text, []) =>
    if target.isBitString then
      if validBitLiteral (.text text) target.dataType then .accepted else .refused "22P02"
    else LiteralInput.classify target.unmodified text
  | .unknownConstant, .unknown false, _ => .outside
  | _, _, _ => .accepted

inductive SetColumnsValid (op : Advanced.SetOp) (all : Bool) :
    List PendingColumn → List PendingColumn → List OutputColumn → Prop where
  | nil : SetColumnsValid op all [] [] []
  | cons (common : conditionalBase [left.input, right.input] = some base)
      (leftCoercion : acceptsInput left.input base = true)
      (rightCoercion : acceptsInput right.input base = true)
      (leftLiteral : setLiteralInput left base = .accepted)
      (rightLiteral : setLiteralInput right base = .accepted)
      (grouping : SetGroupingAllowed op all base)
      (collation : CollationDerivation.merge
        (pendingCoercion left.origin left.input left.derivation base)
        (pendingCoercion right.origin right.input right.derivation base) = some derivation)
      (determinate : (op = .union ∧ all = true) ∨ derivation.determinate = true)
      (tail : SetColumnsValid op all lefts rights output) :
      SetColumnsValid op all (left :: lefts) (right :: rights)
        (⟨left.name, ⟨base, left.input.nullable || right.input.nullable⟩, derivation.identity⟩ :: output)

/-- A compound result has no input-relation namespace for ORDER BY. -/
inductive SetSortValid (output : List OutputColumn) : Advanced.Expr → Prop where
  | ordinal (constant : sortSyntax expr = .integer position)
      (positive : 0 < position) (inRange : position.toNat ≤ output.length)
      (orderable : OrdinalOrderable output position.toNat) : SetSortValid output expr
  | outputName (resolved : output.filter (·.name == name) = [column])
      (orderable : column.type.base.orderable = true) :
      SetSortValid output (.column none name)

inductive SetOrdersValid (output : List OutputColumn) : List Advanced.OrderBy → Prop where
  | nil : SetOrdersValid output []
  | cons (direction : item.direction.stock = true) (head : SetSortValid output item.expr) (tail : SetOrdersValid output items) :
      SetOrdersValid output (item :: items)

/-- The pagination context supplies PostgreSQL's INT8 row-count target.
Integer widening is lossless; NUMERIC/REAL/DOUBLE use catalog assignment casts
whose rounding/range checks remain execution obligations. Unknown NULL acquires
the target type. These are contextual casts, not general operator signatures. -/
inductive RowCountCoercion : ExprType → Prop where
  | unknownNull : RowCountCoercion none
  | smallIntWiden (nullable : Bool) : RowCountCoercion (some ⟨.smallInt, nullable⟩)
  | int32Widen (nullable : Bool) : RowCountCoercion (some ⟨.int32, nullable⟩)
  | int64Identity (nullable : Bool) : RowCountCoercion (some ⟨.int64, nullable⟩)
  | numericAssignment (modifiers : List Nat) (nullable : Bool) :
      RowCountCoercion (some ⟨.numeric modifiers, nullable⟩)
  | realAssignment (nullable : Bool) : RowCountCoercion (some ⟨.real, nullable⟩)
  | doubleAssignment (nullable : Bool) : RowCountCoercion (some ⟨.doublePrecision, nullable⟩)

/-- Every successfully evaluated signed INT32 value embeds unchanged in the
signed INT8 target used by PostgreSQL pagination. This does not assert that
evaluation succeeds or that the value is nonnegative. -/
theorem int32_row_count_widening (value : Int)
    (lower : -2147483648 ≤ value) (upper : value ≤ 2147483647) :
    -9223372036854775808 ≤ value ∧ value ≤ 9223372036854775807 := by
  omega

/-- Pagination expressions have no local row or output-alias bindings.
This is a static typing judgment. Expression evaluation may still fail, and
non-NULL runtime values must satisfy PaginationValueAllowed. In PostgreSQL,
NULL LIMIT means no bound, and NULL OFFSET means zero. -/
inductive PaginationValidCore (subqueries : SubqueryJudgment) (profile : Profile) (params : ParameterEnv) :
    CTEEnv →
    Option Advanced.Expr → List Parameter → Prop where
  | absent : PaginationValidCore subqueries profile params env none []
  | int8Input (typed : ExprValidCore subqueries params env .empty expr type uses)
      (collation : ExprCollationValidCore subqueries profile params env .empty expr type derivation)
      (literal : functionStringLiteral expr = some raw) (admitted : LiteralInput.classify .int64 raw = .accepted) :
      PaginationValidCore subqueries profile params env (some expr) uses
  | present (typed : ExprValidCore subqueries params env .empty expr type uses)
      (collation : ExprCollationValidCore subqueries profile params env .empty expr type derivation)
      (coercion : RowCountCoercion type) :
      PaginationValidCore subqueries profile params env (some expr) uses

/-- A separate execution obligation on an evaluated row count. A static
certificate does not prove this predicate or successful expression evaluation. -/
def PaginationValueAllowed (value : Option Int) : Prop :=
  ∀ count ∈ value, 0 ≤ count

/-- A pagination-only judgment is useful even when other query clauses lack
independent rules. It records occurrences separately for LIMIT and OFFSET.
The two occurrence lists belong to their named bounds; their execution/source
ordering is not asserted here. It makes no assertion about the body, catalog,
output schema, or query-wide parameter notation, which requires occurrences
from every clause and the pagination-layout flag. -/
inductive PaginationBoundsValid (profile : Profile) (params : ParameterEnv)
    (query : Advanced.Query) : List Parameter → List Parameter → Prop where
  | bounds (environment : ParametersWellFormed params)
      (collations : profile.collations.WellFormed)
      (limit : PaginationValidCore NoSubqueries profile params [] query.limit limitUses)
      (offset : PaginationValidCore NoSubqueries profile params [] query.offset offsetUses) :
      PaginationBoundsValid profile params query limitUses offsetUses

structure PaginationBoundsCertificate (profile : Profile) (params : ParameterEnv)
    (query : Advanced.Query) where
  limitUses : List Parameter
  offsetUses : List Parameter
  valid : PaginationBoundsValid profile params query limitUses offsetUses

/-- The remaining value condition, to be checked after successful evaluation
and widening. The certificate supplies no proof of this execution obligation. -/
def PaginationBoundsCertificate.runtimeObligation
    (_certificate : PaginationBoundsCertificate profile params query)
    (limitValue offsetValue : Option Int) : Prop :=
  PaginationValueAllowed limitValue ∧ PaginationValueAllowed offsetValue

/-- PostgreSQL OF resolves the first matching visible relation in range-table
order. This deliberately differs from unique namespace resolution for columns. -/
def LockTarget (scope : Scope) (target : Name) : Prop :=
  target ≠ "" ∧ ∃ relation ∈ scope.relations.find? (fun relation => relation.visible && relation.name == target),
    relation.origin.isBase = true ∧ relation.nullable = false

instance (scope : Scope) (target : Name) : Decidable (LockTarget scope target) := by
  unfold LockTarget
  infer_instance

def LockTargets (scope : Scope) (targets : List Name) : Prop :=
  if targets = [] then ∀ relation ∈ scope.relations,
    relation.origin = .cte ∨ relation.origin = .tableFunction ∨ (relation.origin.isBase = true ∧ relation.nullable = false)
  else ∀ target ∈ targets, LockTarget scope target

instance (scope : Scope) (targets : List Name) : Decidable (LockTargets scope targets) := by
  unfold LockTargets
  infer_instance

/-- This judgment checks target identity and null extension, not privileges,
lock acquisition, waits, or propagation into a selected derived relation. -/
inductive LockingValid (scope : Scope) (distinct : Bool) :
    List Advanced.LockingClause → Prop where
  | nil : LockingValid scope distinct []
  | cons (ordinary : distinct = false)
      (targets : LockTargets scope clause.targets)
      (tail : LockingValid scope distinct clauses) :
      LockingValid scope distinct (clause :: clauses)

def CTENamesValid (ctes : List Advanced.CTE) : Prop :=
  (ctes.map Advanced.CTE.name).Nodup ∧ ∀ cte ∈ ctes, cte.name ≠ ""

instance (ctes : List Advanced.CTE) : Decidable (CTENamesValid ctes) := by
  unfold CTENamesValid
  infer_instance

/-- The body of a WITH query retains all non-WITH clauses and their lexical
parameter order. -/
def withoutWith (query : Advanced.Query) : Advanced.Query :=
  {query with ctes := [], recursive := false}


abbrev ItemsValid (profile : Profile) (params : ParameterEnv) (scope : Scope) (items : List Advanced.SelectItem) (output : List OutputColumn) (uses : List Parameter)
    (subqueries : SubqueryJudgment := NoSubqueries) (env : CTEEnv := []) : Prop :=
  ItemsValidCore subqueries profile params env scope items output uses
namespace ItemsValid
export ItemsValidCore (nil expression all)
end ItemsValid

abbrev ItemsInputValid (profile : Profile) (params : ParameterEnv) (scope : Scope) (items : List Advanced.SelectItem) (output : List PendingColumn) (uses : List Parameter)
    (subqueries : SubqueryJudgment := NoSubqueries) (env : CTEEnv := []) : Prop :=
  ItemsInputValidCore subqueries profile params env scope items output uses
namespace ItemsInputValid
export ItemsInputValidCore (nil expression all)
end ItemsInputValid

abbrev PredicateValid (profile : Profile) (params : ParameterEnv) (scope : Scope) (expr : Option Advanced.Expr) (uses : List Parameter)
    (subqueries : SubqueryJudgment := NoSubqueries) (env : CTEEnv := []) : Prop :=
  PredicateValidCore subqueries profile params env scope expr uses
namespace PredicateValid
export PredicateValidCore (absent booleanInput present)
end PredicateValid

abbrev SortValid (profile : Profile) (params : ParameterEnv) (scope : Scope) (projection : List Advanced.SelectItem) (output : List OutputColumn) (distinct : Bool) (expr : Advanced.Expr) (uses : List Parameter)
    (subqueries : SubqueryJudgment := NoSubqueries) (env : CTEEnv := []) : Prop :=
  SortValidCore subqueries profile params env scope projection output distinct expr uses
namespace SortValid
export SortValidCore (ordinal outputName repeatedName inputName expression)
end SortValid

abbrev SortListValid (profile : Profile) (params : ParameterEnv) (scope : Scope) (projection : List Advanced.SelectItem) (output : List OutputColumn) (distinct : Bool) (orders : List Advanced.OrderBy) (uses : List Parameter)
    (subqueries : SubqueryJudgment := NoSubqueries) (env : CTEEnv := []) : Prop :=
  SortListValidCore subqueries profile params env scope projection output distinct orders uses
namespace SortListValid
export SortListValidCore (nil cons)
end SortListValid

abbrev OrdersValid (profile : Profile) (params : ParameterEnv) (scope : Scope) (projection : List Advanced.SelectItem) (output : List OutputColumn) (distinct : Bool) (orders : List Advanced.OrderBy) (uses : List Parameter)
    (subqueries : SubqueryJudgment := NoSubqueries) (env : CTEEnv := []) : Prop :=
  OrdersValidCore subqueries profile params env scope projection output distinct orders uses
namespace OrdersValid
export OrdersValidCore (nil checked)
end OrdersValid

abbrev SortCollationValid (profile : Profile) (params : ParameterEnv) (scope : Scope) (pending : List PendingColumn) (expr : Advanced.Expr)
    (subqueries : SubqueryJudgment := NoSubqueries) (env : CTEEnv := []) : Prop :=
  SortCollationValidCore subqueries profile params env scope pending expr
namespace SortCollationValid
export SortCollationValidCore (ordinal outputName inputName expression)
end SortCollationValid

abbrev OrdersCollationValid (profile : Profile) (params : ParameterEnv) (scope : Scope) (pending : List PendingColumn) (orders : List Advanced.OrderBy)
    (subqueries : SubqueryJudgment := NoSubqueries) (env : CTEEnv := []) : Prop :=
  OrdersCollationValidCore subqueries profile params env scope pending orders
namespace OrdersCollationValid
export OrdersCollationValidCore (nil cons)
end OrdersCollationValid

abbrev PaginationValid (profile : Profile) (params : ParameterEnv) (expr : Option Advanced.Expr) (uses : List Parameter)
    (subqueries : SubqueryJudgment := NoSubqueries) (env : CTEEnv := []) : Prop :=
  PaginationValidCore subqueries profile params env expr uses
namespace PaginationValid
export PaginationValidCore (absent int8Input present)
end PaginationValid

/-- The nine stock set-returning signatures in the PostgreSQL 16 pg_proc catalog.
Use concrete input OIDs and keep the result typmod unconstrained. In particular, an
all-int2 argument list does not select a unique numeric overload. -/
def seriesElement? (types : List ExprType) : Option ScalarType := do
  let bases : List ScalarType ← types.mapM (fun t => t.map (·.base.unmodified))
  match bases with
  | [.timestamp [], .timestamp [], .interval []] => return .timestamp []
  | [.timestampTZ [], .timestampTZ [], .interval []] => return .timestampTZ []
  | [.timestampTZ [], .timestampTZ [], .interval [], zone] =>
    guard zone.isString
    return .timestampTZ []
  | _ =>
    guard (bases.length == 2 || bases.length == 3)
    guard (bases.all (fun t => [.smallInt,.int32,.int64,.numeric []].contains t))
    if bases.contains (.numeric []) then return .numeric []
    if bases.contains .int64 then return .int64
    guard (bases.contains .int32)
    return .int32

def seriesScope? (base : ScalarType) (alias : Option Name) (names : List Name) (ordinality : Bool) : Option Scope := do
  let relation := alias.getD "generate_series"
  guard (!relation.isEmpty && (names.isEmpty || alias.isSome))
  let values : List OutputColumn := [⟨relation, ⟨base,false⟩, .none⟩] ++
    (if ordinality then [⟨"ordinality", ⟨.int64,false⟩, .none⟩] else [])
  guard (decide (ColumnAliasesValid names values))
  return Scope.ofFunction relation alias.isSome (renameOutput names values)

/-- Non-scalar builtin calls carry their argument expressions through the
source and target rules. This keeps an SRF out of scalar-only contexts and
checks the input of every unknown constant, even when defaults are omitted. -/
def jsonSetTarget (path : List Name) : Bool :=
  (builtinName path).any fun name => (pathFunction? name).any (·.1) ||
    ["json_populate_recordset","jsonb_populate_recordset"].contains name

def pathSetName? (profile : Profile) (path : List Name) : Option Name := do
  let name ← builtinName path
  guard (jsonSetTarget path)
  guard (!profile.tableFunctions.any (fun f => f.name == name &&
    (if path.length == 1 then f.exposeUnqualified else f.schema == "pg_catalog")))
  return name

def pathSetColumn? (name : Name) (keys : List (Option Name))
    (args : List ScalarInput) (literals : List (Option String)) : Option OutputColumn := do
  let selected ← if keys.length == args.length && keys.all Option.isNone &&
      ["json_populate_recordset","jsonb_populate_recordset"].contains name then
      populateRecordSignature name args
    else pathSignature name true keys args
  guard ((args.zip literals).all fun (input,text) => input != .unknown false || text.isSome)
  guard (positionalLiteralInputs selected.inputs literals == .accepted)
  return ⟨name,⟨selected.output,true⟩,none⟩

private def contextualTableCall : Name → Bool
  | "json_to_record" | "json_to_recordset" | "jsonb_to_record" | "jsonb_to_recordset"
  | "json_populate_record" | "json_populate_recordset" | "jsonb_populate_record" | "jsonb_populate_recordset"
  | "unnest" | "ts_debug" | "to_tsquery" | "pg_logical_emit_message"
  | "pg_control_checkpoint" | "pg_control_recovery" | "pg_get_keywords"
  | "pg_logical_slot_get_changes" | "pg_logical_slot_peek_changes"
  | "pg_logical_slot_get_binary_changes" | "pg_logical_slot_peek_binary_changes"
  | "pg_partition_tree" | "pg_partition_ancestors" | "pg_last_committed_xact" => true
  | _ => false

private def contextualTableExpr : Advanced.Expr → Bool
  | .call path _ => (builtinName path).any contextualTableCall
  | _ => false

def containsStockTableCall : Advanced.From → Bool
  | .decorated base _ _ => containsStockTableCall base
  | .functionTable _ calls => calls.any contextualTableExpr
  | .rangeFunction call .. => contextualTableExpr call
  | .join _ l r _ => containsStockTableCall l || containsStockTableCall r
  | _ => false

/-- Retain the contextual argument classes and uncast source strings as
well as the ordinary expression types. A TEXT value and an unknown literal
are distinguishable during function resolution, including through COLLATE. -/
inductive TableCallInput where
  | positional (path : List Name) (types : List ExprType) (collations : List CollationDerivation)
      (actual : List ScalarInput) (literals : List (Option String))
  | scalar (column : OutputColumn)
  deriving Repr, BEq, DecidableEq

def TableCallInput.name? : TableCallInput → Option Name
  | .positional path .. => path.getLast?
  | .scalar column => some column.name

/-- Every actual positional expression has a type and collation derivation
before the returned tuple descriptor is installed in the FROM namespace. -/
inductive TableCallsValid (profile : Profile) (params : ParameterEnv) (outerScope : Scope) :
    List Advanced.Expr → List TableCallInput → List Parameter → Prop where
  | nil : TableCallsValid profile params outerScope [] [] []
  | pathQuery (callee : pathSetName? profile path = some fn)
      (typed : ExprListValid params outerScope args types uses)
      (collations : ExprCollationListValid profile params outerScope args types states)
      (shape : pathSetColumn? fn (args.map fun _ => none) (scalarInputs args types)
          (args.map pgStringLiteral) = some column)
      (tail : TableCallsValid profile params outerScope es inputs rest) :
      TableCallsValid profile params outerScope (.call path args :: es)
        (.scalar column :: inputs) (uses ++ rest)
  | pathNamed (callee : pathSetName? profile path = some fn)
      (typed : ExprListValid params outerScope (args.map CallArgument.expression) types uses)
      (collations : ExprCollationListValid profile params outerScope (args.map CallArgument.expression) types states)
      (shape : pathSetColumn? fn (args.map CallArgument.name?)
          (scalarInputs (args.map CallArgument.expression) types)
          ((args.map CallArgument.expression).map pgStringLiteral) = some column)
      (tail : TableCallsValid profile params outerScope es inputs rest) :
      TableCallsValid profile params outerScope (.namedCall path args :: es)
        (.scalar column :: inputs) (uses ++ rest)
  | cons (typed : ExprListValid params outerScope args types uses)
      (collations : ExprCollationListValid profile params outerScope args collationTypes states)
      (tail : TableCallsValid profile params outerScope es inputs rest) :
      TableCallsValid profile params outerScope (.call path args :: es)
        (.positional path types states (scalarInputs args types) (args.map functionStringLiteral) :: inputs) (uses ++ rest)
  | scalar (name : rangeScalarName? expr = some label)
      (typed : ExprValid params outerScope expr type uses)
      (collation : ExprCollationValid profile params outerScope expr type derivation)
      (tail : TableCallsValid profile params outerScope es inputs rest) :
      TableCallsValid profile params outerScope (expr :: es)
        (.scalar ⟨label, projectedType type, projectedCollation expr type derivation⟩ :: inputs) (uses ++ rest)

inductive FunctionTableError where
  | unsupported | descriptor | setOf | duplicate | tooMany | aliasCount | collationType
  | input (sqlstate : String)
  deriving Repr, BEq, DecidableEq

def FunctionTableError.sqlstate : FunctionTableError → Option String
  | .unsupported => none | .descriptor => some "42601" | .setOf => some "42P16"
  | .duplicate => some "42701" | .tooMany => some "54011" | .aliasCount => some "42P10"
  | .collationType => some "42804"
  | .input state => some state

private def resultColumns (profile : Profile) (defs : List FunctionResultColumn) :
    Except FunctionTableError (List OutputColumn) := do
  if defs.length > 1600 then throw .tooMany
  let cols ← defs.mapM fun d => do
    unless d.modifierCount == 0 do throw .unsupported
    if d.type.setOf then throw .setOf
    -- pg_type 1007 names the same array type as integer[].
    let target : Advanced.DataType := match d.type.lookupType with
      | ⟨.named none "_int4",[]⟩ | ⟨.named (some "pg_catalog") "_int4",[]⟩ => ⟨.array .int,[]⟩
      | t => t
    unless decide (DataTypeWellFormed target) do throw .unsupported
    let some t := transientType target | throw .unsupported
    let coll ← match d.collation with
      | none => pure t.defaultCollation
      | some path => do
        let some coll := profile.collations.lookup path | throw .unsupported
        unless t.collatable do throw .collationType
        pure (some coll.id)
    return (⟨d.name,⟨t,true⟩,coll⟩ : OutputColumn)
  unless (cols.map (·.name)).Nodup do throw .duplicate
  return cols

/-- Each known position must match its OID. For an unknown input, TEXT is
the preferred string type. A call requiring any further conversion stays
outside this rule. The effective catalog excludes variadics and defaults. -/
def positionalTableInputs (types : List ExprType) (inputs : List ScalarType) : Bool :=
  types.length == inputs.length && (types.zip inputs).all fun (actual, expected) =>
    match actual with
    | some arg => arg.base.unmodified == expected.unmodified
    | none => expected == .text

def stockTableFunction? (name : Name) (types : List ExprType) : Option ExactTableBuiltin :=
  match (exactTableBuiltinCatalog name).filter (fun row => positionalTableInputs types row.inputs) with
  | [f] => some f
  | _ => none

theorem stockTableFunction_sound {name : Name} {types : List ExprType} {f : ExactTableBuiltin}
    (resolved : stockTableFunction? name types = some f) :
    f ∈ exactTableBuiltinCatalog name ∧ positionalTableInputs types f.inputs = true := by
  unfold stockTableFunction? at resolved
  split at resolved
  · rename_i row h
    cases resolved
    apply (List.mem_filter (p := fun r : ExactTableBuiltin => positionalTableInputs types r.inputs)).mp
    simp [h]
  · contradiction

private def resolvePositionalTableCall (profile : Profile) (path : List Name) (types : List ExprType) :
    Except FunctionTableError (Name × TableFunctionResult × Option ScalarType) := do
  let (schema, name) ← match path with
    | [name] => pure (none, name) | [schema,name] => pure (some schema,name)
    | _ => throw .unsupported
  let candidates := profile.tableFunctions.filter fun f => f.name == name &&
    (schema == some f.schema || (schema.isNone && f.exposeUnqualified))
  let exact := candidates.filter fun f =>
    (f.inputs.mapM concreteType).any (positionalTableInputs types)
  if !candidates.isEmpty then
    let [f] := exact | throw .unsupported
    return (name, f.result, none)
  unless schema.isNone || schema == some "pg_catalog" do throw .unsupported
  if let some fact := stockTableFunction? name types then return (name,fact.result,none)
  if name == "generate_subscripts" then
    match types with
    | [some ⟨.array _,_⟩,some ⟨.int32,_⟩]
    | [some ⟨.array _,_⟩,some ⟨.int32,_⟩,some ⟨.bool,_⟩] =>
      return (name,.scalar ScalarType.int32.dataType none,some .int32)
    | _ => throw .unsupported
  if name == "generate_series" then
    let some base := seriesElement? types | throw .unsupported
    return (name,.scalar base.dataType none,some base)
  throw .unsupported

private inductive TableCallBinding where
  | positional (resolved : Name × TableFunctionResult × Option ScalarType) (collations : List CollationDerivation)
  | scalar (column : OutputColumn)
  | columns (fields : List OutputColumn)

private def tableField (label : Name) (t : ScalarType) : OutputColumn :=
  ⟨label,⟨t,true⟩,t.defaultCollation⟩

/-- PostgreSQL expands unqualified multi-argument UNNEST into independent
one-argument calls. Each has its own input collation, column descriptor and
polymorphic instantiation. Function results lose input typmods. A single
unnamed scalar takes a relation alias, while OUT names and expanded members
retain their own labels. Padding may supply NULL to any member. -/
private def unnestBinding (path : List Name) (args : List ScalarInput)
    (collations : List CollationDerivation) : Except FunctionTableError TableCallBinding := do
  unless !args.isEmpty && args.length == collations.length && args.length ≤ 100 do throw .unsupported
  if args.length > 1 && path.length > 1 then throw (.input "42883")
  if args matches [.known ⟨.array (.catalogAtom .anonymousRecord),_⟩] then
    return .positional ("unnest",.record,none) collations
  let parts ← (args.zip collations).mapM fun (arg, coll) => do
    -- UNKNOWN cannot select among anyarray, anymultirange and tsvector.
    let some base := arg.base.map ScalarType.unmodified | throw (.input "42725")
    match base with
    | .array elem =>
      if elem == .catalogAtom .anonymousRecord then throw .unsupported
      pure [(⟨"unnest",⟨elem,true⟩,(elem.collationResult coll).identity⟩ : OutputColumn)]
    | .catalogAtom .int2vector => pure [tableField "unnest" .smallInt]
    | .catalogAtom .oidvector => pure [tableField "unnest" (.catalogAtom .oid)]
    | .catalogAtom .tsvector =>
      pure [tableField "lexeme" .text,tableField "positions" (.array .smallInt),
        tableField "weights" (.array .text)]
    | _ =>
      if base.isString || base.numericRank.isSome || base == .bool then throw (.input "42883")
      let some range := base.singleRange? | throw .unsupported
      if base == range then throw (.input "42883")
      pure [tableField "unnest" range]
  match parts.flatten with
  | [one] => return .scalar one
  | fields => return .columns fields

/-- Bind an ordinary signature before checking input functions. JSON record
field conversion happens at execution. The source document itself must pass
json_in or jsonb_in when it is an unknown literal. -/
private def tableInputs (catalog : List FunctionOverload) (actual : List ScalarInput)
    (literals : List (Option String)) (collations : List CollationDerivation) :
    Except FunctionTableError FunctionOverload := do
  let some selected := resolveOverload catalog actual | throw .unsupported
  unless (actual.zip literals).all (fun (a,s) => a != .unknown false || s.isSome) do throw .unsupported
  match positionalLiteralInputs selected.inputs literals with
  | .accepted =>
    -- Resolve each range function independently. Even a noncollatable
    -- result can have conflicting explicit collations on its text inputs.
    let inputs := (selected.inputs.zip collations).filterMap fun (target, c) =>
      if target.collatable then some c else none
    unless (CollationDerivation.mergeList inputs).isSome do throw (.input "42P21")
    return selected
  | .refused state => throw (.input state)
  | .outside => throw .unsupported

private def contextualBinding (name : Name) (path : List Name) (args : List ScalarInput)
    (collations : List CollationDerivation) (literals : List (Option String)) :
    Except FunctionTableError TableCallBinding := do
  unless args.length == collations.length && args.length == literals.length do throw .unsupported
  let relation := ScalarType.catalogAtom .regclass
  let config := ScalarType.catalogAtom .regconfig
  match name with
  | "unnest" => unnestBinding path args collations
  | "json_populate_record" | "jsonb_populate_record" =>
    if let some state := populateRecordError? name args literals then throw (.input state)
    let some selected := populateRecordSignature name args | throw .unsupported
    let _ ← tableInputs [selected] args literals collations
    return .positional (name,.record,none) collations
  | "json_to_record" | "json_to_recordset" | "jsonb_to_record" | "jsonb_to_recordset" =>
    let target := if name.startsWith "jsonb_" then ScalarType.jsonb else .json
    if let [a] := args then
      if a.base == some .text then throw (.input "42883")
    let _ ← tableInputs [⟨[target],.catalogAtom .anonymousRecord⟩] args literals collations
    return .positional (name,.record,none) collations
  | "ts_debug" | "to_tsquery" =>
    let out := if name == "ts_debug" then ScalarType.catalogAtom .anonymousRecord else .catalogAtom .tsquery
    let _ ← tableInputs [⟨[.text],out⟩,⟨[config,.text],out⟩] args literals collations
    if name == "to_tsquery" then return .scalar (tableField name out)
    let dict := ScalarType.catalogAtom .regdictionary
    return .columns [tableField "alias" .text,tableField "description" .text,tableField "token" .text,
      tableField "dictionaries" dict.asArray,tableField "dictionary" dict,tableField "lexemes" (.array .text)]
  | "pg_logical_emit_message" =>
    let lsn := ScalarType.catalogAtom .pgLsn
    let _ ← tableInputs [⟨[.bool,.text,.text],lsn⟩,⟨[.bool,.text,.bytea],lsn⟩] args literals collations
    return .scalar (tableField name lsn)
  | "pg_control_checkpoint" =>
    unless args.isEmpty do throw .unsupported
    let lsn := ScalarType.catalogAtom .pgLsn
    let xid := ScalarType.catalogAtom .xid
    let oid := ScalarType.catalogAtom .oid
    return .columns [tableField "checkpoint_lsn" lsn,tableField "redo_lsn" lsn,tableField "redo_wal_file" .text,
      tableField "timeline_id" .int32,tableField "prev_timeline_id" .int32,tableField "full_page_writes" .bool,
      tableField "next_xid" .text,tableField "next_oid" oid,tableField "next_multixact_id" xid,
      tableField "next_multi_offset" xid,tableField "oldest_xid" xid,tableField "oldest_xid_dbid" oid,
      tableField "oldest_active_xid" xid,tableField "oldest_multi_xid" xid,tableField "oldest_multi_dbid" oid,
      tableField "oldest_commit_ts_xid" xid,tableField "newest_commit_ts_xid" xid,
      tableField "checkpoint_time" (.timestampTZ [])]
  | "pg_control_recovery" =>
    unless args.isEmpty do throw .unsupported
    let lsn := ScalarType.catalogAtom .pgLsn
    return .columns [tableField "min_recovery_end_lsn" lsn,tableField "min_recovery_end_timeline" .int32,
      tableField "backup_start_lsn" lsn,tableField "backup_end_lsn" lsn,tableField "end_of_backup_record_required" .bool]
  | "pg_get_keywords" =>
    unless args.isEmpty do throw .unsupported
    return .columns [tableField "word" .text,tableField "catcode" (.catalogAtom .internalChar),
      tableField "barelabel" .bool,tableField "catdesc" .text,tableField "baredesc" .text]
  | "pg_logical_slot_get_changes" | "pg_logical_slot_peek_changes"
  | "pg_logical_slot_get_binary_changes" | "pg_logical_slot_peek_binary_changes" =>
    -- The variadic options array defaults to empty. Only direct positional
    -- calls reach this branch. Slot state and option contents are runtime checks.
    unless 3 ≤ args.length && args.length ≤ 100 do throw .unsupported
    let lsn := ScalarType.catalogAtom .pgLsn
    let inputs := [.name,lsn,.int32] ++ List.replicate (args.length - 3) .text
    let _ ← tableInputs [⟨inputs,.catalogAtom .anonymousRecord⟩] args literals collations
    let data := if name.endsWith "_binary_changes" then ScalarType.bytea else .text
    return .columns [tableField "lsn" lsn,tableField "xid" (.catalogAtom .xid),tableField "data" data]
  | "pg_last_committed_xact" =>
    unless args.isEmpty do throw .unsupported
    return .columns [tableField "xid" (.catalogAtom .xid),tableField "timestamp" (.timestampTZ []),
      tableField "roident" (.catalogAtom .oid)]
  | "pg_partition_tree" | "pg_partition_ancestors" =>
    let [a] := args | throw .unsupported
    -- Unknown relation names need an object lookup. Restrict this rule to
    -- concrete regclass values and integers with pg_cast edges to regclass.
    unless a.base.any (fun t => [.smallInt,.int32,.int64,.catalogAtom .oid,relation].contains t) do
      throw .unsupported
    let relid := tableField "relid" relation
    if name == "pg_partition_ancestors" then return .columns [relid]
    return .columns [relid,tableField "parentrelid" relation,tableField "isleaf" .bool,tableField "level" .int32]
  | _ => throw .unsupported

private def simpleTableInput (t : ScalarType) : Bool :=
  t.numericRank.isSome || [.bool,.text,.varchar [],.char []].contains t.unmodified

def visibleTableFunctions (profile : Profile) (path : List Name) : List EffectiveTableFunction :=
  profile.tableFunctions.filter fun f => match path with
    | [name] => f.name == name && f.exposeUnqualified
    | [schema,name] => f.name == name && f.schema == schema
    | _ => false

/-- Only the argument types select a candidate. The result descriptor
is recovered from the very same entry after contextual input checking. -/
def closedTableCall (profile : Profile) (path : List Name) (actual : List ScalarInput)
    (literals : List (Option String)) (collations : List CollationDerivation) :
    Except FunctionTableError {f // f ∈ visibleTableFunctions profile path} := do
  unless profile.closedTableFunctions.contains path && actual.length == literals.length &&
      actual.length == collations.length && actual.length ≤ 100 do throw .unsupported
  let options := (visibleTableFunctions profile path).filter (fun f => f.inputs.length == actual.length)
  unless actual.all (fun a => a.base.all simpleTableInput) do throw .unsupported
  let catalog ← options.mapM fun f => do
    let some types := f.inputs.mapM concreteType | throw .unsupported
    unless types.all simpleTableInput do throw .unsupported
    return (⟨types.map ScalarType.unmodified, .catalogAtom .anonymousRecord⟩ : FunctionOverload)
  unless (catalog.map (·.inputs)).Nodup do throw .unsupported
  let compatible := catalog.filter fun c =>
    (actual.zip c.inputs).all fun (a,t) => acceptsInput a t
  if compatible.isEmpty then throw (.input "42883")
  if compatible.length > 1 && (actual.filter (·.base.isNone)).length > 1 then throw .unsupported
  if (resolveOverload compatible actual).isNone then
    if actual.all (·.base.isSome) || actual.length == 1 then throw (.input "42725")
    throw .unsupported
  let chosen ← tableInputs compatible actual literals collations
  let matchesInput := fun (f : EffectiveTableFunction) =>
    (f.inputs.mapM concreteType).any fun ts => ts.map ScalarType.unmodified == chosen.inputs
  match selected : options.filter matchesInput with
  | [f] =>
    have member : f ∈ options.filter matchesInput := by simp only [selected, List.mem_singleton]
    have inOptions := (List.mem_filter.mp member).1
    return ⟨f,(List.mem_filter.mp inOptions).1⟩
  | _ => throw .unsupported

private def resolveTableCall (profile : Profile) : TableCallInput → Except FunctionTableError TableCallBinding
  | .positional path types collations actual literals => do
    if profile.closedTableFunctions.contains path then
      if let some fn := builtinName path then
        if contextualTableCall fn || !((exactTableBuiltinCatalog fn).isEmpty) ||
            !(exactBuiltinCatalog fn).isEmpty || !(functionCatalog fn).isEmpty ||
            ["generate_series","generate_subscripts"].contains fn then throw .unsupported
      let f ← closedTableCall profile path actual literals collations
      return .positional (f.val.name,f.val.result,none) collations
    if let some name := builtinName path then
      if contextualTableCall name && !profile.tableFunctions.any (fun f => f.name == name &&
          (if path.length == 1 then f.exposeUnqualified else f.schema == "pg_catalog")) then
        return ← contextualBinding name path actual collations literals
    return .positional (← resolvePositionalTableCall profile path types) collations
  | .scalar column => .ok (.scalar column)

private def tableMemberColumns (profile : Profile) (singleAlias : Option Name)
    (binding : TableCallBinding)
    (defs : List FunctionResultColumn) : Except FunctionTableError (List OutputColumn) := do
  match binding with
  | .columns fields =>
    unless defs.isEmpty do throw .descriptor
    return fields
  | .scalar column =>
    if column.type.base == .catalogAtom .anonymousRecord then
      if defs.isEmpty then throw .descriptor
      return ← resultColumns profile defs
    if defs.isEmpty then return [{column with name := singleAlias.getD column.name}]
    else throw .descriptor
  | .positional (name, result, series) collations =>
    match result with
    | .record =>
      if defs.isEmpty then throw .descriptor
      resultColumns profile defs
    | .composite fields =>
      unless defs.isEmpty do throw .descriptor
      if fields.isEmpty then throw .unsupported
      resultColumns profile fields
    | .scalar dt out =>
      unless defs.isEmpty do throw .descriptor
      let some t := concreteType dt | throw .unsupported
      let some inputColl := CollationDerivation.mergeList collations | throw .unsupported
      return [⟨out.getD (singleAlias.getD name),⟨t,series.isNone⟩,(t.collationResult inputColl).identity⟩]

def functionTableScope (profile : Profile) (spec : FunctionTable) (inputs : List TableCallInput) :
    Except FunctionTableError Scope := do
  let first :: _ := inputs | throw .unsupported
  unless inputs.length == spec.descriptors.length && (spec.rowsFrom || inputs.length == 1) do throw .unsupported
  let resolved ← inputs.mapM (resolveTableCall profile)
  let descriptors ← if spec.outerDescriptor.isEmpty then pure spec.descriptors else do
    unless inputs.length == 1 && !spec.ordinality && spec.descriptors.all List.isEmpty do throw .descriptor
    pure [spec.outerDescriptor]
  let singleAlias := if inputs.length == 1 then spec.alias else none
  let members ← (resolved.zip descriptors).mapM fun (binding, defs) =>
    tableMemberColumns profile singleAlias binding defs
  let cols := if inputs.length == 1 then members.flatten else
    members.flatten.map fun c => { c with type := { c.type with nullable := true } }
  let output := if spec.ordinality then cols ++ [⟨"ordinality",⟨.int64,false⟩,none⟩] else cols
  if output.length > 1664 then throw .tooMany
  unless decide (ColumnAliasesValid spec.aliases output) do throw .aliasCount
  let some name := spec.alias <|> first.name? | throw .unsupported
  return Scope.ofFunction name spec.alias.isSome (renameOutput spec.aliases output)

def plainFunctionTable (alias : Option Name) (columns : List Name) (lateral ord : Bool) : FunctionTable :=
  ⟨false,lateral,ord,alias,columns,[[]],[]⟩

/-- XMLTABLE analyzes its XPath, document and per-column DEFAULT expressions
    before executing XPath against any rows. Each operand remains in source order. -/
inductive XmlTableError where
  | unsupported | syntax | wrongType | aliasCount
  deriving Repr, BEq, DecidableEq

def XmlTableError.sqlstate : XmlTableError → Option String
  | .unsupported => none | .syntax => some "42601" | .wrongType => some "42804" | .aliasCount => some "42P10"

private def xmlTableName (n : Name) := !n.isEmpty && !n.toList.contains '\x00' && n.utf8ByteSize ≤ 63

private def xmlTextInput (v : ScalarInput) : Bool := match v.base with
  | none => true
  | some t => t.isString || t.numericRank.isSome || t == ScalarType.bool ||
      t == ScalarType.catalogAtom .xml || t == .catalogAtom .anonymousRecord

private def xmlDefaultInput (target : ScalarType) (v : ScalarInput) (raw : Option String) :
    Except XmlTableError Unit := do
  match v with
  | .unknown true => return
  | .unknown false =>
    if target.isString && raw.isSome then return
    if [.smallInt,.int32,.int64].contains target && raw.any (fun s => s.toInt?.any (fun n => n.natAbs ≤ 32767)) then return
    throw .unsupported
  | .known source =>
    if source.base == target || implicitCast source.base target then return
    if [.smallInt,.int32,.int64].contains target && (source.base.isString || source.base == .bool) then throw .wrongType
    throw .unsupported

private def xmlColumnInputs (target : ScalarType) : List XmlColumnOption → List (ScalarInput × Option String) →
    Except XmlTableError (List (ScalarInput × Option String))
  | [], args => .ok args
  | opt :: opts,args => do
    if !opt.hasOperand then return ← xmlColumnInputs target opts args
    let ((a,literal) :: rest) := args | throw .unsupported
    if opt == .path then unless xmlTextInput a do throw .unsupported
    else xmlDefaultInput target a literal
    xmlColumnInputs target opts rest

private def xmlColumns : List XmlTableColumn → List (ScalarInput × Option String) →
    Except XmlTableError (List OutputColumn)
  | [], [] => .ok []
  | [],_ => .error .unsupported
  | .modified .. :: _, _ => .error .unsupported
  | .ordinality name :: cols,args => do
    return ⟨name,⟨.int32,false⟩,none⟩ :: (← xmlColumns cols args)
  | .value name target options :: cols,args => do
    unless decide (DataTypeWellFormed target) do throw .unsupported
    let some typ := concreteType target | throw .unsupported
    unless options.Nodup && !(options.contains .notNull && options.contains .nullAllowed) do throw .syntax
    let remaining ← xmlColumnInputs typ options args
    return ⟨name,⟨typ,!options.contains .notNull⟩,typ.defaultCollation⟩ :: (← xmlColumns cols remaining)

def xmlTableScope (spec : XmlTableSpec) (args : List ScalarInput) (literals : List (Option String))
    (alias : Option Name) (names : List Name) : Except XmlTableError Scope := do
  unless args.length == spec.arity && literals.length == args.length && !spec.columns.isEmpty do throw .unsupported
  unless (spec.namespaces.filterMap id ++ spec.columns.map XmlTableColumn.name ++ alias.toList ++ names).all xmlTableName do throw .unsupported
  let withLiterals := args.zip literals
  let count := spec.namespaces.length
  let (xpath :: (doc,literal) :: values) := withLiterals.drop count | throw .unsupported
  unless (args.take count).all xmlTextInput && xmlTextInput xpath.1 do throw .unsupported
  match doc with
  | .unknown true => pure ()
  | .unknown false => unless literal.any simpleXmlDocument do throw .unsupported
  | .known t => unless t.base == .catalogAtom .xml do throw .wrongType
  unless spec.namespaces.Nodup && (spec.columns.map XmlTableColumn.name).Nodup &&
      (spec.columns.filter (fun | .ordinality _ => true | _ => false)).length ≤ 1 do throw .syntax
  let output ← xmlColumns spec.columns values
  unless names.length ≤ output.length do throw .aliasCount
  if !names.isEmpty && alias.isNone then throw .unsupported
  return Scope.ofFunction (alias.getD "xmltable") alias.isSome (renameOutput names output)

structure XmlTableRefuted (params : ParameterEnv) (outerScope : Scope)
    (spec : XmlTableSpec) (args : List Advanced.Expr) (alias : Option Name) (names : List Name)
    (code : String) : Prop where
  cause : ∃ types uses reason, ExprListValid params outerScope args types uses ∧
    xmlTableScope spec (scalarInputs args types) (args.map pgStringLiteral) alias names = .error reason ∧ reason.sqlstate = some code

structure XmlTableValid (profile : Profile) (params : ParameterEnv) (outerScope : Scope)
    (spec : XmlTableSpec) (args : List Advanced.Expr) (alias : Option Name) (names : List Name)
    (scope : Scope) (uses : List Parameter) : Prop where
  derivation : ∃ types collationTypes states, ExprListValid params outerScope args types uses ∧
    ExprCollationListValid profile params outerScope args collationTypes states ∧
    xmlTableScope spec (scalarInputs args types) (args.map pgStringLiteral) alias names = .ok scope

/-- A parenthesized CROSS JOIN can end in an XMLTABLE whose arguments
refer to any preceding namespace. Collect the earlier factors in order,
without crossing a qualified join, an alias boundary or a subquery. -/
inductive XmlTail : Advanced.From → Advanced.From → Advanced.From → Advanced.From → Prop where
  | last : XmlTail left (.xmlTable spec args a ns lat) left (.xmlTable spec args a ns lat)
  | nested (next : XmlTail (.join .cross left middle .none) right earlier x) :
      XmlTail left (.join .cross middle right .none) earlier x

theorem XmlTail.smaller (bound : XmlTail l r earlier x) :
    sizeOf (some earlier) < sizeOf (some (Advanced.From.join .cross l r .none)) := by
  induction bound with
  | last => simp <;> omega
  | nested _ ih => simp at ih ⊢; omega

/-- PostgreSQL adds a USING alias alongside both operand namespaces. Its star
and qualified lookup expose only the merged keys. -/
def usingAliasScope (scope : Scope) (keys : List Name) (name : Name) : Scope :=
  {scope with relations := scope.relations ++ (Scope.ofOutput name (scope.output.take keys.length)).relations}

def usingAliasFree (scope : Scope) (name : Name) : Bool :=
  !name.isEmpty && !scope.relations.any (fun r => r.visible && r.name == name)

/-- PostgreSQL rejects an uncast NULL count with WITH TIES. Expressions
such as NULL::bigint retain their normal pagination typing rules. -/
def rawNullCount : Option Advanced.Expr → Bool
  | some .null => true
  | _ => false

mutual
  /-- Every ON predicate sees exactly its two child scopes, before this join's
  own NULL extension. Parameters are visited left source, right source, then ON.
  USING/NATURAL preserve separate qualified and exposed scopes. Non-LATERAL
  derived sources expose a certified child row without fabricating catalog metadata. -/
  inductive SourceValid (profile : Profile) (catalog : Catalog) (params : ParameterEnv) :
      CTEEnv → Option Advanced.From → Scope → List Parameter → Prop where
    | empty : SourceValid profile catalog params env none .empty []
    /-- An alias on the entire join hides both inputs, including their
    qualifiers. Only the joined output is visible outside the parentheses.
    Column aliases rename a prefix after USING/NATURAL key merging. -/
    | joinAlias (bound : SourceValid profile catalog params env (some (.join kind left right joinTest)) scope uses)
        (plain : scope.starOutput = none) (nameValid : name ≠ "")
        (aliases : ColumnAliasesValid names scope.output) :
        SourceValid profile catalog params env
          (some (.decorated (.join kind left right joinTest) (.alias name names) []))
          (Scope.ofOutput name (renameOutput names scope.output)) uses
    | usingAlias (bound : SourceValid profile catalog params env (some (.join kind left right (.using keys))) scope uses)
        (fresh : usingAliasFree scope name = true) :
        SourceValid profile catalog params env (some (.decorated (.join kind left right (.using keys)) (.usingAlias name) []))
          (usingAliasScope scope keys name) uses
    | inheritance (bound : SourceValid profile catalog params env (some (.table n a cols ns)) scope uses) :
        SourceValid profile catalog params env (some (.decorated (.table n a cols ns) (.inheritance only) [])) scope uses
    | table (unshadowed : schema.isSome = true ∨ env.lookup name = none)
        (present : table ∈ catalog) (resolved : table.matchesReference name schema = true)
        (aliasValid : ∀ aliasName ∈ alias, aliasName ≠ "")
        (columns : TableColumns table table.columns bindings) :
        SourceValid profile catalog params env (some (.table name alias [] schema)) (Scope.ofTable table.identity alias bindings) []
    | tableRenamed (unshadowed : schema.isSome = true ∨ env.lookup name = none)
        (present : table ∈ catalog) (resolved : table.matchesReference name schema = true)
        (aliasValid : alias ≠ "")
        (columns : TableColumns table table.columns bindings)
        (aliasesValid : ColumnAliasesValid aliases bindings) :
        SourceValid profile catalog params env (some (.table name (some alias) aliases schema))
          (Scope.ofTable table.identity (some alias) (renameOutput aliases bindings)) []
    | cte (resolved : env.lookup name = some binding)
        (aliasValid : ∀ aliasName ∈ alias, aliasName ≠ "")
        (columnsValid : ColumnAliasesValid columns (binding.output.take binding.ordinaryWidth))
        (aliasRequired : columns = [] ∨ alias.isSome = true) :
        SourceValid profile catalog params env (some (.table name alias columns none))
          (binding.scope name alias columns) []
    /-- A list separator concatenates the same ordinary columns and
    parameter uses as a product. The original tree remains available to
    judgments for implicit system columns and correlated references. -/
    | comma (product : SourceValid profile catalog params env (some (.join .cross left right .none)) scope uses) :
        SourceValid profile catalog params env (some (.join .cross left right .comma)) scope uses
    | cross (leftValid : SourceValid profile catalog params env (some left) leftScope leftUses)
        (rightValid : SourceValid profile catalog params env (some right) rightScope rightUses)
        (namespaces : JoinNamespacesValid leftScope rightScope right) :
        SourceValid profile catalog params env (some (.join .cross left right .none))
          (leftScope ++ rightScope) (leftUses ++ rightUses)
    | on (leftValid : SourceValid profile catalog params env (some left) leftScope leftUses)
        (rightValid : SourceValid profile catalog params env (some right) rightScope rightUses)
        (namespaces : JoinNamespacesValid leftScope rightScope right)
        (kindValid : kind ≠ .cross)
        (condition : PredicateValidCore (QueryValid profile catalog params) profile params env (leftScope ++ rightScope) (some expr) onUses) :
        SourceValid profile catalog params env (some (.join kind left right (.on expr)))
          (joinScope kind leftScope rightScope) (leftUses ++ rightUses ++ onUses)
    | using (leftValid : SourceValid profile catalog params env (some left) leftScope leftUses)
        (rightValid : SourceValid profile catalog params env (some right) rightScope rightUses)
        (namespaces : JoinNamespacesValid leftScope rightScope right)
        (kindValid : kind ≠ .cross) (nonempty : keys ≠ []) (unique : keys.Nodup)
        (keysValid : JoinKeysValid kind leftScope.output rightScope.output keys merged) :
        SourceValid profile catalog params env (some (.join kind left right (.using keys)))
          (mergedJoinScope kind leftScope rightScope keys merged) (leftUses ++ rightUses)
    | natural (leftValid : SourceValid profile catalog params env (some left) leftScope leftUses)
        (rightValid : SourceValid profile catalog params env (some right) rightScope rightUses)
        (namespaces : JoinNamespacesValid leftScope rightScope right)
        (kindValid : kind ≠ .cross)
        (unique : (naturalJoinKeys leftScope.output rightScope.output).Nodup)
        (keysValid : JoinKeysValid kind leftScope.output rightScope.output
          (naturalJoinKeys leftScope.output rightScope.output) merged) :
        SourceValid profile catalog params env (some (.join kind left right .natural))
          (mergedJoinScope kind leftScope rightScope
            (naturalJoinKeys leftScope.output rightScope.output) merged) (leftUses ++ rightUses)
    | xmlTable (derived : XmlTableValid profile params .empty spec args alias names scope uses) :
        SourceValid profile catalog params env (some (.xmlTable spec args alias names lateral)) scope uses
    | xmlTableNested (tail : XmlTail left right earlier (.xmlTable spec args alias names lateral))
        (preceding : SourceValid profile catalog params env (some earlier) earlierScope earlierUses)
        (derived : XmlTableValid profile params earlierScope spec args alias names xmlScope xmlUses)
        (aliases : JoinAliasesDistinct earlierScope xmlScope) :
        SourceValid profile catalog params env (some (.join .cross left right .none))
          (earlierScope ++ xmlScope) (earlierUses ++ xmlUses)
    | xmlTableCross (leftValid : SourceValid profile catalog params env (some left) leftScope leftUses)
        (derived : XmlTableValid profile params leftScope spec args alias names rightScope rightUses)
        (aliases : JoinAliasesDistinct leftScope rightScope) :
        SourceValid profile catalog params env (some (.join .cross left (.xmlTable spec args alias names lateral) .none))
          (leftScope ++ rightScope) (leftUses ++ rightUses)
    | functionTableCross (leftValid : SourceValid profile catalog params env (some left) leftScope leftUses)
        (calls : TableCallsValid profile params leftScope es inputs uses)
        (shape : functionTableScope profile spec inputs = .ok scope)
        (aliases : JoinAliasesDistinct leftScope scope) :
        SourceValid profile catalog params env (some (.join .cross left (.functionTable spec es) .none))
          (leftScope ++ scope) (leftUses ++ uses)
    | functionSingleCross (leftValid : SourceValid profile catalog params env (some left) leftScope leftUses)
        (call : TableCallsValid profile params leftScope [e] inputs uses)
        (shape : functionTableScope profile (plainFunctionTable alias cols lat ord) inputs = .ok scope)
        (aliases : JoinAliasesDistinct leftScope scope) :
        SourceValid profile catalog params env (some (.join .cross left (.rangeFunction e alias cols lat ord) .none))
          (leftScope ++ scope) (leftUses ++ uses)
    | functionTable (calls : TableCallsValid profile params .empty es inputs uses)
        (shape : functionTableScope profile spec inputs = .ok scope) :
        SourceValid profile catalog params env (some (.functionTable spec es)) scope uses
    | functionSingle (call : TableCallsValid profile params .empty [e] inputs uses)
        (shape : functionTableScope profile (plainFunctionTable alias cols lat ord) inputs = .ok scope) :
        SourceValid profile catalog params env (some (.rangeFunction e alias cols lat ord)) scope uses
    | series (builtin : path = ["generate_series"] ∨ path = ["pg_catalog","generate_series"])
        (arguments : ExprListValid params .empty args types uses)
        (collations : ExprCollationListValid profile params .empty args collationTypes states)
        (overload : seriesElement? types = some base) (output : seriesScope? base alias columns ord = some scope) :
        SourceValid profile catalog params env (some (.rangeFunction (.call path args) alias columns lateral ord)) scope uses
    | derivedAnonymous (queryValid : QueryValid profile catalog params (CTEEnv.nested env) query output uses)
        (nonLateral : lateral = false) :
        SourceValid profile catalog params env (some (.derivedAnonymous query lateral))
          (Scope.ofAnonymousOutput output) uses
    | derived (queryValid : QueryValid profile catalog params (CTEEnv.nested env) query output uses)
        (aliasValid : alias ≠ "") (columnsValid : ColumnAliasesValid columns output)
        (nonLateral : lateral = false) :
        SourceValid profile catalog params env (some (.derived query alias columns lateral))
          (Scope.ofOutput alias (renameOutput columns output)) uses

  /-- Internal query derivations collect complete lexical occurrences. Nested
  queries do not restart anonymous ordinals or assert global notation validity. -/
  inductive QueryValid (profile : Profile) (catalog : Catalog) (params : ParameterEnv) :
      CTEEnv → Advanced.Query → List OutputColumn → List Parameter → Prop where
    | inertWindows (inert : NamedWindow.inert ds = true)
        (child : QueryValid profile catalog params env
          ⟨.select s,ctes,recFlag,orders,limit,offset,locks,offsetFirst⟩ columns uses) :
        QueryValid profile catalog params env
          ⟨.namedWindows s ds [],ctes,recFlag,orders,limit,offset,locks,offsetFirst⟩ columns uses
    | fetchTies (sorted : q.orderBy ≠ []) (count : q.limit.isSome = true)
        (nonNull : rawNullCount q.limit = false)
        (locks : q.locking.all (fun l => l.waitPolicy != .skipLocked) = true)
        (child : QueryValid profile catalog params env q columns uses) :
        QueryValid profile catalog params env {body := .fetchWithTies q} columns uses
    | basic {select : Advanced.Select}
        (names : CTENamesValid ctes)
        (definitions : CTEsValid profile catalog params env ctes visible cteUses)
        (source : SourceValid profile catalog params visible select.source scope sourceUses)
        (items : ItemsValidCore (QueryValid profile catalog params) profile params visible scope select.items output selectUses)
        (inputs : ItemsInputValidCore (QueryValid profile catalog params) profile params visible scope select.items pending selectUses)
        (targets : output ≠ [] ∨ (select.distinct = false ∧ (select.distinctOn = [] ∨ select.items ≠ [])))
        (distinctComparable : DistinctAllowed select.distinct output)
        (distinctCollations : DistinctCollations select.distinct pending)
        (predicate : PredicateValidCore (QueryValid profile catalog params) profile params visible scope select.whereClause whereUses)
        (orders : OrdersValidCore (QueryValid profile catalog params) profile params visible scope select.items output select.distinct orderBy orderUses)
        (orderCollations : OrdersCollationValidCore (QueryValid profile catalog params) profile params visible scope pending orderBy)
        (limitValid : PaginationValidCore (QueryValid profile catalog params) profile params visible limit limitUses)
        (offsetValid : PaginationValidCore (QueryValid profile catalog params) profile params visible offset offsetUses)
        (lockingValid : LockingValid scope select.distinct locking)
        (noGrouping : select.groupBy = []) (noHaving : select.having = none)
        (distinctOn : DistinctOnValid select.distinct locking pending orderBy select.distinctOn) :
        QueryValid profile catalog params env
          ⟨.select select, ctes, false, orderBy, limit, offset, locking, offsetFirst⟩ output
          (cteUses ++ if offsetFirst then selectUses ++ sourceUses ++ whereUses ++ orderUses ++ offsetUses ++ limitUses
           else selectUses ++ sourceUses ++ whereUses ++ orderUses ++ limitUses ++ offsetUses)
    | values (names : CTENamesValid ctes)
        (definitions : CTEsValid profile catalog params env ctes visible cteUses)
        (shape : valuesShape rows = true)
        (cellsValid : ValuesRowsValidCore (QueryValid profile catalog params) profile params visible rows cells rowUses)
        (columns : ValuesColumnsValid 0 (valuesTranspose cells) output)
        (nonempty : output ≠ [])
        (orders : SetOrdersValid output orderBy)
        (limitValid : PaginationValidCore (QueryValid profile catalog params) profile params visible limit limitUses)
        (offsetValid : PaginationValidCore (QueryValid profile catalog params) profile params visible offset offsetUses) :
        QueryValid profile catalog params env
          ⟨.values rows, ctes, false, orderBy, limit, offset, [], offsetFirst⟩ output
          (cteUses ++ rowUses ++
            if offsetFirst then offsetUses ++ limitUses else limitUses ++ offsetUses)
    | set (names : CTENamesValid ctes)
        (definitions : CTEsValid profile catalog params env ctes visible cteUses)
        (leftValid : SetOperandValid profile catalog params (CTEEnv.nested visible) left leftInputs leftUses)
        (rightValid : SetOperandValid profile catalog params (CTEEnv.nested visible) right rightInputs rightUses)
        (leftUnlocked : left.locking = []) (rightUnlocked : right.locking = [])
        (columns : SetColumnsValid op all leftInputs rightInputs output)
        (orders : SetOrdersValid output orderBy)
        (limitValid : PaginationValidCore (QueryValid profile catalog params) profile params visible limit limitUses)
        (offsetValid : PaginationValidCore (QueryValid profile catalog params) profile params visible offset offsetUses) :
        QueryValid profile catalog params env
          ⟨.set op all left right, ctes, false, orderBy, limit, offset, [], offsetFirst⟩ output
          (cteUses ++ leftUses ++ rightUses ++
            if offsetFirst then offsetUses ++ limitUses else limitUses ++ offsetUses)

    | recursiveWith (nonemptyDefinitions : query.ctes ≠ [])
        (names : CTENamesValid query.ctes)
        (recursiveFlag : query.recursive = true)
        (definitions : RecursiveCTEsValid profile catalog params
          (recursiveOuterEnv env query.ctes) query.ctes visible cteUses)
        (body : QueryValid profile catalog params visible (withoutWith query) output bodyUses) :
        QueryValid profile catalog params env query output (cteUses ++ bodyUses)

  /-- Contextual set operands have their own projection judgment. The ordinary
  SELECT premises remain independent of checker success; only their pending
  output treatment differs. A nested set has already selected concrete types. -/
  inductive SetOperandValid (profile : Profile) (catalog : Catalog) (params : ParameterEnv) :
      CTEEnv → Advanced.Query → List PendingColumn → List Parameter → Prop where
    | inertWindows (inert : NamedWindow.inert ds = true)
        (child : SetOperandValid profile catalog params env
          ⟨.select s,ctes,recFlag,orders,limit,offset,locks,offsetFirst⟩ columns uses) :
        SetOperandValid profile catalog params env
          ⟨.namedWindows s ds [],ctes,recFlag,orders,limit,offset,locks,offsetFirst⟩ columns uses
    | fetchTies (sorted : q.orderBy ≠ []) (count : q.limit.isSome = true)
        (nonNull : rawNullCount q.limit = false)
        (locks : q.locking.all (fun l => l.waitPolicy != .skipLocked) = true)
        (child : SetOperandValid profile catalog params env q columns uses) :
        SetOperandValid profile catalog params env {body := .fetchWithTies q} columns uses
    | basic {select : Advanced.Select}
        (names : CTENamesValid ctes)
        (definitions : CTEsValid profile catalog params env ctes visible cteUses)
        (source : SourceValid profile catalog params visible select.source scope sourceUses)
        (items : ItemsValidCore (QueryValid profile catalog params) profile params visible scope select.items output selectUses)
        (inputs : ItemsInputValidCore (QueryValid profile catalog params) profile params visible scope select.items pending selectUses)
        (targets : output ≠ [] ∨ (select.distinct = false ∧ (select.distinctOn = [] ∨ select.items ≠ [])))
        (distinctComparable : DistinctAllowed select.distinct output)
        (distinctCollations : DistinctCollations select.distinct pending)
        (predicate : PredicateValidCore (QueryValid profile catalog params) profile params visible scope select.whereClause whereUses)
        (orders : OrdersValidCore (QueryValid profile catalog params) profile params visible scope select.items output select.distinct orderBy orderUses)
        (orderCollations : OrdersCollationValidCore (QueryValid profile catalog params) profile params visible scope pending orderBy)
        (limitValid : PaginationValidCore (QueryValid profile catalog params) profile params visible limit limitUses)
        (offsetValid : PaginationValidCore (QueryValid profile catalog params) profile params visible offset offsetUses)
        (lockingValid : LockingValid scope select.distinct locking)
        (noGrouping : select.groupBy = []) (noHaving : select.having = none)
        (distinctOn : DistinctOnValid select.distinct locking pending orderBy select.distinctOn) :
        SetOperandValid profile catalog params env
          ⟨.select select, ctes, false, orderBy, limit, offset, locking, offsetFirst⟩
          (resolveLeafInputs profile select.distinct orderBy pending)
          (cteUses ++ if offsetFirst then selectUses ++ sourceUses ++ whereUses ++ orderUses ++ offsetUses ++ limitUses
           else selectUses ++ sourceUses ++ whereUses ++ orderUses ++ limitUses ++ offsetUses)
    | values (complete : QueryValid profile catalog params env
        ⟨.values rows, ctes, recursive, orderBy, limit, offset, locking, offsetFirst⟩ output uses) :
        SetOperandValid profile catalog params env
          ⟨.values rows, ctes, recursive, orderBy, limit, offset, locking, offsetFirst⟩
          (knownColumns output) uses
    | set (complete : QueryValid profile catalog params env
        ⟨.set op all left right, ctes, recursive, orderBy, limit, offset, locking, offsetFirst⟩ output uses) :
        SetOperandValid profile catalog params env
          ⟨.set op all left right, ctes, recursive, orderBy, limit, offset, locking, offsetFirst⟩
          (knownColumns output) uses
    | recursiveWith (nonemptyDefinitions : query.ctes ≠ [])
        (names : CTENamesValid query.ctes)
        (recursiveFlag : query.recursive = true)
        (definitions : RecursiveCTEsValid profile catalog params
          (recursiveOuterEnv env query.ctes) query.ctes visible cteUses)
        (body : SetOperandValid profile catalog params visible (withoutWith query) output bodyUses) :
        SetOperandValid profile catalog params env query output (cteUses ++ bodyUses)

  /-- Definitions are analyzed in order. A name becomes visible only after its
  own query is certified, allowing inherited/base lookup in its defining body.
  References reuse output metadata and never duplicate definition occurrences. -/
  inductive CTEsValid (profile : Profile) (catalog : Catalog) (params : ParameterEnv) :
      CTEEnv → List Advanced.CTE → CTEEnv → List Parameter → Prop where
    | nil : CTEsValid profile catalog params env [] env []
    | cons (ordinary : head.options.traversal = false)
        (body : QueryValid profile catalog params (CTEEnv.nested env) head.query output uses)
        (aliases : ColumnAliasesValid head.columns output)
        (tail : CTEsValid profile catalog params
          (⟨head.name, renameOutput head.columns output, .ordinary⟩ :: env) remaining visible restUses) :
        CTEsValid profile catalog params env (head :: remaining) visible (uses ++ restUses)

  /-- The recursive binding is established from the complete anchor row, while
  UNION coercion still sees the original pending anchor inputs. Equality of the
  final concrete bases includes every typmod; nullability is conservatively
  widened on the self binding and every externally exposed recursive column. -/
  inductive RecursiveCTEValid (profile : Profile) (catalog : Catalog) (params : ParameterEnv) :
      CTEEnv → Advanced.CTE → List OutputColumn → List Parameter → Prop where
    | union (names : CTENamesValid ctes)
        (notShadowed : ∀ cte ∈ ctes, cte.name ≠ name)
        (prefixFree : (recursiveCTEReferences name false false ctes).count = 0)
        (definitions : CTEsValid profile catalog params env ctes visible prefixUses)
        (anchorFree : (recursiveReferences name false false left).count = 0)
        (stepReference : recursiveReferences name false true right = ⟨1, true⟩)
        (anchor : QueryValid profile catalog params (CTEEnv.nested visible) left anchorOutput leftUses)
        (anchorInputs : SetOperandValid profile catalog params (CTEEnv.nested visible) left leftInputs leftUses)
        (aliases : ColumnAliasesValid columns anchorOutput)
        (step : SetOperandValid profile catalog params
          (recursiveStepBinding name (recursiveOutput (renameOutput columns anchorOutput)) opts :: (CTEEnv.nested visible)) right rightInputs rightUses)
        (leftUnlocked : left.locking = []) (rightUnlocked : right.locking = [])
        (merged : SetColumnsValid .union all leftInputs rightInputs mergedOutput)
        (sameTypes : mergedOutput.map (fun column => column.type.base) = anchorOutput.map (fun column => column.type.base))
        (collation : mergedOutput.map OutputColumn.collation = anchorOutput.map OutputColumn.collation)
        (operands : traversalOperands opts name left right = true)
        (generated : traversalColumns opts (recursiveOutput (renameOutput columns anchorOutput)) = .ok output) :
        RecursiveCTEValid profile catalog params env
          ⟨name, ⟨.set .union all left right, ctes, false, [], none, none, [], offsetFirst⟩, columns, opts⟩
          output (prefixUses ++ leftUses ++ rightUses)

  /-- This increment accepts dependency order already present in the source.
  A forward or mutual dependency is explicit missing coverage, never a lookup
  against an inherited binding or physical table of the same name. -/
  inductive RecursiveCTEsValid (profile : Profile) (catalog : Catalog) (params : ParameterEnv) :
      CTEEnv → List Advanced.CTE → CTEEnv → List Parameter → Prop where
    | nil : RecursiveCTEsValid profile catalog params env [] env []
    | ordinary (ordinary : head.options.traversal = false)
        (forwardFree : NoForwardCTEReferences remaining head.query)
        (noSelf : (recursiveReferences head.name false true head.query).count = 0)
        (body : QueryValid profile catalog params (CTEEnv.nested env) head.query output uses)
        (aliases : ColumnAliasesValid head.columns output)
        (tail : RecursiveCTEsValid profile catalog params
          (⟨head.name, renameOutput head.columns output, .ordinary⟩ :: env) remaining visible restUses) :
        RecursiveCTEsValid profile catalog params env (head :: remaining) visible (uses ++ restUses)
    | recursive (forwardFree : NoForwardCTEReferences remaining head.query)
        (body : RecursiveCTEValid profile catalog params env head output uses)
        (tail : RecursiveCTEsValid profile catalog params
          (⟨head.name, output, traversalScope head.options false⟩ :: env) remaining visible restUses) :
        RecursiveCTEsValid profile catalog params env (head :: remaining) visible (uses ++ restUses)
end

/-- The public judgment checks exact metadata and parameter notation once,
over the complete statement's occurrence list including all derived sources. -/
inductive SelectValid (profile : Profile) (catalog : Catalog) (params : ParameterEnv) :
    Advanced.Query → List OutputColumn → Prop where
  | certified (environment : WellFormedEnvironment catalog params)
      (collations : CollationEnvironment profile catalog)
      (supported : SupportedEnvironment catalog params)
      (query : QueryValid profile catalog params [] ast output uses)
      (parameterOrder : ParameterOrder uses) :
      SelectValid profile catalog params ast output

structure Certificate (profile : Profile) (catalog : Catalog) (params : ParameterEnv) (query : Advanced.Query) where
  output : List OutputColumn
  valid : SelectValid profile catalog params query output

def Certificate.outputCatalog (_certificate : Certificate profile catalog params query) : Catalog := catalog

@[simp] theorem Certificate.catalog_unchanged (certificate : Certificate profile catalog params query) :
    certificate.outputCatalog = catalog := rfl

end SQLean.SelectContract
