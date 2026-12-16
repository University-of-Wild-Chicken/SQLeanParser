import SQLean.SelectContract.PgScalarSignatures

/-! Independent structural premises for the bounded recursive SELECT profile.
References are syntactic occurrences, including unused WITH definitions; they
are not execution counts. Expression subqueries are scanned in the native forbidden-reference
context, including discarded projections and unused WITH definitions. Collation support below is deliberately sufficient, not a
claim that a concrete scalar type determines an expression's collation. -/
namespace SQLean.SelectContract
open Advanced

def recursiveOutput (columns : List OutputColumn) : List OutputColumn :=
  columns.map fun column => {column with type := {column.type with nullable := true}}

/-- PostgreSQL diagnoses traversal keys after analysis of the recursive step. -/
inductive TraversalError where
  | badName | duplicate | unsupported
  deriving Repr, BEq

/-! CYCLE transforms both AexprConst operands before typing the CTE body.
Explicit inputs are read in lexical order. Unknown strings are converted
only *after* common-type selection. A missing user type cannot be refuted
from the table catalog alone. -/
namespace CycleMark

inductive Problem where
  | outside
  | unknownInput (type : ScalarType) (text : String)
  | invalid (state : String)
  deriving Repr, BEq, DecidableEq

private def admitted (t : ScalarType) : Bool :=
  match t.unmodified with
  | .numeric _ | .int32 | .smallInt | .int64 | .bool | .text | .varchar _ | .char _
  | .real | .doublePrecision | .bit _ | .varbit _ | .date | .interval _ | .uuid
  | .json | .jsonb | .catalogAtom .point | .bytea => true
  | _ => false

/-- The date/time lexer can skip an underscore between an interval
unit and a small unsigned field. Only the input status is at issue. -/
private def intervalWord (raw : String) : Bool := Id.run do
  let [unit,value] := raw.toLower.splitOn "_" | return false
  return ["year","month","day","hour","minute","second"].any (fun key =>
    unit == key || unit == key ++ "s") && !value.isEmpty && value.length ≤ 3 &&
      value.toList.all Char.isDigit

def read (t : ScalarType) (raw : String) : Except Problem Unit := do
  unless !raw.contains '\x00' do throw .outside
  if t == .catalogAtom .point then
    if pointLiteral raw then return ()
    if raw.toList.all (fun ch => ch.isAlpha || ch.isWhitespace) then throw (.invalid "22P02")
    if let [x,y] := raw.splitOn " " then
      if [x,y].all (fun w => !w.isEmpty && w.length ≤ 9 && w.toList.all Char.isDigit) then
        throw (.invalid "22P02")
    throw .outside
  match LiteralInput.classify t raw with
  | .accepted => return ()
  | .refused state => throw (.invalid state)
  | .outside =>
    if t == .interval [] && intervalWord raw then return ()
    if t.unmodified == .numeric [] && raw.length ≤ 80 then
      -- Decimal separators are legal only between digits.
      if (raw.splitOn "_").all (fun part => !part.isEmpty && part.toList.all Char.isDigit) then return ()
    throw (.unknownInput t raw)

private def invalidModifier (t : ScalarType) : Bool :=
  match t with
  | .numeric [n] | .varchar [n] | .char [n] | .bit [n] | .varbit [n] => n ≤ 2147483647
  | .numeric [p,s] | .negativeScaleNumeric p s => p ≤ 2147483647 && s ≤ 2147483647
  | _ => false

def input : CycleConstant → Except Problem ScalarInput
  | .null => .ok (.unknown true)
  | .literal (.text _) => .ok (.unknown false)
  | .literal (.bool _) => .ok (.known ⟨.bool,false⟩)
  | .literal (.int n) =>
    if n.log2 ≤ 430000 then
      .ok (.known ⟨if n ≤ 2147483647 then .int32 else if n ≤ 9223372036854775807 then .int64 else .numeric [],false⟩)
    else .error .outside
  | .decimal raw => do
    unless decimalLexeme raw do throw .outside
    read (.numeric []) raw
    return .known ⟨.numeric [],false⟩
  | .bitString hex digits => do
    unless digits.toList.all (fun c => if hex then c.isDigit || "abcdefABCDEF".contains c
      else c == '0' || c == '1') do throw (.invalid "22P02")
    return .known ⟨.bit [],false⟩
  | .typed name raw => do
    let some ty := concreteType name | throw .outside
    unless admitted ty do throw .outside
    unless decide (DataTypeWellFormed name) do
      if invalidModifier ty then throw (.invalid "22023")
      throw .outside
    read ty raw
    return .known ⟨ty,false⟩

def contextual (target : ScalarType) : CycleConstant → Except Problem Unit
  | .literal (.text raw) => read target.unmodified raw
  | _ => .ok ()

def equalities (t : ScalarType) : Bool :=
  admitted t && t != .json && t != .catalogAtom .point

/-- A failed conversion *within* PostgreSQL's user-defined type
category differs from a category mismatch. BIT and geometric types have
separate categories even though the built-in signature helper groups
their nonnumeric alternatives. -/
def mismatch (left right : ScalarInput) : String :=
  let user := fun (ty : ScalarType) => [ScalarType.bytea,.json,.jsonb,.uuid].contains ty
  if left.base.any user && right.base.any user then "42846" else "42804"

inductive Resolved (a b : CycleConstant) (t : ExactType) : Prop where
  | common {left right : ScalarInput}
      (first : input a = .ok left) (second : input b = .ok right)
      (chosen : conditionalBase [left,right] = some t.base)
      (firstInput : contextual t.base a = .ok ())
      (secondInput : contextual t.base b = .ok ())
      (equality : equalities t.base = true)
      (nulls : t.nullable = (left.nullable || right.nullable)) : Resolved a b t

inductive Blocked (a b : CycleConstant) : Problem → Prop where
  | left (first : input a = .error e) : Blocked a b e
  | right (first : input a = .ok l) (second : input b = .error e) : Blocked a b e
  | categories (first : input a = .ok l) (second : input b = .ok r)
      (failed : conditionalBase [l,r] = none) : Blocked a b (.invalid (mismatch l r))
  | firstInput (first : input a = .ok l) (second : input b = .ok r)
      (chosen : conditionalBase [l,r] = some t) (failed : contextual t a = .error e) : Blocked a b e
  | secondInput (first : input a = .ok l) (second : input b = .ok r)
      (chosen : conditionalBase [l,r] = some t) (ok : contextual t a = .ok ())
      (failed : contextual t b = .error e) : Blocked a b e
  | equality (first : input a = .ok l) (second : input b = .ok r)
      (chosen : conditionalBase [l,r] = some t) (ok : contextual t a = .ok ())
      (other : contextual t b = .ok ()) (missing : equalities t = false) :
      Blocked a b (.invalid "42883")

inductive Resolution (a b : CycleConstant) where
  | typed (type : ExactType) (derivation : Resolved a b type)
  | blocked (reason : Problem) (precedence : Blocked a b reason)

/-- The common base follows the directional CASE rule. The typmod survives
only when the operands have identical modifiers. Both the successful and
the blocked branches carry their ordered premises. -/
def resolve (a b : CycleConstant) : Resolution a b :=
  match ha : input a with
  | .error e => .blocked e (.left ha)
  | .ok l =>
    match hb : input b with
    | .error e => .blocked e (.right ha hb)
    | .ok r =>
      match hc : conditionalBase [l,r] with
      | none => .blocked _ (.categories ha hb hc)
      | some t =>
        match hd : contextual t a with
        | .error e => .blocked e (.firstInput ha hb hc hd)
        | .ok () =>
          match he : contextual t b with
          | .error e => .blocked e (.secondInput ha hb hc hd he)
          | .ok () =>
            match hf : equalities t with
            | false => .blocked _ (.equality ha hb hc hd he hf)
            | true => .typed ⟨t,l.nullable || r.nullable⟩ (.common ha hb hc hd he hf rfl)

def select (a b : CycleConstant) : Except Problem ExactType :=
  match resolve a b with
  | .typed type _ => .ok type
  | .blocked e _ => .error e

theorem select_sound {a b : CycleConstant} {t : ExactType} (h : select a b = .ok t) :
    Resolved a b t := by
  cases h₁ : resolve a b with
  | typed ty proof =>
    have eq : ty = t := by simpa [select,h₁] using h
    exact eq ▸ proof
  | blocked _ _ => simp [select,h₁] at h

theorem block_sound {a b : CycleConstant} {e : Problem} (h : select a b = .error e) :
    Blocked a b e := by
  cases h₁ : resolve a b with
  | typed _ _ => simp [select,h₁] at h
  | blocked reason proof =>
    have eq : reason = e := by simpa [select,h₁] using h
    exact eq ▸ proof

end CycleMark

private def markType : Option (CycleConstant × CycleConstant) → Option ExactType
  | none => some ⟨.bool,false⟩
  | some (a,b) => (CycleMark.select a b).toOption

def cycleMarksKnown (opts : CTEOptions) := opts.cycle.all (fun c => (markType c.values).isSome)

/-- The mark-type premise used by the recursive step and generated
output supplies a concrete derivation for every explicit mark pair. -/
theorem cycleMarksKnown_resolved {opts : CTEOptions} {c : CTECycle} {a b : CycleConstant}
    (present : opts.cycle = some c) (marks : c.values = some (a,b))
    (ok : cycleMarksKnown opts = true) : ∃ t, CycleMark.Resolved a b t := by
  cases h : CycleMark.select a b with
  | ok t => exact ⟨t,CycleMark.select_sound h⟩
  | error _ => simp [cycleMarksKnown,present,marks,markType,h,Except.toOption] at ok

private def traversalKeys (output : List OutputColumn) (keys : List Name) : Except TraversalError Unit := do
  if keys.isEmpty then throw .badName
  let mut seen := []
  for key in keys do
    match output.filter (·.name == key) with
    | [] => throw .badName
    | [_] => if seen.contains key then throw .duplicate
    | _ => throw .unsupported
    seen := key :: seen

def traversalExtras (options : CTEOptions) : List OutputColumn := Id.run do
  let record := ScalarType.catalogAtom .anonymousRecord
  let mut cols := []
  if let some s := options.search then
    cols := [⟨s.sequenceName, ⟨if s.depthFirst then record.asArray else record, false⟩, none⟩]
  if let some c := options.cycle then
    if let some t := markType c.values then
      cols := cols ++ [⟨c.mark,t,t.base.defaultCollation⟩,⟨c.path,⟨record.asArray,false⟩,none⟩]
  return cols

def traversalScope (opts : CTEOptions) (nested : Bool) : TraversalScope :=
  if opts.traversal then .generated (traversalExtras opts).length nested else .ordinary

def recursiveStepBinding (name : Name) (ordinary : List OutputColumn) (opts : CTEOptions) : CTEBinding :=
  ⟨name,ordinary ++ traversalExtras opts,traversalScope opts true⟩

def traversalColumns (options : CTEOptions) (output : List OutputColumn) : Except TraversalError (List OutputColumn) := do
  unless options.traversal do return output
  unless cycleMarksKnown options do throw .unsupported
  if let some s := options.search then
    traversalKeys output s.keys
    if output.any (·.name == s.sequenceName) then throw .badName
  if let some c := options.cycle then
    traversalKeys output c.keys
    if c.mark == c.path || output.any (fun col => col.name == c.mark || col.name == c.path) ||
       options.search.any (fun s => s.sequenceName == c.mark || s.sequenceName == c.path) then throw .badName
  return output ++ traversalExtras options

/-- A recursive SEARCH/CYCLE operand that is itself a set operation can be
flattened or retained as a subquery by PostgreSQL. The direct SELECT/VALUES
operands have a single RangeTblRef on both sides of the top-level UNION. -/
def traversalLeaf (q : Advanced.Query) := match q.body with
  | .select _ | .values _ => true
  | _ => false

def traversalRange (name : Name) : Advanced.From → Bool
  | .table n _ _ schema => schema.isNone && n == name
  | .join _ a b _ => traversalRange name a || traversalRange name b
  | _ => false

def traversalRangeNamed (name : Name) (q : Advanced.Query) := match q.body with
  | .select s => s.source.any (traversalRange name)
  | _ => false

def traversalShape (opts : CTEOptions) (name : Name) (left right : Advanced.Query) :=
  !opts.traversal || (traversalLeaf left && traversalLeaf right && traversalRangeNamed name right)

/-- SEARCH/CYCLE rewriting requires the recursive binding in the right
SELECT's own range table. A local WITH item of the same name shadows that
binding in the SELECT, even if its definition reads the recursive binding. -/
def traversalOperands (opts : CTEOptions) (name : Name) (left right : Advanced.Query) :=
  traversalShape opts name left right && (!opts.traversal || !(right.ctes.map Advanced.CTE.name).contains name)

/-- Local RECURSIVE names hide inherited bindings before any definition is
analyzed. Forward dependencies are a separate explicit coverage boundary. -/
def recursiveOuterEnv (env : CTEEnv) (ctes : List Advanced.CTE) : CTEEnv :=
  env.filter fun binding => !(ctes.map Advanced.CTE.name).contains binding.name

structure RecursiveReferences where
  count : Nat := 0
  permitted : Bool := true
  deriving Repr, BEq, DecidableEq, Inhabited

def RecursiveReferences.append (left right : RecursiveReferences) : RecursiveReferences :=
  ⟨left.count + right.count, left.permitted && right.permitted⟩

mutual
  def recursiveReferences (target : Name) (hidden allowed : Bool) (query : Advanced.Query) : RecursiveReferences :=
    let localHidden := hidden || (query.ctes.map Advanced.CTE.name).contains target
    let definitions := recursiveCTEReferences target (if query.recursive then localHidden else hidden) allowed query.ctes
    let body := match _bodyEq : query.body with
      | .namedWindows s _ es => (recursiveSelectReferences target localHidden false s).append (recursiveExprsReferences target localHidden es)
      | .fetchWithTies q => recursiveReferences target localHidden false q
      | .values rows => (rows.attach.map fun (row : {r : List Advanced.Expr // r ∈ rows}) =>
          have : sizeOf row.val < sizeOf rows := List.sizeOf_lt_of_mem row.property
          recursiveExprsReferences target localHidden row.val).foldl RecursiveReferences.append ⟨0, true⟩
      | .select select => recursiveSelectReferences target localHidden allowed select
      | .set op all left right =>
        let leftAllowed := allowed && !(op == .except && all) && !(op == .intersect && all)
        let rightAllowed := allowed && !(op == .except) && !(op == .intersect && all)
        (recursiveReferences target localHidden leftAllowed left).append
          (recursiveReferences target localHidden rightAllowed right)
    definitions.append body |>.append (recursiveOrderReferences target localHidden query.orderBy) |>.append
      (recursiveOptionalExprReferences target localHidden query.limit) |>.append
      (recursiveOptionalExprReferences target localHidden query.offset)
  termination_by sizeOf query
  decreasing_by all_goals (cases query <;> (try cases select) <;> simp_all <;> omega)

  def recursiveSelectReferences (target : Name) (hidden allowed : Bool) (select : Advanced.Select) : RecursiveReferences :=
    let source := match _sourceEq : select.source with
      | none => (⟨0, true⟩ : RecursiveReferences)
      | some source => recursiveSourceReferences target hidden allowed source
    source.append (recursiveItemReferences target hidden select.items) |>.append
      (recursiveOptionalExprReferences target hidden select.whereClause) |>.append
      (recursiveExprsReferences target hidden select.groupBy) |>.append
      (recursiveOptionalExprReferences target hidden select.having) |>.append
      (recursiveExprsReferences target hidden select.distinctOn)
  termination_by sizeOf select
  decreasing_by all_goals (cases select <;> simp_all <;> omega)

  def recursiveSourceReferences (target : Name) (hidden allowed : Bool) (source : Advanced.From) : RecursiveReferences :=
    match source with
    | .decorated base _ es => (recursiveSourceReferences target hidden allowed base).append (recursiveExprsReferences target hidden es)
    | .table name _ _ schema =>
      if !hidden && schema.isNone && name == target then ⟨1, allowed⟩ else ⟨0, true⟩
    | .xmlTable _ args .. => recursiveExprsReferences target hidden args
    | .functionTable _ calls => recursiveExprsReferences target hidden calls
    | .rangeFunction call .. => recursiveExprReferences target hidden call
    | .derivedAnonymous query _ => recursiveReferences target hidden allowed query
    | .derived query _ _ _ => recursiveReferences target hidden allowed query
    | .join kind left right condition =>
      (recursiveSourceReferences target hidden (allowed && !(kind == .right || kind == .full)) left).append
        (recursiveSourceReferences target hidden (allowed && !(kind == .left || kind == .full)) right) |>.append
        (match condition with | .on expr => recursiveExprReferences target hidden expr | _ => ⟨0, true⟩)
  termination_by sizeOf source
  decreasing_by all_goals (simp_all <;> omega)

  def recursiveCTEReferences (target : Name) (hidden allowed : Bool) (ctes : List Advanced.CTE) : RecursiveReferences :=
    match ctes with
    | [] => ⟨0, true⟩
    | head :: tail =>
      (recursiveReferences target hidden allowed head.query).append
        (recursiveCTEReferences target (hidden || head.name == target) allowed tail)
  termination_by sizeOf ctes
  decreasing_by all_goals (cases head <;> simp_all <;> omega)

  /-- Raw SubLink subselects forbid recursive self references. Their IN test
  expressions retain ordinary traversal, and nested WITH scopes still shadow. -/
  def recursiveExprReferences (target : Name) (hidden : Bool) (expr : Advanced.Expr) : RecursiveReferences :=
    match expr with
    | .literal _ | .null | .setToDefault | .decimal _ | .parameter _ | .column .. | .contextValue _ | .rowNumber _ | .countAll => ⟨0, true⟩
    | .exists child | .scalarQuery child | .arrayQuery child => recursiveReferences target hidden false child
    | .inQuery arg child | .quantifiedQuery _ _ arg child => (recursiveExprReferences target hidden arg).append (recursiveReferences target hidden false child)
    | .cast arg _ | .collate arg _ | .unary _ arg | .aggregate _ arg _ | .fieldSelect arg _ | .isNull arg _ | .extract _ arg =>
      recursiveExprReferences target hidden arg
    | .binary _ left right | .concat left right | .distinctFrom left right _
    | .pattern left right _ | .regex left right _ _ | .jsonAccess _ left right
    | .jsonExistence _ left right | .containment left right _ | .overlap left right
    | .quantifiedComparison _ _ left right | .nullIf left right | .filteredAggregate left right =>
      (recursiveExprReferences target hidden left).append (recursiveExprReferences target hidden right)
    | .array args | .row args | .pgScalar _ args | .substring _ args | .coalesce args | .greatest args | .least args | .call _ args =>
      recursiveExprsReferences target hidden args
    | .namedCall _ args => recursiveArgumentReferences target hidden args
    | .subscript base indices =>
      (recursiveExprReferences target hidden base).append (recursiveSubscriptReferences target hidden indices)
    | .caseExpr operand branches otherwise =>
      (recursiveOptionalExprReferences target hidden operand).append
        (recursiveBranchReferences target hidden branches) |>.append
        (recursiveOptionalExprReferences target hidden otherwise)
    | .inList arg values => (recursiveExprReferences target hidden arg).append (recursiveExprsReferences target hidden values)
    | .between arg lower upper _ => (recursiveExprReferences target hidden arg).append
        (recursiveExprReferences target hidden lower) |>.append (recursiveExprReferences target hidden upper)
  termination_by sizeOf expr
  decreasing_by all_goals (simp_all <;> omega)

  def recursiveExprsReferences (target : Name) (hidden : Bool) (exprs : List Advanced.Expr) : RecursiveReferences :=
    match exprs with
    | [] => ⟨0, true⟩
    | head :: tail => (recursiveExprReferences target hidden head).append (recursiveExprsReferences target hidden tail)
  termination_by sizeOf exprs
  decreasing_by all_goals (simp_all <;> omega)

  def recursiveOptionalExprReferences (target : Name) (hidden : Bool) (expr : Option Advanced.Expr) : RecursiveReferences :=
    match expr with
    | none => ⟨0, true⟩
    | some expr => recursiveExprReferences target hidden expr
  termination_by sizeOf expr
  decreasing_by all_goals (simp_all <;> omega)

  def recursiveArgumentReferences (target : Name) (hidden : Bool) (args : List CallArgument) : RecursiveReferences :=
    match args with
    | [] => ⟨0, true⟩
    | .positional value :: tail | .named _ value _ :: tail =>
      (recursiveExprReferences target hidden value).append (recursiveArgumentReferences target hidden tail)
  termination_by sizeOf args
  decreasing_by all_goals (simp_all <;> omega)

  def recursiveSubscriptReferences (target : Name) (hidden : Bool) (indices : List Subscript) : RecursiveReferences :=
    match indices with
    | [] => ⟨0, true⟩
    | .index value :: tail => (recursiveExprReferences target hidden value).append (recursiveSubscriptReferences target hidden tail)
    | .slice lower upper :: tail =>
      (recursiveOptionalExprReferences target hidden lower).append
        (recursiveOptionalExprReferences target hidden upper) |>.append (recursiveSubscriptReferences target hidden tail)
  termination_by sizeOf indices
  decreasing_by all_goals (simp_all <;> omega)

  def recursiveBranchReferences (target : Name) (hidden : Bool) (branches : List (Advanced.Expr × Advanced.Expr)) : RecursiveReferences :=
    match branches with
    | [] => ⟨0, true⟩
    | (condition, value) :: tail => (recursiveExprReferences target hidden condition).append
        (recursiveExprReferences target hidden value) |>.append (recursiveBranchReferences target hidden tail)
  termination_by sizeOf branches
  decreasing_by all_goals (simp_all <;> omega)

  def recursiveItemReferences (target : Name) (hidden : Bool) (items : List Advanced.SelectItem) : RecursiveReferences :=
    match items with
    | [] => ⟨0, true⟩
    | .all .. :: tail => recursiveItemReferences target hidden tail
    | .expression expr _ :: tail => (recursiveExprReferences target hidden expr).append (recursiveItemReferences target hidden tail)
  termination_by sizeOf items
  decreasing_by all_goals (simp_all <;> omega)

  def recursiveOrderReferences (target : Name) (hidden : Bool) (items : List Advanced.OrderBy) : RecursiveReferences :=
    match items with
    | [] => ⟨0, true⟩
    | head :: tail => (recursiveExprReferences target hidden head.expr).append (recursiveOrderReferences target hidden tail)
  termination_by sizeOf items
  decreasing_by all_goals (cases head <;> simp_all <;> omega)
end

def NoForwardCTEReferences (remaining : List Advanced.CTE) (query : Advanced.Query) : Prop :=
  ∀ later ∈ remaining, (recursiveReferences later.name false true query).count = 0

instance (remaining : List Advanced.CTE) (query : Advanced.Query) : Decidable (NoForwardCTEReferences remaining query) :=
  inferInstanceAs (Decidable (∀ later ∈ remaining, _))

/-- These builtins can introduce native C collation even when a later cast or
operator returns TEXT. Unknown routines are already outside ExprValid. -/
def defaultCollationFunction (name : List Name) : Bool :=
  match builtinName name with
  | some name => !["current_schema", "current_database", "current_schemas", "current_user", "session_user"].contains name
  | none => false

mutual
  def uniformDefaultExpr (expr : Advanced.Expr) : Bool :=
    match expr with
    | .literal _ | .null | .decimal _ | .parameter _ | .column .. => true
    | .setToDefault => false
    | .contextValue value => value == .systemUser
    | .collate .. => false
    | .cast arg target => target.name.scalarBase != .name && uniformDefaultExpr arg
    | .binary _ left right | .concat left right | .distinctFrom left right _
    | .pattern left right _ | .regex left right _ _ | .jsonAccess _ left right
    | .jsonExistence _ left right | .containment left right _ | .overlap left right
    | .quantifiedComparison _ _ left right | .nullIf left right
    | .filteredAggregate left right => uniformDefaultExpr left && uniformDefaultExpr right
    | .unary _ arg | .aggregate _ arg _ | .fieldSelect arg _ | .isNull arg _ | .extract _ arg => uniformDefaultExpr arg
    | .array args | .row args | .pgScalar _ args | .substring _ args | .coalesce args | .greatest args | .least args =>
      uniformDefaultExprs args
    | .call name args => defaultCollationFunction name && uniformDefaultExprs args
    | .namedCall name args => defaultCollationFunction name && uniformDefaultArguments args
    | .subscript base indices => uniformDefaultExpr base && uniformDefaultSubscripts indices
    | .caseExpr operand branches otherwise =>
      (match operand with | none => true | some value => uniformDefaultExpr value) &&
      uniformDefaultBranches branches &&
      (match otherwise with | none => true | some value => uniformDefaultExpr value)
    | .inList arg values => uniformDefaultExpr arg && uniformDefaultExprs values
    | .between arg lower upper _ => uniformDefaultExpr arg && uniformDefaultExpr lower && uniformDefaultExpr upper
    | .rowNumber _ => false
    | .countAll => true
    | .inQuery .. | .quantifiedQuery .. | .exists _ | .scalarQuery _ | .arrayQuery _ => false
  termination_by sizeOf expr
  decreasing_by all_goals (simp_all <;> omega)

  def uniformDefaultExprs (exprs : List Advanced.Expr) : Bool :=
    match exprs with
    | [] => true
    | head :: tail => uniformDefaultExpr head && uniformDefaultExprs tail
  termination_by sizeOf exprs
  decreasing_by all_goals (simp_all <;> omega)

  def uniformDefaultArguments (args : List CallArgument) : Bool :=
    match args with
    | [] => true
    | .positional value :: tail | .named _ value _ :: tail =>
      uniformDefaultExpr value && uniformDefaultArguments tail
  termination_by sizeOf args
  decreasing_by all_goals (simp_all <;> omega)

  def uniformDefaultSubscripts (indices : List Subscript) : Bool :=
    match indices with
    | [] => true
    | .index value :: tail => uniformDefaultExpr value && uniformDefaultSubscripts tail
    | .slice lower upper :: tail =>
      (match lower with | none => true | some value => uniformDefaultExpr value) &&
      (match upper with | none => true | some value => uniformDefaultExpr value) && uniformDefaultSubscripts tail
  termination_by sizeOf indices
  decreasing_by all_goals (simp_all <;> omega)

  def uniformDefaultBranches (branches : List (Advanced.Expr × Advanced.Expr)) : Bool :=
    match branches with
    | [] => true
    | (condition, value) :: tail => uniformDefaultExpr condition && uniformDefaultExpr value && uniformDefaultBranches tail
  termination_by sizeOf branches
  decreasing_by all_goals (simp_all <;> omega)
end

/-- Unresolved external collatable namespaces are never assumed default. Local
WITH results and the recursive binding are safe only because their entire
closed defining expressions are checked by the same structural predicate. -/
def uniformDefaultRelation (catalog : Catalog) (env : CTEEnv) (target : Name)
    (locals : List Name) (name : Name) (schema : Option Name) : Bool :=
  if schema.isNone && (name == target || locals.contains name) then true
  else if schema.isNone && (env.lookup name).isSome then
    (env.lookup name).all fun binding => binding.output.all fun column => !column.type.base.collatable
  else
    (catalog.filter fun table => table.matchesReference name schema).all fun table =>
      table.columns.all fun column => (concreteType column.type).all fun type => !type.collatable

mutual
  def uniformDefaultQuery (catalog : Catalog) (env : CTEEnv) (target : Name)
      (locals : List Name) (query : Advanced.Query) : Bool :=
    let visible := query.ctes.map Advanced.CTE.name ++ locals
    uniformDefaultCTEs catalog env target (if query.recursive then visible else locals) query.ctes &&
    (match _bodyEq : query.body with
      | .namedWindows .. => false
      | .fetchWithTies q => uniformDefaultQuery catalog env target visible q
      | .values rows => (rows.attach.map fun (row : {r : List Advanced.Expr // r ∈ rows}) =>
          have : sizeOf row.val < sizeOf rows := List.sizeOf_lt_of_mem row.property
          uniformDefaultExprs row.val).all id
      | .select select =>
        (select.items.all fun item => match item with | .all .. => true | .expression expr _ => uniformDefaultExpr expr) &&
        (match _sourceEq : select.source with | none => true | some source => uniformDefaultSource catalog env target visible source) &&
        select.whereClause.all uniformDefaultExpr && uniformDefaultExprs select.groupBy &&
        select.having.all uniformDefaultExpr && uniformDefaultExprs select.distinctOn
      | .set _ _ left right => uniformDefaultQuery catalog env target visible left && uniformDefaultQuery catalog env target visible right) &&
    query.orderBy.all (fun order => uniformDefaultExpr order.expr) &&
    query.limit.all uniformDefaultExpr && query.offset.all uniformDefaultExpr
  termination_by sizeOf query
  decreasing_by all_goals (cases query <;> (try cases select) <;> simp_all <;> omega)

  def uniformDefaultSource (catalog : Catalog) (env : CTEEnv) (target : Name)
      (locals : List Name) (source : Advanced.From) : Bool :=
    match source with
    | .decorated .. => false
    | .table name _ _ schema => uniformDefaultRelation catalog env target locals name schema
    | .xmlTable _ args .. => uniformDefaultExprs args
    | .functionTable _ calls => uniformDefaultExprs calls
    | .rangeFunction call .. => uniformDefaultExpr call
    | .derivedAnonymous query _ => uniformDefaultQuery catalog env target locals query
    | .derived query _ _ _ => uniformDefaultQuery catalog env target locals query
    | .join _ left right condition =>
      uniformDefaultSource catalog env target locals left && uniformDefaultSource catalog env target locals right &&
      (match condition with | .on expr => uniformDefaultExpr expr | _ => true)
  termination_by sizeOf source
  decreasing_by all_goals (simp_all <;> omega)

  def uniformDefaultCTEs (catalog : Catalog) (env : CTEEnv) (target : Name)
      (locals : List Name) (ctes : List Advanced.CTE) : Bool :=
    match ctes with
    | [] => true
    | head :: tail => uniformDefaultQuery catalog env target locals head.query &&
      uniformDefaultCTEs catalog env target (head.name :: locals) tail
  termination_by sizeOf ctes
  decreasing_by all_goals (cases head <;> simp_all <;> omega)
end

def RecursiveCollationSafe (catalog : Catalog) (params : ParameterEnv) (env : CTEEnv)
    (name : Name) (query : Advanced.Query) (output : List OutputColumn) : Prop :=
  output.all (fun column => !column.type.base.collatable) = true ∨
  (params.all (fun param => param.type.name.scalarBase != .name) = true ∧
    uniformDefaultQuery catalog env name [] query = true)

instance (catalog : Catalog) (params : ParameterEnv) (env : CTEEnv)
    (name : Name) (query : Advanced.Query) (output : List OutputColumn) :
    Decidable (RecursiveCollationSafe catalog params env name query output) :=
  inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))

end SQLean.SelectContract
