import SQLean.RenderContract.Profile

/-! Independent representation specification. This module imports neither the
parser nor the renderer nor any catalog/type validator. Its total traversal
describes all fields, required constructor combinations, and lexical domains.
Parameter occurrences follow SQL clause order, including CTE bodies first.
Acceptance does not assert name resolution, typing, or execution safety. -/
namespace SQLean.RenderContract
open Advanced

private def invalid (code message : String) : Except Failure α :=
  .error (.invalid ⟨code, message⟩)

def checkName (name : Name) : Except Failure Unit := do
  if name.isEmpty then invalid "representation.empty-name" "required identifier is empty"
  else if name.contains '\x00' then invalid "representation.name-nul" "identifier contains NUL"
  else if name.utf8ByteSize > 63 then
    invalid "representation.name-length" "identifier exceeds the fixed 63 UTF-8 byte limit"
  else pure ()

private def checkOperator (op : ExpressionOperator) : Except Failure Unit := do
  let symbol := op.symbol
  unless !symbol.isEmpty && symbol.utf8ByteSize ≤ 63 && symbol != "=>" &&
      symbol.toList.all (fun c => "~!@#^&|`?+-*/%<>=".contains c) &&
      !symbol.contains "--" && !symbol.contains "/*" && (symbol.length == 1 ||
        (!symbol.endsWith "-" && !symbol.endsWith "+") || symbol.toList.any (fun c => "~!@#^&|`?%".contains c)) &&
      (op.decorated || op.qualifiers.isEmpty) do
    invalid "representation.operator" "Require one PostgreSQL operator symbol and a qualified name only inside OPERATOR(...)"
  op.qualifiers.forM checkName

private def checkNames (names : List Name) : Except Failure Unit :=
  names.forM checkName

private def checkOptionalName (name : Option Name) : Except Failure Unit :=
  match name with | none => pure () | some name => checkName name

private def checkQualifier (qualifier schema : Option Name) : Except Failure Unit := do
  checkOptionalName qualifier
  checkOptionalName schema
  if schema.isSome && qualifier.isNone then
    invalid "representation.schema-qualifier" "schema-qualified references require a relation qualifier"

private def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def exponent (chars : List Char) : Bool :=
  match chars with
  | e :: tail =>
    if e == 'e' || e == 'E' then
      let digits := match tail with
        | sign :: rest => if sign == '+' || sign == '-' then rest else tail
        | [] => []
      !digits.isEmpty && digits.all digit
    else false
  | [] => false

/-- Unsigned decimal/exponent token grammar; pure integers belong to the
structural integer constructor. No signs, whitespace, comments or suffixes. -/
def numericLexeme (raw : String) : Bool :=
  let chars := raw.toList
  let whole := chars.takeWhile digit
  let rest := chars.dropWhile digit
  match rest with
  | '.' :: fraction =>
      let digits := fraction.takeWhile digit
      let suffix := fraction.dropWhile digit
      (!whole.isEmpty || !digits.isEmpty) && (suffix.isEmpty || exponent suffix)
  | _ => !whole.isEmpty && exponent rest

def checkTypeName (typeName : TypeName) (modifiers : List Nat) : Except Failure Unit :=
  match typeName, modifiers with
  | .array element, modifiers => checkTypeName element modifiers
  | .declaredArray element keyword bs, modifiers => do
      unless (if keyword then bs.isEmpty || (bs.length == 1 && bs.all Option.isSome)
              else bs.any Option.isSome) do
        invalid "representation.array-bounds" "invalid written PostgreSQL array bounds"
      checkTypeName element modifiers
  | .negativeScaleNumeric p m, [] =>
      if 0 < p && p ≤ 1000 && 0 < m && m ≤ 1000 then pure ()
      else invalid "representation.type-modifiers" "NUMERIC precision or negative scale exceeds its range"
  | .named .., _ => pure ()
  | _, [] => pure ()
  | .bit, [n] | .varbit, [n] =>
      if 0 < n && n ≤ 83886080 then pure ()
      else invalid "representation.type-modifiers" "bit length must be between 1 and 83886080"
  | .varchar, [n] | .char, [n] =>
      if 0 < n && n ≤ 10485760 then pure ()
      else invalid "representation.type-modifiers" "character length must be between 1 and 10485760"
  | .numeric, [p] =>
      if 0 < p && p ≤ 1000 then pure ()
      else invalid "representation.type-modifiers" "NUMERIC precision must be between 1 and 1000"
  | .numeric, [p, s] =>
      if 0 < p && p ≤ 1000 && s ≤ 1000 then pure ()
      else invalid "representation.type-modifiers" "NUMERIC precision/scale exceeds this profile's range"
  | .time, [p] | .timeTZ, [p] | .timestamp, [p] | .timestampTZ, [p] | .interval, [p] =>
      if p ≤ 6 then pure ()
      else invalid "representation.type-modifiers" "fractional-second precision must be between 0 and 6"
  | .intervalRange fields, [p] =>
      if !fields.allowsPrecision then
        invalid "representation.type-modifiers" "interval precision requires a final SECOND field"
      else if p ≤ 6 then pure ()
      else .error (.unsupported ⟨"coverage.interval-precision",
        "PostgreSQL clamps interval precision above 6; this exact declaration profile preserves only 0 to 6"⟩)
  | _, _ => invalid "representation.type-modifiers" "invalid modifiers for this type"

def checkDataType (type : DataType) : Except Failure Unit :=
  checkTypeName type.name.inStockCatalog type.modifiers

/-- Array suffixes are represented recursively, and count toward the boundary
that guards entry into serialization and reparsing. Scalar casts retain their
existing depth. This is not a runtime array-rank constraint. -/
def arrayTypeDepth : TypeName → Nat
  | .array element => 1 + arrayTypeDepth element
  | .declaredArray element _ bounds => max 1 bounds.length + arrayTypeDepth element
  | _ => 0

structure Footprint where
  parameters : List Parameter := []
  depth : Nat := 1
  deriving Repr, BEq, DecidableEq

private def combine (children : List (Except Failure Footprint)) : Except Failure Footprint := do
  let children ← children.mapM id
  pure {
    parameters := children.flatMap Footprint.parameters
    depth := 1 + children.foldl (fun depth child => max depth child.depth) 0
  }

private def leaf : Except Failure Footprint := pure {}

/-- PostgreSQL-shaped grammar interprets this spelling as an IN subquery.
Inventing a cast or arithmetic wrapper would change the represented tree. -/
private def ambiguousScalarList : List Advanced.Expr → Bool
  | [.scalarQuery _] => true
  | _ => false

/-- Parenthesizing a scalar query does not distinguish this tree from the
PostgreSQL quantified-subquery grammar. A wrapper would change the AST. -/
private def ambiguousQuantifiedRight : Advanced.Expr → Bool
  | .scalarQuery _ => true
  | _ => false

private def inspectWindowKeys (w : RowNumberWindow) : Except Failure Unit := do
  for k in w.partitionBy ++ w.orderBy.map (·.column) do
    checkQualifier k.qualifier k.schema
    checkName k.name

private def checkCycleConstant : CycleConstant → Except Failure Unit
  | .decimal lexeme => unless numericLexeme lexeme do invalid "representation.numeric-token" "Expected a decimal token"
  | .literal (.text value) => unless !value.contains '\x00' do invalid "representation.text-nul" "CYCLE mark contains NUL"
  | .typed type value => do
    checkDataType type
    unless !value.contains '\x00' do invalid "representation.text-nul" "CYCLE mark contains NUL"
  | .bitString hex digits =>
    unless digits.toList.all (fun c => if hex then c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f') else c == '0' || c == '1') do
      invalid "representation.bit-literal" "CYCLE bit string contains an invalid digit"
  | _ => pure ()

private def checkCTEOptions (opts : CTEOptions) : Except Failure Unit := do
  if let some s := opts.search then
    if s.keys.isEmpty then invalid "representation.search" "SEARCH requires at least one key"
    checkNames s.keys
    checkName s.sequenceName
  if let some c := opts.cycle then
    if c.keys.isEmpty then invalid "representation.cycle" "CYCLE requires at least one key"
    checkNames c.keys
    checkName c.mark
    checkName c.path
    if let some (yes,no) := c.values then
      checkCycleConstant yes
      checkCycleConstant no

mutual
  def inspectExpr (expr : Advanced.Expr) : Except Failure Footprint := do
    match expr with
    | .literal (.text value) =>
        if value.contains '\x00' then invalid "representation.text-nul" "text literal contains NUL"
        else leaf
    | .literal _ | .null | .setToDefault | .contextValue _ | .countAll => leaf
    | .rowNumber w =>
        inspectWindowKeys w
        leaf
    | .decimal raw =>
        if numericLexeme raw then leaf
        else invalid "representation.numeric-token" "decimal field is not a decimal/exponent token"
    | .parameter parameter => pure { parameters := [parameter] }
    | .fieldSelect arg n => checkName n; combine [inspectExpr arg]
    | .column qualifier name schema => checkQualifier qualifier schema; checkName name; leaf
    | .binary _ left right | .concat left right | .pattern left right _ | .regex left right _ _
    | .jsonExistence _ left right | .jsonAccess _ left right | .containment left right _ | .overlap left right | .distinctFrom left right _ =>
        combine [inspectExpr left, inspectExpr right]
    | .quantifiedComparison _ _ left right =>
        if ambiguousQuantifiedRight right then
          .error (.unsupported ⟨"coverage.quantified-subquery",
            "a bare scalar-query right operand collides with quantified-subquery syntax"⟩)
        else combine [inspectExpr left, inspectExpr right]
    | .unary _ arg | .aggregate _ arg _ | .isNull arg _ => combine [inspectExpr arg]
    | .extract field arg =>
        if field.contains '\x00' then invalid "representation.extract-field-nul" "EXTRACT field contains NUL"
        else combine [inspectExpr arg]
    | .substring form args =>
        if args.length != form.arity then
          invalid "representation.substring-arity" "SUBSTRING form has the wrong argument count"
        else combine (args.attach.map fun (arg : {v : Advanced.Expr // v ∈ args}) =>
          have : sizeOf arg.val < sizeOf args := List.sizeOf_lt_of_mem arg.property
          inspectExpr arg.val)
    | .pgScalar form args => do
        match form with
        | .operatorCall op _ | .quantifiedOperator op .. => checkOperator op
        | _ => pure ()
        if let .windowed w := form then
          inspectWindowKeys w.window
          unless w.frame.all WindowFrame.legal do
            invalid "representation.window-bounds" "Invalid PostgreSQL window frame endpoints"
        if args.length != form.arity then
          invalid "representation.pg-scalar-arity" "PostgreSQL expression has the wrong number of operands"
        else combine (args.attach.map fun (arg : {v : Advanced.Expr // v ∈ args}) =>
          have : sizeOf arg.val < sizeOf args := List.sizeOf_lt_of_mem arg.property
          inspectExpr arg.val)
    | .cast arg type =>
        checkDataType type
        combine [inspectExpr arg, .ok {depth := arrayTypeDepth type.name}]
    | .collate arg name =>
        if name.isEmpty then
          invalid "representation.collation-name" "collation names require a nonempty component list"
        else
          checkNames name
          combine [inspectExpr arg]
    | .subscript base subscripts =>
        if subscripts.isEmpty then
          invalid "representation.empty-subscripts" "subscripting requires a nonempty bracket group"
        else combine (inspectExpr base :: subscripts.attach.map
          fun (subscript : {s : Subscript // s ∈ subscripts}) =>
            have : sizeOf subscript.val < sizeOf subscripts := List.sizeOf_lt_of_mem subscript.property
            inspectSubscript subscript.val)
    | .array elements | .row elements =>
        combine (elements.attach.map fun (element : {v : Advanced.Expr // v ∈ elements}) =>
          have : sizeOf element.val < sizeOf elements := List.sizeOf_lt_of_mem element.property
          inspectExpr element.val)
    | .call name args =>
        if name.isEmpty || name.length > 3 then
          invalid "representation.function-name" "function names require one to three nonempty components"
        else
          checkNames name
          combine (args.attach.map fun (arg : {v : Advanced.Expr // v ∈ args}) =>
            have : sizeOf arg.val < sizeOf args := List.sizeOf_lt_of_mem arg.property
            inspectExpr arg.val)
    | .namedCall name args =>
        if name.isEmpty || name.length > 3 then
          invalid "representation.function-name" "function names require one to three nonempty components"
        else if !(args.any fun arg => arg.name?.isSome) then
          invalid "representation.named-call" "namedCall requires at least one named argument"
        else
          checkNames name
          combine (args.attach.map fun (arg : {v : CallArgument // v ∈ args}) =>
            have : sizeOf arg.val < sizeOf args := List.sizeOf_lt_of_mem arg.property
            inspectCallArgument arg.val)
    | .coalesce args | .greatest args | .least args =>
        if args.isEmpty then invalid "representation.conditional-args" "conditional expression requires arguments"
        else combine (args.attach.map fun (arg : {v : Advanced.Expr // v ∈ args}) =>
          have : sizeOf arg.val < sizeOf args := List.sizeOf_lt_of_mem arg.property
          inspectExpr arg.val)
    | .nullIf left right => combine [inspectExpr left, inspectExpr right]
    | .caseExpr operand branches otherwise =>
        if branches.isEmpty then invalid "representation.case-branches" "CASE requires at least one WHEN branch"
        else combine (
          (match _h : operand with | none => [] | some arg => [inspectExpr arg]) ++
          branches.attach.flatMap (fun (branch : {b : Advanced.Expr × Advanced.Expr // b ∈ branches}) =>
            have : sizeOf branch.val < sizeOf branches := List.sizeOf_lt_of_mem branch.property
            have : sizeOf branch.val.1 < sizeOf branch.val := by cases branch.val; simp; omega
            have : sizeOf branch.val.2 < sizeOf branch.val := by cases branch.val; simp; omega
            [inspectExpr branch.val.1, inspectExpr branch.val.2]) ++
          (match _h : otherwise with | none => [] | some arg => [inspectExpr arg]))
    | .filteredAggregate aggregate predicate =>
        match _h : aggregate with
        | .countAll | .aggregate .. | .call .. | .namedCall .. | .pgScalar (.withinGroup ..) _
        | .pgScalar (.quantifiedCall ..) _ | .pgScalar (.orderedCall ..) _ | .pgScalar (.jsonAggregate ..) _ =>
          combine [inspectExpr aggregate, inspectExpr predicate]
        | _ => invalid "representation.filter" "FILTER must attach directly to an aggregate"
    | .inList arg values =>
        if values.isEmpty then invalid "representation.in-list" "IN list must be nonempty"
        else if ambiguousScalarList values then
          .error (.unsupported ⟨"coverage.scalar-in-list",
            "a singleton scalar-subquery IN list is syntactically ambiguous with an IN subquery"⟩)
        else combine (inspectExpr arg :: values.attach.map fun (value : {v : Advanced.Expr // v ∈ values}) =>
          have : sizeOf value.val < sizeOf values := List.sizeOf_lt_of_mem value.property
          inspectExpr value.val)
    | .between arg lower upper _ =>
        combine [inspectExpr arg, inspectExpr lower, inspectExpr upper]
    | .quantifiedQuery _ _ arg query => combine [inspectExpr arg, inspectQuery query]
    | .inQuery arg query => combine [inspectExpr arg, inspectQuery query]
    | .exists query | .scalarQuery query | .arrayQuery query => combine [inspectQuery query]
  termination_by sizeOf expr
  decreasing_by all_goals (simp_all <;> omega)

  def inspectCallArgument (arg : CallArgument) : Except Failure Footprint := do
    match arg with
    | .positional value => inspectExpr value
    | .named name value _ =>
        checkName name
        inspectExpr value
  termination_by sizeOf arg
  decreasing_by all_goals (simp_all <;> omega)

  def inspectSubscript (subscript : Advanced.Subscript) : Except Failure Footprint :=
    match subscript with
    | .index expr => combine [inspectExpr expr]
    | .slice lower upper => combine (
        (match _h : lower with | none => [] | some expr => [inspectExpr expr]) ++
        (match _h : upper with | none => [] | some expr => [inspectExpr expr]))
  termination_by sizeOf subscript
  decreasing_by all_goals (simp_all <;> omega)

  def inspectItem (item : Advanced.SelectItem) : Except Failure Footprint := do
    match item with
    | .all qualifier schema => checkQualifier qualifier schema; leaf
    | .expression expr alias => checkOptionalName alias; combine [inspectExpr expr]
  termination_by sizeOf item
  decreasing_by all_goals (simp_all <;> omega)

  def inspectSource (source : From) : Except Failure Footprint := do
    match source with
    | .decorated .. => .error (.unsupported ⟨"coverage.range-modifier","Explicit relation range modifiers require PostgreSQL"⟩)
    | .table name alias columns schema =>
        checkName name
        checkOptionalName schema
        checkOptionalName alias
        checkNames columns
        if alias.isNone && !columns.isEmpty then
          invalid "representation.column-aliases" "table column aliases require a relation alias"
        else leaf
    | .xmlTable spec args alias cols _ =>
      checkOptionalName alias
      checkNames cols
      spec.namespaces.forM checkOptionalName
      spec.columns.forM fun c => do
        checkName c.name
        if let .value _ t _ := c then checkDataType t
      if spec.columns.isEmpty || args.length != spec.arity || (alias.isNone && !cols.isEmpty) then
        invalid "representation.xmltable" "XMLTABLE requires columns and the operands for every clause"
      else combine (args.attach.map fun (arg : {v : Advanced.Expr // v ∈ args}) =>
        have : sizeOf arg.val < sizeOf args := List.sizeOf_lt_of_mem arg.property
        inspectExpr arg.val)
    | .functionTable s calls =>
      checkOptionalName s.alias
      checkNames s.aliases
      if s.descriptors.isEmpty || (s.operands calls).isNone ||
          (!s.rowsFrom && (s.descriptors.length != 1 || !s.descriptors.all List.isEmpty || s.outerDescriptor.isEmpty)) ||
          (!s.aliases.isEmpty && (s.alias.isNone || !s.outerDescriptor.isEmpty)) then
        invalid "representation.function_table" "Inconsistent table-function call, alias or column-definition slots"
      for c in s.outerDescriptor ++ s.descriptors.flatten do
        checkName c.name
        checkDataType c.type.base
        if c.type.arrayKeyword && c.type.bounds.length > 1 then
          invalid "representation.function_table" "ARRAY syntax allows one optional bound"
        if c.collation == some [] then invalid "representation.function_table" "COLLATE requires a name"
        checkNames c.collation.toList.flatten
      combine (calls.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; inspectExpr e.val)
    | .rangeFunction call alias cols _ _ =>
      checkOptionalName alias
      checkNames cols
      if alias.isNone && !cols.isEmpty then invalid "representation.column-aliases" "Function column aliases require a relation alias"
      unless call matches .call .. | .namedCall .. do invalid "representation.range-function" "Expected a function invocation"
      combine [inspectExpr call]
    | .derivedAnonymous query _ => combine [inspectQuery query]
    | .derived query alias columns _ =>
        checkName alias; checkNames columns; combine [inspectQuery query]
    | .join kind left right condition =>
        match kind, condition with
        | .cross, .none | .cross, .comma => pure ()
        | .cross, _ => invalid "representation.cross-join" "CROSS JOIN cannot carry a condition"
        | _, .none | _, .comma => invalid "representation.join-condition" "non-CROSS JOIN needs ON, USING, or NATURAL"
        | _, .using names =>
            if names.isEmpty then invalid "representation.using" "USING columns must be nonempty"
            else checkNames names
        | _, _ => pure ()
        combine [inspectSource left, inspectSource right,
          match condition with | .on expr => inspectExpr expr | _ => leaf]
  termination_by sizeOf source
  decreasing_by all_goals (simp_all <;> omega)

  def inspectSelect (select : Select) : Except Failure Footprint := do
    if select.items.isEmpty && (select.distinct || !select.distinctOn.isEmpty) then
      invalid "representation.select-list" "DISTINCT requires a target list"
    else if select.distinct && !select.distinctOn.isEmpty then
      invalid "representation.distinct" "DISTINCT and DISTINCT ON are mutually exclusive"
    else
      combine (
        (select.distinctOn.attach.map fun (expr : {e : Advanced.Expr // e ∈ select.distinctOn}) =>
          have : sizeOf expr.val < sizeOf select.distinctOn := List.sizeOf_lt_of_mem expr.property
          inspectExpr expr.val) ++
        (select.items.attach.map fun (item : {i : Advanced.SelectItem // i ∈ select.items}) =>
          have : sizeOf item.val < sizeOf select.items := List.sizeOf_lt_of_mem item.property
          inspectItem item.val) ++
        [match _h : select.source with | none => leaf | some source => inspectSource source,
         match _h : select.whereClause with | none => leaf | some expr => inspectExpr expr] ++
        (select.groupBy.attach.map fun (expr : {e : Advanced.Expr // e ∈ select.groupBy}) =>
          have : sizeOf expr.val < sizeOf select.groupBy := List.sizeOf_lt_of_mem expr.property
          inspectExpr expr.val) ++
        [match _h : select.having with | none => leaf | some expr => inspectExpr expr])
  termination_by sizeOf select
  decreasing_by all_goals cases select; simp_all; omega

  def inspectQuery (query : Advanced.Query) : Except Failure Footprint := do
    query.locking.forM fun clause => checkNames clause.targets
    if query.offsetFirst && (query.limit.isNone || query.offset.isNone) then
      invalid "representation.pagination-order" "OFFSET-first layout requires both OFFSET and LIMIT"
    else if query.recursive && query.ctes.isEmpty then
      invalid "representation.recursive" "recursive marker requires at least one CTE"
    else
      combine (
        (query.ctes.attach.map fun (cte : {c : Advanced.CTE // c ∈ query.ctes}) =>
          have : sizeOf cte.val < sizeOf query.ctes := List.sizeOf_lt_of_mem cte.property
          have : sizeOf cte.val.query < sizeOf cte.val := by cases cte.val; simp; omega
          do checkName cte.val.name
             checkNames cte.val.columns
             checkCTEOptions cte.val.options
             inspectQuery cte.val.query) ++
        [match _h : query.body with
         | .namedWindows s ds es => do
             if ds.isEmpty || (ds.map (fun d => d.specification.arity)).sum != es.length then
               invalid "representation.window" "Window expressions must fit the declared clauses"
             else
               for d in ds do
                 checkName d.name
                 checkNames d.specification.inherited.toList
               combine (inspectSelect s :: es.attach.map fun e =>
                 have := List.sizeOf_lt_of_mem e.property
                 inspectExpr e.val)
         | .fetchWithTies q => inspectQuery q
         | .values rows => do
             if rows.isEmpty || rows.any List.isEmpty then
               invalid "representation.values" "VALUES requires positive rows and columns"
             else combine (rows.attach.map fun (row : {r : List Advanced.Expr // r ∈ rows}) =>
               have : sizeOf row.val < sizeOf rows := List.sizeOf_lt_of_mem row.property
               combine (row.val.attach.map fun (expr : {e : Advanced.Expr // e ∈ row.val}) =>
                 have : sizeOf expr.val < sizeOf row.val := List.sizeOf_lt_of_mem expr.property
                 inspectExpr expr.val))
         | .select select => inspectSelect select
         | .set _ _ left right => combine [inspectQuery left, inspectQuery right]] ++
        (query.orderBy.attach.map fun (order : {o : Advanced.OrderBy // o ∈ query.orderBy}) =>
          have : sizeOf order.val < sizeOf query.orderBy := List.sizeOf_lt_of_mem order.property
          have : sizeOf order.val.expr < sizeOf order.val := by cases order.val; simp; omega
          (do if let .usingOperator op := order.val.direction then checkOperator op
              inspectExpr order.val.expr)) ++
        (if query.offsetFirst then
          [match _h : query.offset with | none => leaf | some expr => inspectExpr expr,
           match _h : query.limit with | none => leaf | some expr => inspectExpr expr]
         else
          [match _h : query.limit with | none => leaf | some expr => inspectExpr expr,
           match _h : query.offset with | none => leaf | some expr => inspectExpr expr]))
  termination_by sizeOf query
  decreasing_by all_goals cases query; simp_all; omega
end

/-- Either all positive numbered slots, or exactly the anonymous occurrence
sequence 1..N. This is independent of what the parser or renderer happens to do. -/
def ParameterDiscipline (parameters : List Parameter) : Prop :=
  parameters.all (fun p => match p with | .numbered n => 0 < n | _ => false) = true ∨
  parameters = (List.range parameters.length).map (fun n => .anonymous (n + 1))

instance (parameters : List Parameter) : Decidable (ParameterDiscipline parameters) :=
  inferInstanceAs (Decidable (_ ∨ _))

def UniformStyle (parameters : List Parameter) : Prop :=
  ∀ p ∈ parameters, ∀ q ∈ parameters, parameterStyle p = parameterStyle q

instance (parameters : List Parameter) : Decidable (UniformStyle parameters) :=
  inferInstanceAs (Decidable (∀ p ∈ parameters, ∀ q ∈ parameters, _))

/-- The admissible domain is defined before serialization or reparsing. The
uniformity conjunct makes the binding-transport contract directly available. -/
def Admissible (query : Advanced.Query) : Prop :=
  ∃ footprint, inspectQuery query = .ok footprint ∧
    ParameterDiscipline footprint.parameters ∧ UniformStyle footprint.parameters

end SQLean.RenderContract
