import SQLean.MaterializationContract.Checker
import SQLean.ExplainContract
import SQLean.PostgresGrammar
import SQLean.AdvancedParser
import SQLean.ForeignTableContract.Checker
import SQLean.ExtensionContract.Checker
import SQLean.CallableDefinitionContract.Checker
import SQLean.IndexContract.Checker
import SQLean.ViewDefinitionContract.Checker
import SQLean.DDLContract.Checker
import SQLean.TruncateContract.Checker
import SQLean.QueryMaterialization.Checker
import SQLean.SessionGucContract.Checker
import SQLean.CatalogObjectContract.Checker
import SQLean.PLpgSQL.Spec
import SQLean.WindowContract.Checker
import SQLean.CallContract.Resolve
import SQLean.WithContract.Checker
import SQLean.CTERowsContract.Checker

namespace SQLean.PLpgSQL
open Advanced SelectContract

private def requireProof (p : Prop) [Decidable p] (failure : Failure) : Except Failure (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error failure

private def bindingFailure : BindIssue → Failure
  | .ambiguous => invalid "postgresql.42702" "Column reference matches both a PL/pgSQL variable and a SQL column or relation"
  | .missingField => invalid "postgresql.42703" "Record has no field with this name"
  | .missingParameter => invalid "postgresql.42P02" "Undefined PL/pgSQL positional parameter"
  | .unsupported => unsupported "plpgsql_query_expression" "Embedded SQL needs additional PL/pgSQL binding rules"

/-- Transform the leftmost ordinary FROM item before the remaining join
sources and the target list. Do not infer absence of a system relation,
a CTE or an implicitly qualified temporary object from a table catalog. -/
private def firstTable? : Advanced.From → Option Advanced.From
  | .join _ left _ _ => firstTable? left
  | t@(.table name _ _ schema) =>
    if (schema.isNone || schema == some "public") && !needsSystemSource t && localNameValid name then some t else none
  | _ => none

private def checkLeadingTable (fuel : Nat) (profile : Profile) (ctx : Context) (source : Option Advanced.From) :
    Except Failure Unit := do
  let some t := source.bind firstTable? | return
  if let .error (.invalid d) := checkSource fuel profile ctx.readCatalog [] [] (some t) then
    if d.code == "relation_binding" then throw (.invalid d)

private def scopeGap := unsupported "plpgsql_cte_binding" "A nested SQL scope needs additional PL binding rules"

/-- The general binder traverses an expression before SQL analysis. For
a lexical collision in the new nested scopes, independently type a completed
left operand before reporting an ambiguity to its right. Do not claim an
error order for expressions with a different transformation order. -/
private def checkBindingPrefix (profile : Profile) (ctx : Context) (locals : Locals) (env : CTEEnv)
    (scope : Scope) : Nat → Advanced.Expr → Except Failure Unit
  | 0, _ => throw exhausted
  | fuel+1, e => do
    match boundScopedTerm ctx locals scope e with
    | .ok sql =>
      let params := queryParams ctx locals
      let _ ← checkCompleteExprCore (QueryValid profile ctx.readCatalog params) env
        (checkExpressionSubquery (fuel+1) profile ctx.readCatalog params env)
        (fuel+1) profile params scope sql
    | .error .ambiguous =>
      match e with
      | .column .. => throw (bindingFailure .ambiguous)
      | .binary _ l r | .concat l r =>
        checkBindingPrefix profile ctx locals env scope fuel l
        checkBindingPrefix profile ctx locals env scope fuel r
      | .unary _ inner | .isNull inner _ | .cast inner _ =>
        checkBindingPrefix profile ctx locals env scope fuel inner
      | _ => throw (bindingFailure .unsupported)
    | .error issue => throw (bindingFailure issue)

private def checkProjectionPrefix (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals)
    (env : CTEEnv) (scope : Scope) (s : Advanced.Select) : Except Failure Unit := do
  for item in s.items do
    match item with
    | .expression e _ => checkBindingPrefix profile ctx locals env scope fuel e
    | .all .. =>
      let _ ← checkReturningIn fuel profile ctx.readCatalog (queryParams ctx locals) env scope [item]
  if let some e := s.whereClause then checkBindingPrefix profile ctx locals env scope fuel e
  throw (bindingFailure .unsupported)

/-- Check child ON clauses before the parent and check namespace collisions
before resolving lexical references inside the current predicate. -/
private def checkScopedJoin (profile : Profile) (ctx : Context) (locals : Locals) (env : CTEEnv) :
    Nat → (tree : Advanced.From) →
    Except Failure {pair : Advanced.From × Scope // ScopedJoin profile ctx locals env tree pair.1 pair.2}
  | 0, _ => throw exhausted
  | fuel+1, .table n a cs ns => do
    let src := Advanced.From.table n a cs ns
    let checked ← checkSource (fuel+1) profile ctx.readCatalog (queryParams ctx locals) env (some src)
    return ⟨(src,checked.scope),.table checked.valid⟩
  | fuel+1, .join kind l r cond => do
    let left ← checkScopedJoin profile ctx locals env fuel l
    let right ← checkScopedJoin profile ctx locals env fuel r
    unless JoinAliasesDistinct left.val.2 right.val.2 do
      throw (invalid "postgresql.42712" "A relation name occurs twice in the same join namespace")
    match binding : bindJoinCondition ctx locals (left.val.2 ++ right.val.2) cond with
    | .error issue =>
      if issue == .ambiguous then
        if let .on e := cond then checkBindingPrefix profile ctx locals env (left.val.2 ++ right.val.2) (fuel+1) e
      throw (bindingFailure issue)
    | .ok bound =>
      let src := Advanced.From.join kind left.val.1 right.val.1 bound
      let checked ← checkSource (fuel+1) profile ctx.readCatalog (queryParams ctx locals) env (some src)
      return ⟨(src,checked.scope),.join left.property right.property binding checked.valid⟩
  | _+1, _ => throw (bindingFailure .unsupported)

private def checkScopedBody (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) (env : CTEEnv)
    (q : Advanced.Query) : Except Failure {cols // ScopedBody profile ctx locals env q cols} := do
  let params := queryParams ctx locals
  match shape : rowSelect? q with
  | none =>
    match binding : boundValues ctx locals q with
    | .error .unsupported => throw scopeGap
    | .error issue => throw (bindingFailure issue)
    | .ok sql =>
      let checked ← checkQueryIn fuel profile ctx.readCatalog params env sql
      return ⟨checked.output,.values binding checked.valid⟩
  | some s =>
    match binding : boundRowSource ctx locals s.source with
    | .ok src =>
      let source ← checkSource fuel profile ctx.readCatalog params env src
      match bound : boundQuery ctx locals source.scope q {s with source := src} with
      | .error issue =>
        if issue == .ambiguous then checkProjectionPrefix fuel profile ctx locals env source.scope s
        throw (bindingFailure issue)
      | .ok sql =>
        let checked ← checkQueryIn fuel profile ctx.readCatalog params env sql
        return ⟨checked.output,.simple shape binding source.valid bound checked.valid⟩
    | .error .unsupported =>
      match from_ : s.source with
      | some (.join k l r c) =>
        let source ← checkScopedJoin profile ctx locals env fuel (.join k l r c)
        match bound : boundQuery ctx locals source.val.2 q {s with source := some source.val.1} with
        | .error issue =>
          if issue == .ambiguous then checkProjectionPrefix fuel profile ctx locals env source.val.2 s
          throw (bindingFailure issue)
        | .ok sql =>
          let checked ← checkQueryIn fuel profile ctx.readCatalog params env sql
          return ⟨checked.output,.joined shape from_ source.property bound checked.valid⟩
      | _ => throw (bindingFailure .unsupported)
    | .error issue => throw (bindingFailure issue)

private def checkScopedBindings (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) (env : CTEEnv) :
    (ctes : List Advanced.CTE) → Except Failure {final // ScopedBindings profile ctx locals env ctes final}
  | [] => pure ⟨env,.nil⟩
  | ⟨n,q,aliases,opts⟩ :: cs => do
    let ⟨ordinary⟩ ← requireProof (opts.traversal = false) scopeGap
    let body ← checkScopedBody fuel profile ctx locals env q
    let ⟨labels⟩ ← requireProof (ColumnAliasesValid aliases body.val)
      (invalid "postgresql.42P10" "WITH column names exceed the available output columns")
    let tail ← checkScopedBindings fuel profile ctx locals (⟨n,renameOutput aliases body.val,.ordinary⟩ :: env) cs
    return ⟨tail.val,.cons ordinary body.property labels tail.property⟩

private def checkScopedRows (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) (q : Advanced.Query) :
    Except Failure {output // RowsValid profile ctx locals q output} := do
  let ⟨exact⟩ ← requireProof (exactSlots ctx locals = true) scopeGap
  let ⟨ordinary⟩ ← requireProof (q.recursive = false) scopeGap
  let ⟨names⟩ ← requireProof (CTENamesValid q.ctes) (invalid "postgresql.42712" "Duplicate WITH query name")
  let env ← checkScopedBindings fuel profile ctx locals [] q.ctes
  let body ← checkScopedBody fuel profile ctx locals env.val (withoutWith q)
  return ⟨body.val,.scoped exact ordinary names env.property body.property⟩

/-- Bind each arm separately but submit one SQL tree for common type,
ordering, collation, pagination and row-lock checks. -/
private def bindCompound (profile : Profile) (ctx : Context) (locals : Locals) :
    Nat → (q : Advanced.Query) → Except Failure {sql // CompoundBinding profile ctx locals q sql}
  | 0, _ => .error exhausted
  | fuel + 1, q => do
    if independent : closedRowQuery ctx locals (fuel+1) q then
      return ⟨q,.closed independent⟩
    unless q.ctes.isEmpty && !q.recursive do throw scopeGap
    let params := queryParams ctx locals
    match shape : q.body with
    | .fetchWithTies child =>
      let nested ← bindCompound profile ctx locals fuel child
      return ⟨_,.ties shape nested.property⟩
    | .set _ _ l r =>
      let left ← bindCompound profile ctx locals fuel l
      let right ← bindCompound profile ctx locals fuel r
      match bound : bindSetTail ctx locals q with
      | .error issue => throw (bindingFailure issue)
      | .ok _ => return ⟨_,.setOp shape left.property right.property bound⟩
    | _ => pure ()
    match nested : derivedInput? q with
    | some (s,child) =>
      let input ← bindCompound profile ctx locals fuel child
      let src := replaceInput s input.val
      let source ← checkSource fuel profile ctx.readCatalog params [] src
      match bound : boundQuery ctx locals source.scope q {s with source := src} with
      | .error issue => throw (bindingFailure issue)
      | .ok sql => return ⟨sql,.derived nested input.property source.valid bound⟩
    | none => pure ()
    match shape : rowSelect? q with
    | none =>
      match bound : boundValues ctx locals q with
      | .error issue => throw (bindingFailure issue)
      | .ok sql => return ⟨sql,.values bound⟩
    | some s =>
      match binding : boundRowSource ctx locals s.source with
      | .error issue => throw (bindingFailure issue)
      | .ok src =>
        let source ← checkSource fuel profile ctx.readCatalog params [] src
        match bound : boundQuery ctx locals source.scope q {s with source := src} with
        | .error issue => throw (bindingFailure issue)
        | .ok sql => return ⟨sql,.simple shape binding source.valid bound⟩

private def checkRows (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) (q : Advanced.Query) :
    Except Failure {output // RowsValid profile ctx locals q output} := do
  if !q.ctes.isEmpty then
    if closed : closedRowQuery ctx locals fuel q then
      let child ← CTERowsContract.check profile ctx.readCatalog [] none q fuel
      return ⟨child.output,.cte closed child⟩
    return ← checkScopedRows fuel profile ctx locals q
  if independent : independentWindows ctx locals fuel q then
    let analysis ← WindowContract.check profile ctx.readCatalog [] q fuel
    return ⟨analysis.output,.windows independent analysis.valid⟩
  let ⟨exact⟩ ← requireProof (exactSlots ctx locals = true)
    (unsupported "plpgsql_query_slots" "Variable type cannot be represented as an exact SQL bind parameter")
  let params := queryParams ctx locals
  if compoundRows q then
    let bound ← bindCompound profile ctx locals fuel q
    let checked ← checkTopLevelQuery fuel profile ctx.readCatalog params bound.val
    return ⟨checked.output,.compound exact bound.property checked.valid⟩
  match shape : rowSelect? q with
  | none =>
    match grouped : projectedGroups? q with
    | none => pure ()
    | some s =>
      unless groupSource ctx locals s do
        throw (unsupported "plpgsql_query_shape" "Grouped JOIN conditions require closed relation references")
      let source ← checkSource fuel profile ctx.readCatalog params [] s.source
      match bound : boundProjectedGroups ctx locals source.scope q s with
      | .error .unsupported =>
        if ordinary : (s.source matches some (.table ..)) = true then
          match analyzed : groupProjection ctx locals source.scope q s with
          | .ok plan =>
            if different : distinctGroupSlots ctx locals source.scope plan = true then
              if let .ok projected := checkTopLevelQuery fuel profile ctx.readCatalog params plan.projection then
                let proof : UnmatchedGroup profile ctx locals q := ⟨s,grouped,ordinary,exact,source.scope,_,
                  source.valid,plan,analyzed,different,projected.output,projected.uses,projected.valid⟩
                throw (.invalid proof.issue)
          | _ => pure ()
        throw (unsupported "plpgsql_query_shape" "The grouped projection needs additional grouping or alias resolution")
      | .error issue => throw (bindingFailure issue)
      | .ok sql =>
        let checked ← checkTopLevelQuery fuel profile ctx.readCatalog params sql
        return ⟨checked.output, .projected grouped exact source.valid bound checked.valid⟩
    unless (q.body matches .values _) do
      if let .select s := q.body then checkLeadingTable fuel profile ctx s.source
      throw (unsupported "plpgsql_query_shape" "Embedded SELECT requires a supported projection over ordinary relations or a recognized function source")
    match binding : boundValues ctx locals q with
    | .error issue => throw (bindingFailure issue)
    | .ok sql =>
      let checked ← checkTopLevelQuery fuel profile ctx.readCatalog params sql
      return ⟨checked.output, .values exact binding checked.valid⟩
  | some s =>
    match sourceBound : boundRowSource ctx locals s.source with
    | .error issue =>
      checkLeadingTable fuel profile ctx s.source
      if s.source matches some (.join ..) then return ← checkScopedRows fuel profile ctx locals q
      throw (bindingFailure issue)
    | .ok from_ =>
      let source ← checkSource fuel profile ctx.readCatalog params [] from_
      match bound : boundQuery ctx locals source.scope q {s with source := from_} with
      | .error issue => throw (bindingFailure issue)
      | .ok sql =>
        if AggregateContract.handles sql then
          let agg ← AggregateContract.analyze profile ctx.readCatalog params fuel sql
          return ⟨agg.output, .grouped shape exact sourceBound source.valid bound agg.proof⟩
        let checked ← checkTopLevelQuery fuel profile ctx.readCatalog params sql
        return ⟨checked.output, .checked shape exact sourceBound source.valid bound checked.valid⟩

private def checkQueryValue (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) (q : Advanced.Query) :
    Except Failure {type // QueryValue profile ctx locals q type} := do
  match form : countComparisonInput? q with
  | some source =>
    let rows ← checkRows fuel profile ctx locals source
    return ⟨_,.countComparison form rows.property⟩
  | none =>
    let rows ← checkRows fuel profile ctx locals q
    match shape : rows.val with
    | [_] => return ⟨_,.single (shape ▸ rows.property)⟩
    | _ => throw (invalid "postgresql.42601" "A PL/pgSQL query expression requires a single column")

private def checkScalarBase (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) (expr : Advanced.Expr) :
    Except Failure {type // ScalarValid profile ctx locals expr type} := do
  if startsWithUnassigned ctx expr then throw (invalid "postgresql.55000" "Cannot read a field of an unassigned RECORD")
  match result : scalarBinding ctx expr locals with
  | .ok sql =>
    have lowered : scalarSQL ctx expr locals = some sql := by simp [scalarSQL, result, Except.toOption]
    let child := checkExpressionSubquery fuel profile [] []
    let value ← checkCompleteExprCore _ [] child fuel profile [] (expressionScope ctx locals) sql
    if empty : value.uses = [] then
      return ⟨value.type, .typed lowered (empty ▸ value.valid) value.collationValid⟩
    else throw (invalid "plpgsql_parameter" "An anonymous block has no routine parameters")
  | .error .missingField => throw (invalid "postgresql.42703" "Cursor record has no field with this name")
  | .error .missingParameter => throw (bindingFailure .missingParameter)
  | .error _ => throw (unsupported "plpgsql_expression" "This expression needs additional PL/pgSQL binding or scalar rules")

/-- A supported array read reaches the dimensionality limit only after
the entire index list transforms. For an assignment the right-hand
expression is transformed before the destination index list. Assignment
coercion of that value is a later, independent operation. -/
inductive DimensionLimit (profile : Profile) (ctx : Context) (locals : Locals)
    (indices : List Advanced.Subscript) : Prop where
  | read (container : ScalarValid profile ctx locals base (some ⟨.array ty,n⟩))
      (bounds : ArrayBounds profile ctx locals (boundExpressions indices))
      (many : 6 < indices.length)
  | write (destination : arrayTarget ctx locals name field = .ok array)
      (source : ScalarValid profile ctx locals e t)
      (bounds : ArrayBounds profile ctx locals (boundExpressions indices))
      (many : 6 < indices.length)

theorem DimensionLimit.excess {profile ctx locals indices}
    (h : DimensionLimit profile ctx locals indices) : 6 < indices.length := by
  cases h with
  | read _ _ many => exact many
  | write _ _ _ many => exact many

private def dimensionError {profile ctx locals indices}
    (_proof : DimensionLimit profile ctx locals indices) : Failure :=
  invalid "postgresql.54000" "Array references permit at most six adjacent dimensions"

private def checkArrayBoundsWith (profile : Profile) (ctx : Context) (locals : Locals) (excess : Bool)
    (checkOne : (e : Advanced.Expr) → Except Failure {t // ScalarValid profile ctx locals e t}) :
    (es : List Advanced.Expr) → Except Failure (PLift (ArrayBounds profile ctx locals es))
  | [] => pure ⟨.nil⟩
  | e :: es => do
    let value ← checkOne e
    let gap := if excess && value.val.any (fun t => t.base == .bool || t.base == .text) then
        invalid "postgresql.42804" "The array index has no assignment cast to integer"
      else unsupported "plpgsql_subscript_bound" "Array subscript assignment needs a supported cast to integer"
    let fits ← requireProof (subscriptBoundSignature (scalarInput e value.val) = true) gap
    let input ← SelectContract.checkLiteralInputs (commonLiteralInputs .int32 [functionStringLiteral e])
    let rest ← checkArrayBoundsWith profile ctx locals excess checkOne es
    return ⟨.cons value.property fits.down input.property rest.down⟩

private def checkInputsWith (p : Profile) (ctx : Context) (locals : Locals)
    (checkOne : (e : Advanced.Expr) → Except Failure {t // ScalarValid p ctx locals e t}) :
    (es : List Advanced.Expr) → Except Failure {ts // CallInputs p ctx locals es ts}
  | [] => pure ⟨[],.nil⟩
  | e :: es => do
    let t ← checkOne e
    let rest ← checkInputsWith p ctx locals checkOne es
    return ⟨_,.cons t.property rest.property⟩

private def checkScalar : (fuel : Nat) → (profile : Profile) → (ctx : Context) → (locals : Locals) →
    (expr : Advanced.Expr) → Except Failure {type // ScalarValid profile ctx locals expr type}
  | 0, _, _, _, _ => throw exhausted
  | fuel + 1, profile, ctx, locals, expr => do
    match form : expr with
    | .scalarQuery ⟨.select ⟨[.expression e none],none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
      let child ← checkScalar fuel profile ctx locals e
      return ⟨some (projectedType child.val), form.symm ▸ .singletonSelect child.property⟩
    | .scalarQuery q =>
      let checked ← checkQueryValue fuel profile ctx locals q
      return ⟨some checked.val,form.symm ▸ ScalarValid.queryValue checked.property⟩
    | .subscript base indices =>
      if many : 6 < indices.length then
        let container ← checkScalar fuel profile ctx locals base
        match shape : container.val with
        | some ⟨.array _,_⟩ =>
          let bounds ← checkArrayBoundsWith profile ctx locals true
            (checkScalar fuel profile ctx locals) (boundExpressions indices)
          throw (dimensionError (.read (shape ▸ container.property) bounds.down many))
        | _ => pure ()
      checkScalarBase (fuel+1) profile ctx locals expr
    | .isNull e _ =>
      match row : ctx.returnedRow? e with
      | some _ => return ⟨_,form.symm ▸ ScalarValid.recordNull row⟩
      | none => checkScalarBase (fuel+1) profile ctx locals expr
    | .exists q =>
      if let .select s := q.body then
        if s.source.any needsSystemSource then throw (unsupported "plpgsql_expression" "EXISTS requires system relation metadata")
      let rows ← checkRows fuel profile ctx locals q
      return ⟨_,form.symm ▸ ScalarValid.existsRows rows.property⟩
    | .cast arg target =>
      match cast : triggerCast? ctx locals arg target with
      | some t => return ⟨some t, form.symm ▸ ScalarValid.triggerCast cast⟩
      | none => checkScalarBase (fuel+1) profile ctx locals expr
    | .call name args =>
      match call : triggerCall? ctx locals name args with
      | some t => return ⟨some t, form.symm ▸ ScalarValid.triggerCall call⟩
      | none => pure ()
      match supplied : ctx.registry with
      | some reg =>
        if (CallContract.functionCall? reg name args).isSome then
          let inputs ← checkInputsWith profile ctx locals (checkScalar fuel profile ctx locals) args
          let ⟨r,binding⟩ ← CallContract.resolveFunction reg name args inputs.val
          match kind : r.result with
          | .scalar declared =>
            match base : RoutineContract.routineType declared with
            | some t => return ⟨some ⟨t.unmodified,true⟩,form.symm ▸ ScalarValid.registered supplied inputs.property binding kind base⟩
            | none => throw (unsupported "function_result" "This result requires a composite or polymorphic descriptor")
          | .procedure => throw (invalid "postgresql.42809" "A procedure requires CALL")
          | _ => throw (unsupported "function_result" "A scalar expression needs a scalar result")
        else if CallContract.hasVisibleFunctionName reg name then
          throw (unsupported "function_binding" "Visible candidates require additional function argument binding rules")
      | none =>
        if fn : builtinName name = some "row_to_json" then
          match operands : args with
          | [e] =>
            match row : ctx.returnedRow? e with
            | some _ => return ⟨_,form.symm ▸ operands.symm ▸ ScalarValid.recordJson supplied fn row⟩
            | none => pure ()
          | _ => pure ()
        if name == ["array_position"] || name == ["pg_catalog","array_position"] ||
            name == ["parse_ident"] || name == ["pg_catalog","parse_ident"] then
          let inputs ← checkInputsWith profile ctx locals (checkScalar fuel profile ctx locals) args
          match h : localBuiltin? name inputs.val with
          | some t => return ⟨some t,form.symm ▸ ScalarValid.localBuiltin supplied inputs.property h⟩
          | none => pure ()
      checkScalarBase (fuel+1) profile ctx locals expr
    | _ => checkScalarBase (fuel+1) profile ctx locals expr

private def callInputs (fuel : Nat) (p : Profile) (ctx : Context) (locals : Locals) :=
  checkInputsWith p ctx locals (checkScalar fuel p ctx locals)

private def checkFormatArguments (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) :
    (args : List Advanced.Expr) → Except Failure (PLift (FormatArguments profile ctx locals args))
  | [] => pure ⟨.nil⟩
  | .row fields :: tail => do
    let width ← requireProof (fields.length ≤ 1664)
      (unsupported "plpgsql_format_row" "The RAISE row exceeds the supported tuple width")
    let typed ← callInputs fuel profile ctx locals fields
    return ⟨.rowConstructor width.down typed.property (← checkFormatArguments fuel profile ctx locals tail).down⟩
  | head :: tail => do
    if record : formatRecord ctx locals head then
      return ⟨.record record (← checkFormatArguments fuel profile ctx locals tail).down⟩
    let typed ← checkScalar fuel profile ctx locals head
    return ⟨.cons typed.property (← checkFormatArguments fuel profile ctx locals tail).down⟩

private def checkRaiseHeader (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals)
    (options : List (PLRaiseOption × Advanced.Expr)) : (form : PLRaiseForm) →
    Except Failure {seen // RaiseHeader profile ctx locals options form seen}
  | .named name => do
    match h : conditionCodes.lookup name with
    | none => throw (invalid "plpgsql_condition" "RAISE requires a known condition name or valid SQLSTATE")
    | some _ =>
      let ⟨free⟩ ← requireProof ((locals.any (·.name == name) || ctx.special name) = false) (invalid "plpgsql_condition" "RAISE requires a known condition name or valid SQLSTATE")
      return ⟨_, .named h free⟩
  | .sqlstate code => do
    let ⟨ok⟩ ← requireProof (validState code = true) (invalid "plpgsql_condition" "RAISE requires a known condition name or valid SQLSTATE")
    return ⟨_, .sqlstate ok⟩
  | .format message args => do
    let ⟨present⟩ ← requireProof (options.isEmpty = false) (invalid "plpgsql_raise_options" "This RAISE form requires USING options")
    let ⟨arity⟩ ← requireProof (formatSlots message.toList = args.length)
      (invalid "plpgsql_raise_format" "RAISE argument count differs from its format string")
    return ⟨_, .format present arity (← checkFormatArguments fuel profile ctx locals args).down⟩
  | .optionsOnly => do
    let ⟨present⟩ ← requireProof (options.isEmpty = false) (invalid "plpgsql_raise_options" "This RAISE form requires USING options")
    return ⟨_, .optionsOnly present⟩

private def checkRaiseOptions (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) :
    (seen : List PLRaiseOption) → (opts : List (PLRaiseOption × Advanced.Expr)) →
      Except Failure (PLift (RaiseOptions profile ctx locals seen opts))
  | _, [] => pure ⟨.nil⟩
  | seen, (key, e) :: rest => do
    let typed ← checkScalar fuel profile ctx locals e
    if key == .errcode && e != .null && (optionCodeText? e).isNone then
      throw (unsupported "plpgsql_raise_dynamic_code" "A computed RAISE ERRCODE needs its value at invocation")
    let ⟨nonnull⟩ ← requireProof (ExprType.nullable typed.val = false)
      (if e == .null then invalid "plpgsql_raise_null" "RAISE USING option is NULL"
       else unsupported "plpgsql_raise_nullable" "A RAISE USING option may be NULL at invocation")
    let ⟨fresh⟩ ← requireProof (seen.contains key = false) (invalid "plpgsql_raise_conflict" ("Repeated RAISE field " ++ key.keyword))
    let ⟨code⟩ ← requireProof (key = .errcode → (optionCode? e).isSome = true)
      (invalid "plpgsql_condition" "RAISE ERRCODE requires a known condition name or valid SQLSTATE")
    let tail ← checkRaiseOptions fuel profile ctx locals (nextRaiseOptions seen key e) rest
    return ⟨.cons typed.property nonnull fresh code tail.down⟩

private def checkValue (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) (target : ExactType)
    (expr : Advanced.Expr) : Except Failure (PLift (ValueFits profile ctx locals target expr)) := do
  let typed ← checkScalar fuel profile ctx locals expr
  if site : ctx.activeTable.isSome = true then
    if stock : ctx.registry = none then
      if text : target.base = .text then
        match src : typed.val with
        | some t =>
          if scalar : [ScalarType.smallInt,.int32,.int64,.catalogAtom .oid,.catalogAtom .regclass].contains t.base = true then
            if nulls : (target.nullable || !t.nullable) = true then
              return ⟨.triggerOutput site stock (src ▸ typed.property) scalar text nulls⟩
        | none => pure ()
  let cast ← requireProof (valueAssignable expr typed.val target.base = true)
    (unsupported "plpgsql_assignment_cast" "The variable assignment needs another PostgreSQL conversion")
  let nulls ← requireProof ((target.nullable || !ExprType.nullable typed.val) = true)
    (if expr == .null then invalid "plpgsql_null" "NULL cannot be assigned to a NOT NULL variable"
     else unsupported "plpgsql_nullable_value" "The expression may be NULL for a NOT NULL variable")
  return ⟨.typed typed.property cast.down nulls.down⟩

private def checkBoundMerge (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) (m : Merge) :
    Except Failure {lowered : SelectContract.ParameterEnv × Merge //
      MergeBinding profile ctx locals m lowered.1 lowered.2} := do
  if proof : closedMerge ctx locals fuel m then return ⟨([], m), .closed proof⟩
  let gap := unsupported "plpgsql_merge_binding" "A MERGE reference may bind a procedural variable"
  let ⟨catalog⟩ ← requireProof (ctx.transitionTables.isEmpty && ctx.readViews.isEmpty) gap
  let ⟨exact⟩ ← requireProof (exactSlots ctx locals = true) gap
  let params := queryParams ctx locals
  let target ← checkSource fuel profile ctx.catalog params [] (some (.table m.table m.alias [] m.schema))
  let ⟨closed⟩ ← requireProof (target.uses = []) gap
  let inner ← checkSource fuel profile ctx.catalog params [] (mergeInnerSource m.source)
  match sourceBound : boundMergeSource ctx locals inner.scope m.source with
  | .error .unsupported => throw gap
  | .error issue => throw (bindingFailure issue)
  | .ok usingSource =>
    let source ← checkSource fuel profile ctx.catalog params [] (some usingSource)
    if MutationContract.mergeSourceName usingSource == some (m.alias.getD m.table) then
      throw (invalid "duplicate_relation_alias" "MERGE target and source cannot have the same relation name")
    match predicate : boundMergeOn ctx locals target.scope source.scope m with
    | .error .unsupported => throw gap
    | .error issue => throw (bindingFailure issue)
    | .ok join =>
      -- Transform ON before diagnosing a conflicting variable in a WHEN arm.
      let _ ← MutationContract.checkMergeJoin fuel profile ctx.catalog params [] (target.scope ++ source.scope) join
      match binding : boundMerge ctx locals target.scope source.scope m usingSource join with
      | .error problem =>
        let earlier := {m with source := usingSource, on := join, clauses := problem.prior}
        let _ ← MutationContract.analyzeIn fuel profile ctx.catalog params [] (.merge earlier)
        if problem.issue == .unsupported then throw gap
        throw (bindingFailure problem.issue)
      | .ok sql =>
        return ⟨(params, sql), .checked catalog exact (closed ▸ target.valid) inner.valid
          sourceBound source.valid predicate binding⟩

private def checkMutationBase (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) (cmd : WithBody) :
    Except Failure {output // MutationValid profile ctx locals cmd output} := do
  match target : mutationTarget? cmd with
  | none => throw (invalid "plpgsql_mutation" "Expected an INSERT, UPDATE or DELETE command")
  | some relation =>
    let ⟨exact⟩ ← requireProof (exactSlots ctx locals = true)
      (unsupported "plpgsql_query_type" "Embedded mutation requires representable PL parameter types")
    let params := queryParams ctx locals
    let source ← checkSource fuel profile ctx.catalog params [] (some relation)
    let ⟨closed⟩ ← requireProof (source.uses = []) (unsupported "plpgsql_query_source" "Target requires further parameter rules")
    let ⟨plain⟩ ← requireProof ((mutationSource cmd).all (· matches .table ..) = true)
      (unsupported "plpgsql_query_source" "FROM or USING requires a base relation")
    let extra ← checkSource fuel profile ctx.catalog params [] (mutationSource cmd)
    let ⟨noParams⟩ ← requireProof (extra.uses = [])
      (unsupported "plpgsql_query_source" "A joined source needs additional parameter rules")
    match binding : boundMutation ctx locals (source.scope ++ extra.scope) cmd with
    | .error issue => throw (bindingFailure issue)
    | .ok sql =>
      let result ← WithContract.analyze fuel profile ctx.catalog params [] sql
      return ⟨result.output, .checked target exact (closed ▸ source.valid) plain (noParams ▸ extra.valid) binding result.valid⟩

private def checkMutation (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) (cmd : WithBody) :
    Except Failure {output // MutationValid profile ctx locals cmd output} := do
  match shape : cmd with
  | .insert i =>
    match system : returningTid? ctx locals i with
    | some col =>
      let write ← checkMutationBase fuel profile ctx locals (.insert {i with returning := []})
      if empty : write.val = [] then return ⟨[col],shape.symm ▸ .returningTid system (empty ▸ write.property)⟩
      throw (unsupported "plpgsql_tid_returning" "Expected a physical insert without an independent returning list")
    | none => checkMutationBase fuel profile ctx locals cmd
  | _ => checkMutationBase fuel profile ctx locals cmd

private def checkFieldDestinations (ctx : Context) (locals : Locals) (strict : Bool) :
    (ts : List (Name × Option Name)) → (cs : List OutputColumn) → Except Failure (PLift (FieldDestinations ctx locals strict ts cs))
  | [], [] => pure ⟨.nil⟩
  | (n,f) :: ts, c :: cs => do
    match bound : writableTarget ctx locals n f with
    | .error .constant => throw (invalid "postgresql.22005" "An INTO target cannot be CONSTANT")
    | .error .missingField => throw (invalid "postgresql.42703" "The target record has no such field")
    | .error .unknownRecord => throw (if unknownQualifier ctx locals n then invalid "postgresql.42601" "Unknown procedural variable" else unsupported "plpgsql_into_field" "The target record needs a descriptor")
    | .error _ => throw (unsupported "plpgsql_into_field" "INTO needs a bound scalar or writable record field")
    | .ok dest =>
      let cast ← requireProof (implicitCast c.type.base dest.base = true) (unsupported "plpgsql_into_cast" "Field assignment requires another conversion")
      let nulls ← requireProof ((dest.nullable || (strict && !c.type.nullable)) = true) (unsupported "plpgsql_into_null" "Assignment can write NULL to a NOT NULL target")
      return ⟨.cons bound cast.down nulls.down (← checkFieldDestinations ctx locals strict ts cs).down⟩
  | _, _ => throw (unsupported "plpgsql_query_width" "An INTO target list needs matching projected columns")

/-- Composite arrays are deliberately absent from scalar locals. A use
of the whole array can need the invocation descriptor (notably FOREACH
SLICE), even when individual element assignments are decidable. -/
private def missingScalarTarget (ctx : Context) (name : Name) (fallback : Failure) : Failure :=
  match ctx.rowArrays.lookup name with
  | some (true,_) => invalid "postgresql.22005" "The target array is declared CONSTANT"
  | some (false,_) => unsupported "plpgsql_local_type" "The whole composite array needs an assignment or invocation descriptor"
  | none => fallback

private def checkRowTargets (ctx : Context) (locals : Locals) (emptyNull : Bool) :
    (cols : List OutputColumn) → (targets : List Name) → Except Failure (PLift (RowTargets locals emptyNull cols targets))
  | [], [] => pure ⟨.nil⟩
  | c :: cs, n :: ns => do
    match binding : locals.find? (·.name == n) with
    | none => throw (missingScalarTarget ctx n (invalid "plpgsql_query_target" "Query target must be a declared PL/pgSQL variable"))
    | some dst =>
      let ⟨write⟩ ← requireProof (dst.constant = false) (invalid "plpgsql_constant" "Query target cannot be CONSTANT")
      let ⟨cast⟩ ← requireProof (implicitCast c.type.base dst.type.base = true)
        (unsupported "plpgsql_query_assignment" "Query column needs another PL/pgSQL assignment conversion")
      let ⟨nulls⟩ ← requireProof ((dst.type.nullable || (!emptyNull && !c.type.nullable)) = true)
        (unsupported "plpgsql_query_null" "A NULL column or an empty result may assign NULL to a NOT NULL target")
      return ⟨.cons binding write cast nulls (← checkRowTargets ctx locals emptyNull cs ns).down⟩
  | _, _ => throw (unsupported "plpgsql_query_width" "Row assignment requires matching projection and variable counts")

private def checkProjection (ctx : Context) (locals : Locals) (emptyNull : Bool)
    (cols : List OutputColumn) (targets : List Name) :
    Except Failure (PLift (ProjectedTargets ctx locals emptyNull cols targets)) := do
  if policy : ctx.strictMultiAssignment = false then
    if excess : targets.length < cols.length then
      let fields ← checkRowTargets ctx locals emptyNull (cols.take targets.length) targets
      return ⟨.truncate policy excess fields.down⟩
    if missing : cols.length < targets.length then
      let fields ← checkRowTargets ctx locals emptyNull cols (targets.take cols.length)
      let writable ← requireProof ((targets.drop cols.length).all (fun n =>
        (locals.find? (·.name == n)).any fun v => !v.constant && v.type.nullable) = true)
        (unsupported "plpgsql_query_width" "An absent query field requires a writable nullable destination")
      return ⟨.pad policy missing fields.down writable.down⟩
  return ⟨.exact (← checkRowTargets ctx locals emptyNull cols targets).down⟩

private def checkInto (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) (mayMiss : Bool) :
    (values : List Advanced.Expr) → (targets : List Name) →
    Except Failure (PLift (IntoAssignments profile ctx locals mayMiss values targets))
  | [], [] => pure ⟨.nil⟩
  | e :: es, n :: ns => do
    match h : locals.find? (fun v => v.name == n) with
    | none => throw (missingScalarTarget ctx n (invalid "plpgsql_into_name" "Unknown SELECT INTO variable"))
    | some dest =>
      let writable ← requireProof (dest.constant = false) (invalid "plpgsql_constant" "SELECT INTO cannot assign to a constant")
      let missing ← requireProof (mayMiss = true → dest.type.nullable = true)
        (unsupported "plpgsql_into_no_rows" "An empty result may assign NULL to a NOT NULL variable")
      let value ← checkValue fuel profile ctx locals dest.type e
      return ⟨.cons h writable.down missing.down value.down (← checkInto fuel profile ctx locals mayMiss es ns).down⟩
  | e :: es, [] => do
    let permitted ← requireProof (ctx.strictMultiAssignment = false)
      (unsupported "plpgsql_into_width" "A strict_multi_assignment error can occur when the row is assigned")
    let source ← checkScalar fuel profile ctx locals e
    return ⟨.discard permitted.down source.property (← checkInto fuel profile ctx locals mayMiss es []).down⟩
  | [], n :: ns => do
    let permitted ← requireProof (ctx.strictMultiAssignment = false)
      (unsupported "plpgsql_into_width" "A strict_multi_assignment error can occur when the row is assigned")
    match h : locals.find? (·.name == n) with
    | none => throw (missingScalarTarget ctx n (invalid "plpgsql_into_name" "Unknown SELECT INTO variable"))
    | some dst =>
      let writable ← requireProof (dst.constant = false) (invalid "plpgsql_constant" "SELECT INTO cannot assign to a constant")
      let nullable ← requireProof (dst.type.nullable = true)
        (unsupported "plpgsql_into_null" "An absent source field assigns NULL to this NOT NULL variable")
      return ⟨.padNull permitted.down h writable.down nullable.down (← checkInto fuel profile ctx locals mayMiss [] ns).down⟩

private def checkInitializer (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) (target : ExactType) :
    (value : Option Advanced.Expr) → Except Failure (PLift (Initializer profile ctx locals target value))
  | none => if h : target.nullable then .ok ⟨.omitted h⟩
    else .error (invalid "plpgsql_initializer" "A NOT NULL variable requires an initializer")
  | some expr => do return ⟨.value (← checkValue fuel profile ctx locals target expr).down⟩

private def checkDeclarations (profile : Profile) (ctx : Context) :
    (fuel : Nat) → (locals : Locals) → (seen : List Name) → (ds : List PLLocalDecl) →
    Except Failure {innerLocals // Declarations profile ctx locals seen ds innerLocals}
  | 0, _, _, _ => .error exhausted
  | _ + 1, locals, _, [] => .ok ⟨locals, .nil⟩
  | fuel + 1, locals, seen, decl :: ds => do
    let name ← requireProof (localNameValid decl.name = true) (invalid "plpgsql_local_name" "Invalid variable name")
    let fresh ← requireProof (decl.name ∉ seen) (invalid "plpgsql_duplicate" "Duplicate declaration in one block")
    let wf ← requireProof (DataTypeWellFormed decl.type) (invalid "plpgsql_local_type" "Invalid variable type modifiers")
    match ht : localScalarType decl.type with
    | none => throw (unsupported "plpgsql_local_type" "The variable type requires additional PostgreSQL type rules")
    | some type =>
      let init ← checkInitializer fuel profile ctx locals ⟨type, !decl.notNull⟩ decl.initializer
      let tail ← checkDeclarations profile ctx fuel (bindLocal locals decl type) (decl.name :: seen) ds
      return ⟨tail.val, .cons name.down fresh.down wf.down ht init.down tail.property⟩

private def checkUsing (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) :
    (args : List Advanced.Expr) → Except Failure {types // UsingValues profile ctx locals args types}
  | [] => pure ⟨[], .nil⟩
  | e :: es => do
    let value ← checkScalar fuel profile ctx locals e
    let rest ← checkUsing fuel profile ctx locals es
    return ⟨_, .cons value.property rest.property⟩

private structure DynamicResult (profile : Profile) (ctx : Context) (locals : Locals)
    (command : PLCommand) (args : List Advanced.Expr) where
  tuples : Bool
  output : List OutputColumn
  valid : DynamicValid profile ctx locals command args tuples output

private def checkBatchPrefix (fuel : Nat) (profile : Profile) (ctx : Context)
    (types : List ExactType) (mode : PLDestination) :
    (cs : List WithBody) → Except Failure (PLift (BatchPrefix profile ctx types mode cs))
  | [] => pure ⟨.nil⟩
  | cmd :: tail => do
    let sql ← WithContract.analyze fuel profile ctx.catalog (usingParameters types) [] cmd
    let ⟨numbered⟩ ← requireProof (∀ p ∈ sql.uses, NumberedPositive p)
      (invalid "plpgsql_dynamic_parameter" "Dynamic SQL uses numbered PostgreSQL parameters")
    let receiver ← (show Except Failure (PLift (mode = .returnRows →
        WithContract.readable cmd = true ∧ ctx.acceptsDynamicSet sql.output = true)) from do
      if returns : (mode matches .returnRows) then
        let ⟨rows⟩ ← requireProof (WithContract.readable cmd = true)
          (invalid "postgresql.42601" "RETURN QUERY requires every command to return rows")
        let ⟨fits⟩ ← requireProof (ctx.acceptsDynamicSet sql.output = true)
          (invalid "plpgsql_dynamic_result" "Every RETURN QUERY result must match the SETOF output")
        return ⟨fun _ => ⟨rows,fits⟩⟩
      else return ⟨fun h => False.elim (returns (by rw [h]))⟩)
    let rest ← checkBatchPrefix fuel profile ctx types mode tail
    return ⟨.cons sql.valid numbered receiver.down rest.down⟩

private def checkDynamic (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals)
    (destination : Option PLDestination)
    (args : List Advanced.Expr) : (cmd : PLCommand) → Except Failure (DynamicResult profile ctx locals cmd args)
  | .runtime .null => .error (invalid "postgresql.22004" "An EXECUTE query string cannot be null")
  | .runtime (.literal (.text sql)) => do
    if blank : emptyDynamicText sql then
      let values ← checkUsing fuel profile ctx locals args
      return ⟨false,[],.empty blank values.property⟩
    if let some code := PostgresGrammar.routineBodyError? sql then
      let _ ← checkUsing fuel profile ctx locals args
      throw (invalid ("postgresql." ++ code) "The dynamic SQL literal fails raw parsing at invocation")
    -- SELECT INTO inside the SQL string is a table-creating command.
    -- SPI analyzes the SELECT (with USING parameters, without lexical PL
    -- names) before rejecting the command according to the execution mode.
    if let .ok (.selectInto target q) := Advanced.parse sql then
      if let some s := rowSelect? q then
        if target.relation.database.isNone && !s.source.any needsSystemSource then
          let values ← checkUsing fuel profile ctx locals args
          let _ ← checkTopLevelQuery fuel profile ctx.readCatalog (usingParameters values.val) q
          match destination with
          | none => throw (invalid "postgresql.42P11" "Cannot open SELECT INTO as a cursor")
          | some .returnRows => throw (invalid "postgresql.42601" "SELECT INTO does not return tuples")
          | some _ => throw (invalid "postgresql.0A000" "EXECUTE of SELECT INTO is not implemented")
    throw (unsupported "plpgsql_dynamic_sql" "This literal requires another SQL template grammar")
  | .batch first middle last => do
    -- EXECUTE with a destination uses executeBatch below. A cursor
    -- analyzes all commands before enforcing the single-plan restriction.
    let values ← checkUsing fuel profile ctx locals args
    let _ ← checkBatchPrefix fuel profile ctx values.val .discard (first :: (middle ++ [last]))
    throw (invalid "postgresql.42P11" "A cursor cannot open a multi-command plan")
  | .runtime _ => .error (unsupported "plpgsql_dynamic_sql" "The command text requires runtime evaluation")
  | .template cmd => do
    let values ← checkUsing fuel profile ctx locals args
    let sql ← WithContract.analyze fuel profile ctx.catalog (usingParameters values.val) [] cmd
    let ⟨numbered⟩ ← requireProof (∀ p ∈ sql.uses, NumberedPositive p)
      (invalid "plpgsql_dynamic_parameter" "Dynamic SQL uses numbered PostgreSQL parameters")
    return ⟨_,sql.output,.template values.property sql.valid numbered⟩

private def checkIterationRows (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) :
    (cmd : PLRowSource) → Except Failure {cols // IterationRows profile ctx locals cmd cols}
  | .mutationRows _ => .error (unsupported "plpgsql_loop_mutation" "This mutation source needs a checked cursor row descriptor")
  | .withCommand cmd => do
    let closed ← requireProof ((cmd.bindings.all (fun b => closedWithBody ctx locals fuel b.body) && closedWithBody ctx locals fuel cmd.body) = true)
      (unsupported "plpgsql_query_binding" "The WITH command may bind a procedural variable")
    let cert ← WithContract.check profile ctx.readCatalog [] cmd fuel
    let returning ← requireProof (WithContract.readable cmd.body = true) (invalid "postgresql.42P11" "Cannot open a non-returning command as a cursor")
    return ⟨cert.output,.cte closed.down cert returning.down⟩
  | .setting cmd => do
    let showCmd ← requireProof (plShow cmd = true) (unsupported "plpgsql_cursor_utility" "This setting command has no SHOW result")
    match input : ctx.settings with
    | none => throw (unsupported "plpgsql_setting" "Supply the session setting and role snapshot for SHOW")
    | some state =>
      let cert ← SessionGucContract.check state cmd fuel
      return ⟨settingColumns cert.output,.setting showCmd.down input cert⟩
  | .statement (.query q) => do
    let row ← checkRows fuel profile ctx locals q
    return ⟨row.val,.query row.property⟩
  | .statement cmd => do
    let row ← checkMutation fuel profile ctx locals cmd
    let returns ← requireProof (row.val ≠ []) (invalid "postgresql.42P11" "Cannot open a mutation without RETURNING as a cursor")
    return ⟨row.val,.write row.property returns.down⟩
  | .dynamic cmd args => do
    let sql ← checkDynamic fuel profile ctx locals none args cmd
    let ⟨tuples⟩ ← requireProof (sql.tuples = true) (invalid "postgresql.42P11" "A cursor requires a row-producing command")
    return ⟨sql.output,.dynamic (tuples ▸ sql.valid)⟩
  | .plan opts q => do
    let closed ← requireProof (closedRowQuery ctx locals fuel q = true)
      (unsupported "plpgsql_plan_binding" "An EXPLAIN source may bind a PL variable")
    let plan ← ExplainContract.check profile ctx.readCatalog [] opts q fuel
    let options ← requireProof (ExplainContract.OptionsValid opts) (invalid "plpgsql_explain_options" "Incompatible EXPLAIN options")
    return ⟨[planColumn opts],.plan closed.down options.down plan⟩

private structure DeclaredSourceResult (p : Profile) (ctx : Context) (locals : Locals) (source : PLRowSource) where
  ready : Bool
  columns : List OutputColumn
  typed : DeclaredCursorSource p ctx locals source ready columns

private def checkDeclaredSource (fuel : Nat) (p : Profile) (ctx : Context) (locals : Locals) (source : PLRowSource) :
    Except Failure (DeclaredSourceResult p ctx locals source) := do
  match form : source with
  | .statement cmd =>
    if unreadable : WithContract.readable cmd = false then
      let write ← checkMutation fuel p ctx locals cmd
      if empty : write.val = [] then return ⟨false,[],form ▸ .command (empty ▸ write.property) unreadable⟩
      throw (unsupported "plpgsql_cursor_descriptor" "A non-returning command should have an empty descriptor")
  | _ => pure ()
  let rows ← checkIterationRows fuel p ctx locals source
  let static ← requireProof (staticCursorSource source = true) (invalid "postgresql.42601" "A bound cursor requires a static SQL statement")
  return ⟨true,rows.val,.row static.down rows.property⟩

private def checkFields (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) :
    (cols : List OutputColumn) → (es : List Advanced.Expr) → Except Failure (PLift (FieldValues profile ctx locals cols es))
  | [], [] => pure ⟨.nil⟩
  | c :: cs, e :: es => do
    let head ← checkValue fuel profile ctx locals c.type e
    return ⟨.cons head.down (← checkFields fuel profile ctx locals cs es).down⟩
  | _, _ => throw (unsupported "plpgsql_row_width" "Row constructor and row type need equal widths")

private def checkRowInput (fuel : Nat) (p : Profile) (ctx : Context) (locals : Locals)
    (cols : List OutputColumn) (required : Bool) (e : Advanced.Expr) :
    Except Failure (PLift (RowInput p ctx locals cols required e)) := do
  match form : e with
  | .row es => return ⟨form ▸ .constructor (← checkFields fuel p ctx locals cols es).down⟩
  | .null =>
    if nullable : required = false then return ⟨form ▸ nullable ▸ .null⟩
    throw (invalid "postgresql.22004" "A NOT NULL composite variable cannot be initialized with NULL")
  | _ =>
    if nullable : required = false then
      match h : ctx.returnedRow? e with
      | some actual =>
        if fits : rowResultAccepts (.named cols) actual = true then
          return ⟨nullable ▸ .variable h fits⟩
      | none => pure ()
    throw (unsupported "plpgsql_row_initializer" "The row assignment needs a descriptor, field conversions or null evidence")

private def checkRowDefault (fuel : Nat) (p : Profile) (ctx : Context) (locals : Locals)
    (cols : List OutputColumn) (required : Bool) :
    (init : Option (Advanced.Expr ⊕ Advanced.Query)) → Except Failure (PLift (RowDefault p ctx locals cols required init))
  | none => do
    let ⟨ok⟩ ← requireProof (required = false)
      (invalid "postgresql.22004" "A NOT NULL composite variable requires a default")
    return ⟨ok ▸ .omitted⟩
  | some (.inl e) => do
    return ⟨.value (← checkRowInput fuel p ctx locals cols required e).down⟩
  | some (.inr _) => throw (unsupported "plpgsql_row_query_default" "The default requires a query producing a single composite value")

private def checkCursorParameter (p : Profile) (ctx : Context) (locals : Locals) (n : Name) :
    (t : PLCursorType) → Except Failure {arg // CursorParameter p ctx locals n t arg}
  | .ordinary t => do
    match h : cursorFormals? [(n,t)] with
    | some [_] => return ⟨_,.ordinary h⟩
    | _ => throw (unsupported "plpgsql_cursor_formals" "Supply a concrete type for the cursor parameter")
  | .typeRef parts => do
    match h : cursorAnchor p ctx locals parts with
    | .ok (_, _) => return ⟨_,.anchored h⟩
    | .error .missingColumn => throw (invalid "postgresql.42601" "Cursor %TYPE refers to a missing column")
    | .error .collation => throw (unsupported "plpgsql_type_collation" "The cursor parameter needs an exact collation")
    | .error .unknown => throw (unsupported "plpgsql_type_reference" "Supply the type of the cursor parameter reference")
  | .rowType ns t => do
    match h : ctx.anchorRow? ns t with
    | none => throw (unsupported "plpgsql_row_type" "The cursor parameter needs a unique row descriptor")
    | some cols =>
      let ⟨shape⟩ ← requireProof (recordShape ctx n cols)
        (unsupported "plpgsql_cursor_formals" "The cursor row argument needs distinct field bindings and default collations")
      return ⟨_,.row h shape⟩

private def checkCursorParameters (p : Profile) (cursor : Name) :
    (ctx : Context) → (locals : Locals) → (fs : List (Name × PLCursorType)) →
    Except Failure {out : List CursorSlot × Context × Locals // CursorParameters p cursor ctx locals fs out.1 out.2.1 out.2.2}
  | _, _, [] => .ok ⟨([],_,_),.nil⟩
  | ctx, locals, (n,t) :: rest => do
    let ⟨legal⟩ ← requireProof (localNameValid n = true) (invalid "plpgsql_local_name" "Invalid cursor parameter name")
    let arg ← checkCursorParameter p ctx locals n t
    let env := arg.val.enter ctx locals cursor
    let next ← checkCursorParameters p cursor env.1 env.2 rest
    return ⟨(arg.val :: next.val.1,next.val.2),.cons legal arg.property next.property⟩

private def checkRowArrayDecl (ctx : Context) (seen : List Name) (d : PLLocalDecl)
    (cols : List OutputColumn) (h : rowArrayDeclaration? ctx d = some cols) :
    Except Failure (PLift (RowArrayDeclaration ctx seen d cols)) := do
  let ⟨fresh⟩ ← requireProof (d.name ∉ seen) (invalid "postgresql.42601" "Duplicate declaration")
  let ⟨valid⟩ ← requireProof (localNameValid d.name = true) (invalid "plpgsql_local_name" "Invalid array name")
  let ⟨shape⟩ ← requireProof (recordShape ctx d.name cols)
    (unsupported "plpgsql_record_scope" "Record namespace or collation needs more rules")
  match init : d.initializer with
  | some _ => throw (unsupported "plpgsql_array_initializer" "The composite array has an explicit initializer")
  | none =>
    let ⟨nullable⟩ ← requireProof (d.notNull = false)
      (invalid "postgresql.22004" "A NOT NULL array variable requires a default")
    return ⟨⟨h,fresh,valid,shape,init,nullable⟩⟩

private def checkBlockDeclarations (profile : Profile) : (fuel : Nat) → (ctx : Context) → (locals : Locals) →
    (seen : List Name) → (ds : List PLDeclaration) →
    Except Failure {env : Context × Locals // BlockDeclarations profile ctx locals seen ds env.1 env.2}
  | 0, _, _, _, _ => .error exhausted
  | _ + 1, ctx, locals, _, [] => .ok ⟨(ctx,locals), .nil⟩
  | _ + 1, _, _, _, .misplacedLabel _ :: _ => .error (invalid "postgresql.42601" "A block label must precede DECLARE")
  | fuel + 1, ctx, locals, seen, .aliasVar name parts :: ds => do
    let ⟨fresh⟩ ← requireProof (name ∉ seen) (invalid "plpgsql_duplicate" "Duplicate declaration")
    let ⟨legal⟩ ← requireProof (localNameValid name = true) (invalid "plpgsql_local_name" "Invalid alias name")
    match h : aliasBinding ctx locals name parts with
    | .error .missing => throw (invalid "postgresql.42704" "ALIAS FOR refers to an undeclared variable")
    | .error .unsupported => throw (unsupported "plpgsql_alias_source" "Alias requires a scalar variable or stable record descriptor")
    | .ok (inner,vars) =>
      let tail ← checkBlockDeclarations profile fuel inner vars (name :: seen) ds
      return ⟨tail.val,.aliasVar fresh legal h tail.property⟩
  | fuel + 1, ctx, locals, seen, .rowSpecified n schema table coll constant required initial :: ds => do
    let ⟨fresh⟩ ← requireProof (n ∉ seen) (invalid "postgresql.42601" "Duplicate row declaration")
    let ⟨legal⟩ ← requireProof (localNameValid n = true) (invalid "plpgsql_local_name" "Invalid row variable name")
    match h : ctx.anchorRow? schema table with
    | none => throw (unsupported "plpgsql_row_type" "Supply a unique visible table and supported column types")
    | some cols =>
      match collation : coll with
      | some names =>
        if (profile.collations.lookup names).isSome then
          throw (invalid "postgresql.42804" "A composite row type cannot carry a COLLATE clause")
        throw (unsupported "plpgsql_type_collation" "Resolve the named collation before checking the composite type")
      | none =>
        let ⟨scope⟩ ← requireProof (rowScope ctx n cols = true)
          (unsupported "plpgsql_record_scope" "A row variable needs unambiguous field names")
        let value ← checkRowDefault fuel profile ctx locals cols required initial
        let tail ← checkBlockDeclarations profile fuel (ctx.withFixedRow n constant required cols) (withoutScalar locals n) (n :: seen) ds
        return ⟨tail.val,collation ▸ .rowSpecified fresh legal h scope value.down tail.property⟩
  | fuel + 1, ctx, locals, seen, .anchoredCursor n scroll source formals :: ds => do
    let ⟨legal⟩ ← requireProof (localNameValid n = true) (invalid "plpgsql_local_name" "Invalid cursor name")
    let ⟨fresh⟩ ← requireProof (n ∉ seen) (invalid "postgresql.42601" "Duplicate cursor declaration")
    let ⟨unique⟩ ← requireProof (formals.map Prod.fst).Nodup (invalid "postgresql.42601" "Duplicate cursor parameter")
    let ⟨visible⟩ ← requireProof (ctx.special n = false)
      (unsupported "plpgsql_cursor_formals" "The cursor qualifier overlaps a composite binding")
    let parameters ← checkCursorParameters profile n ctx locals formals
    let row ← checkDeclaredSource fuel profile parameters.val.2.1 parameters.val.2.2 source
    let portal := ctx.withCursorSlots n scroll row.columns parameters.val.1
      (anchoredOrigin ctx source) row.ready (sourceRowLocks source)
    let tail ← checkBlockDeclarations profile fuel portal (withoutScalar locals n) (n :: seen) ds
    return ⟨tail.val,.anchoredCursor legal fresh unique visible parameters.property row.typed tail.property⟩
  | fuel + 1, ctx, locals, seen, .rowType n schema table :: ds => do
    let ⟨fresh⟩ ← requireProof (n ∉ seen) (invalid "plpgsql_duplicate" "Duplicate declaration")
    match h : ctx.compositeRow? schema table with
    | none => throw (unsupported "plpgsql_row_type" "Supply a unique visible table and supported column types")
    | some cols =>
      let ⟨shape⟩ ← requireProof (recordShape ctx n cols) (unsupported "plpgsql_record_scope" "Record field names or collations require more scope rules")
      let tail ← checkBlockDeclarations profile fuel (ctx.withMutableRow n false cols) (withoutScalar locals n) (n :: seen) ds
      return ⟨tail.val, .rowType fresh h shape tail.property⟩
  | fuel + 1, ctx, locals, seen, .recordVar n :: ds => do
    let ⟨fresh⟩ ← requireProof (n ∉ seen) (invalid "plpgsql_duplicate" "Duplicate declaration")
    let ⟨shape⟩ ← requireProof (recordShape ctx n []) (unsupported "plpgsql_record_scope" "Record name overlaps a qualifying lexical label")
    let tail ← checkBlockDeclarations profile fuel (ctx.withMutableRow n true []) (withoutScalar locals n) (n :: seen) ds
    return ⟨tail.val, .recordVar fresh shape tail.property⟩
  | fuel + 1, ctx, locals, seen, .specified n t coll c nn v :: ds => do
    let ordinary ← requireProof (t.setOf = false) (invalid "postgresql.42P13" "A variable cannot be declared SETOF")
    let d := specifiedDecl n t c nn v
    if plain : coll = none then
      match resolution : rowArrayDeclaration? ctx d with
      | some cols =>
        let decl ← checkRowArrayDecl ctx seen d cols resolution
        let tail ← checkBlockDeclarations profile fuel (ctx.withRowArray n c cols) (withoutScalar locals n) (n :: seen) ds
        return ⟨tail.val,.specifiedArray ordinary.down plain decl.down tail.property⟩
      | none => pure ()
    let head ← checkDeclarations profile ctx (fuel+1) locals seen [d]
    match resolved : localCollation profile t.lookupType coll with
    | .error code => throw (if code == "plpgsql_type" then unsupported code "COLLATE requires a known declaration type" else
        invalid code "Local COLLATE requires a visible collation and collatable variable type")
    | .ok entry =>
      let tail ← checkBlockDeclarations profile fuel (ctx.afterScalar d entry) (withLocalCollation head.val n entry) (n :: seen) ds
      return ⟨tail.val,.specified ordinary.down resolved head.property tail.property⟩
  | fuel + 1, ctx, locals, seen, .typeRef n parts constant notNull init override :: ds => do
    match ref : localTypeRef profile ctx locals parts with
    | .error .missingColumn => throw (invalid "postgresql.42601" "Referenced %TYPE column does not exist")
    | .error .collation => throw (unsupported "plpgsql_type_collation" "%TYPE requires the source collation identity and its exact SQL name")
    | .error .unknown => throw (unsupported "plpgsql_type_reference" "%TYPE requires a known scalar or a represented table column")
    | .ok (base,inherited) =>
      let decl := typeRefDecl n base constant notNull init
      let head ← checkDeclarations profile ctx (fuel+1) locals seen [decl]
      match resolution : localCollation profile (slotDataType base) override with
      | .error code => throw (invalid code "A collated %TYPE declaration requires a visible collation and a collatable type")
      | .ok explicit =>
        let entry := explicit.orElse (fun _ => inherited)
        let tail ← checkBlockDeclarations profile fuel (ctx.afterScalar decl entry) (withLocalCollation head.val n entry) (n::seen) ds
        return ⟨tail.val,.typeRef ref resolution rfl head.property tail.property⟩
  | fuel + 1, ctx, locals, seen, .scalar d :: ds => do
    match resolution : rowArrayDeclaration? ctx d with
    | some cols =>
      let decl ← checkRowArrayDecl ctx seen d cols resolution
      let tail ← checkBlockDeclarations profile fuel (ctx.withRowArray d.name d.constant cols)
        (withoutScalar locals d.name) (d.name :: seen) ds
      return ⟨tail.val,.rowArray decl.down tail.property⟩
    | none => pure ()
    if decl : d.type.name = .named none "record" ∧ d.type.modifiers = [] ∧ d.constant = true ∧ d.notNull = false ∧ d.initializer = none then
      let fresh ← requireProof (d.name ∉ seen) (invalid "plpgsql_duplicate" "Duplicate declaration")
      let shape ← requireProof (recordShape ctx d.name []) (unsupported "plpgsql_record_scope" "Record name overlaps a qualifying lexical label")
      let tail ← checkBlockDeclarations profile fuel (ctx.withConstantRow d.name []) (withoutScalar locals d.name) (d.name :: seen) ds
      return ⟨tail.val,.constantRecord decl fresh.down shape.down tail.property⟩
    match type : d.type with
    | ⟨.named schema table,[]⟩ =>
      if nominal : localScalarType d.type = none then
        match source : ctx.compositeRow? schema table with
        | none => pure ()
        | some cols =>
          let ⟨fresh⟩ ← requireProof (d.name ∉ seen) (invalid "plpgsql_duplicate" "Duplicate declaration")
          let ⟨plain⟩ ← requireProof ((!d.constant && !d.notNull && d.initializer.isNone) = true)
            (unsupported "plpgsql_record_decl" "Composite declaration modifiers need further rules")
          let ⟨shape⟩ ← requireProof (recordShape ctx d.name cols) (unsupported "plpgsql_record_scope" "Record namespace or collation needs more rules")
          let tail ← checkBlockDeclarations profile fuel (ctx.withMutableRow d.name false cols) (withoutScalar locals d.name) (d.name :: seen) ds
          return ⟨tail.val,.composite type nominal plain fresh source shape tail.property⟩
    | _ => pure ()
    let head ← checkDeclarations profile ctx (fuel + 1) locals seen [d]
    let tail ← checkBlockDeclarations profile fuel (ctx.afterScalar d) head.val (d.name :: seen) ds
    return ⟨tail.val, .scalar head.property tail.property⟩
  | fuel + 1, ctx, locals, seen, .cursorStatement n scroll source formals :: ds => do
    let ⟨good⟩ ← requireProof (localNameValid n = true) (invalid "plpgsql_local_name" "Invalid bound cursor name")
    let ⟨fresh⟩ ← requireProof (n ∉ seen) (invalid "plpgsql_duplicate" "Duplicate declaration in one block")
    match formalEq : cursorFormals? formals with
    | none => throw (unsupported "plpgsql_cursor_formals" "Cursor formal names and types require unique concrete scalar slots")
    | some args =>
      let ⟨visible⟩ ← requireProof ((args.isEmpty || !ctx.special n) = true) (unsupported "plpgsql_cursor_formals" "Cursor argument qualifier shadows another binding")
      let row ← checkDeclaredSource fuel profile (ctx.forCursorQuery n args) (cursorQueryLocals locals args) source
      let tail ← checkBlockDeclarations profile fuel (ctx.withCursor n scroll row.columns args none row.ready (sourceRowLocks source)) (withoutScalar locals n) (n :: seen) ds
      return ⟨tail.val,.cursorStatement good fresh formalEq visible row.typed tail.property⟩
  | fuel + 1, ctx, locals, seen, .cursor n scroll q formals :: ds => do
    let ⟨good⟩ ← requireProof (localNameValid n = true) (invalid "plpgsql_local_name" "Invalid bound cursor name")
    let ⟨fresh⟩ ← requireProof (n ∉ seen) (invalid "plpgsql_duplicate" "Duplicate declaration in one block")
    match formalEq : cursorFormals? formals with
    | none => throw (unsupported "plpgsql_cursor_formals" "Cursor formal names and types require unique concrete scalar slots")
    | some args =>
      let ⟨visible⟩ ← requireProof ((args.isEmpty || !ctx.special n) = true) (unsupported "plpgsql_cursor_formals" "Cursor argument qualifier shadows another composite binding")
      let row ← checkRows fuel profile (ctx.forCursorQuery n args) (cursorQueryLocals locals args) q
      let tail ← checkBlockDeclarations profile fuel (ctx.withCursor n scroll row.val args (cursorOrigin? ctx q) true (CursorContract.topRowLock? q)) (withoutScalar locals n) (n :: seen) ds
      return ⟨tail.val, .cursor good fresh formalEq visible row.property tail.property⟩

private def checkMotion (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) :
    (m : PLCursorMotion) → Except Failure (PLift (MotionValid profile ctx locals m))
  | .next => pure ⟨.next⟩
  | .prior => pure ⟨.prior⟩
  | .first => pure ⟨.first⟩
  | .last => pure ⟨.last⟩
  | .absolute e => do return ⟨.absolute (← checkValue fuel profile ctx locals ⟨.int32,true⟩ e).down⟩
  | .relative e => do return ⟨.relative (← checkValue fuel profile ctx locals ⟨.int32,true⟩ e).down⟩
  | .many _ none => pure ⟨.all⟩
  | .many _ (some e) => do return ⟨.many (← checkValue fuel profile ctx locals ⟨.int32,true⟩ e).down⟩

private def simpleDestinations (ctx : Context) (targets : List Name) : Except Failure Unit := do
  if targets.any ctx.constantRows.contains then throw (invalid "postgresql.22005" "The target record is declared CONSTANT")
  if targets.any ctx.special then throw (unsupported "plpgsql_cursor_value" "A cursor or whole-record assignment requires more type rules")

private def checkActualValues (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) :
    (xs : List (Advanced.Expr × CursorSlot)) → Except Failure (PLift (ActualValues profile ctx locals xs))
  | [] => pure ⟨.nil⟩
  | (e,.scalar v) :: xs => do
    if oid : v.type.base = .catalogAtom .oid then
      match f : e with
      | .literal (.int n) =>
        if small : n ≤ 2147483647 then
          return ⟨f ▸ .oidLiteral oid small (← checkActualValues fuel profile ctx locals xs).down⟩
      | _ => pure ()
    let first ← checkValue fuel profile ctx locals v.type e
    return ⟨.scalar first.down (← checkActualValues fuel profile ctx locals xs).down⟩
  | (e,.row _ cols) :: xs => do
    let first ← checkRowInput fuel profile ctx locals cols false e
    return ⟨.row first.down (← checkActualValues fuel profile ctx locals xs).down⟩

private def checkCursorArguments (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) (formals : List CursorSlot)
    (args : List CallArgument) : Except Failure (PLift (CursorArguments profile ctx locals formals args)) := do
  match h : cursorAssignments? CursorSlot.name formals args with
  | none => throw (invalid "plpgsql_cursor_arguments" "Cursor arguments must assign each declared parameter exactly once")
  | some xs => return ⟨.assigned h (← checkActualValues fuel profile ctx locals xs).down⟩

namespace BigintCapture

private def width? (t : ScalarType) : Option {w : Width // t = w.base} :=
  if small : t = .smallInt then some ⟨.int2,small⟩
  else if regular : t = .int32 then some ⟨.int4,regular⟩
  else none

private def slot? (ctx : Context) (locals : Locals) (col : OutputColumn) (n : Name) :
    Option (Slot ctx locals col n) := do
  match binding : locals.find? (·.name == n) with
  | none => none
  | some dst =>
    if writable : ctx.special n = false ∧ ctx.constantRows.contains n = false ∧ dst.constant = false then
      if typed : col.type.base = .int64 ∧ dst.type.nullable = true then
        let w ← width? dst.type.base
        if cast : AssignmentContract.assignable (.column none col.name none) (some col.type) dst.type.base then
          return ⟨dst,binding,writable.1,writable.2.1,writable.2.2,typed.1,w.val,w.property,cast,
            (w.val.empty _).mpr typed.2⟩
    none

/-- The entire row descriptor has been checked by the caller. Failure
leaves ordinary coercion, arity and mutability diagnostics unchanged. -/
def certify? (ctx : Context) (locals : Locals) : (cols : List OutputColumn) → (targets : List Name) →
    Option (PLift (Writes ctx locals cols targets))
  | [c], [n] => do
    if scope : eligible ctx then
      return ⟨.one scope (← slot? ctx locals c n)⟩
    none
  | [c,d], [n,m] => do
    if scope : eligible ctx then
      if distinct : n ≠ m then
        return ⟨.two scope distinct (← slot? ctx locals c n) (← slot? ctx locals d m)⟩
    none
  | _, _ => none

end BigintCapture

private def checkCursorAction (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) (cols : List OutputColumn) (formals : List CursorSlot) :
    (a : PLCursorAction) → Except Failure (PLift (CursorActionValid profile ctx locals cols formals a))
  | .openCursor => do
    let ⟨empty⟩ ← requireProof (formals = []) (invalid "plpgsql_cursor_arguments" "Bound cursor requires arguments")
    return ⟨.openCursor empty⟩
  | .openWith args => do
    let ⟨present⟩ ← requireProof (args ≠ []) (invalid "plpgsql_cursor_arguments" "Expected a cursor argument")
    return ⟨.openWith (← checkCursorArguments fuel profile ctx locals formals args).down present⟩
  | .closeCursor => pure ⟨.closeCursor⟩
  | .move m => do return ⟨.move (← checkMotion fuel profile ctx locals m).down⟩
  | .fetchQualified .. => .error (unsupported "plpgsql_qualified_destination" "FETCH requires the declaring block and record descriptor")
  | .fetchFields m targets => do
    let single ← requireProof (PLCursorMotion.single m = true)
      (invalid "plpgsql_cursor_multifetch" "PL/pgSQL FETCH requires a single-row direction")
    let targets ← checkFieldDestinations ctx locals false targets cols
    return ⟨.fetchFields single.down (← checkMotion fuel profile ctx locals m).down targets.down⟩
  | .fetch m targets => do
    let ⟨single⟩ ← requireProof (PLCursorMotion.single m = true)
      (invalid "plpgsql_cursor_multifetch" "PL/pgSQL FETCH requires a single-row direction")
    simpleDestinations ctx targets
    let motion ← checkMotion fuel profile ctx locals m
    if h : Int4Fetch.accepts ctx locals cols targets = true then
      return ⟨.fetchInt4 single motion.down h⟩
    if let some writes := BigintCapture.certify? ctx locals cols targets then
      return ⟨.fetchBigint single motion.down writes.down⟩
    return ⟨.fetch single motion.down (← checkRowTargets ctx locals true cols targets).down⟩

private def conditionFailure (procedural : Bool) (expr : Advanced.Expr) : Failure :=
  if (expr matches .literal (.text _)) || (procedural && (expr matches .literal (.int _))) then
    invalid "postgresql.22P02" "The literal fails PL/pgSQL Boolean input"
  else unsupported "plpgsql_condition_cast" "The condition needs another Boolean conversion"

private def checkGuard (procedural : Bool) (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals) :
    (condition : Option Advanced.Expr) → Except Failure (PLift (GuardValid procedural profile ctx locals condition))
  | none => .ok ⟨.none⟩
  | some expr => do
    let value ← checkScalar fuel profile ctx locals expr
    if boolean : conditionFits procedural expr value.val then return ⟨.some value.property boolean⟩
    else throw (conditionFailure procedural expr)

private def allActions (valid : PLProgram → Prop) (checkAction : (a : PLProgram) → Except Failure (PLift (valid a))) :
    (xs : List PLProgram) → Except Failure (PLift (∀ a ∈ xs, valid a))
  | [] => pure ⟨by simp⟩
  | a :: xs => do
    let head ← checkAction a
    let tail ← allActions valid checkAction xs
    return ⟨by
      intro x member
      rcases List.mem_cons.mp member with h | h
      · exact h ▸ head.down
      · exact tail.down x h⟩

private def checkAssignedRow (ctx : Context) (name : Name) (cols : List OutputColumn) :
    Except Failure {after // assignedRow? ctx name cols = some after} :=
  match assignedRow? ctx name cols with
  | some after => .ok ⟨after,rfl⟩
  | none => .error (unsupported "plpgsql_record_assignment" "Record assignment needs compatible columns and a stable field descriptor")

private def checkRowAssignment (ctx : Context) (n : Name) (cols : List OutputColumn) (next : PLProgram) :
    Except Failure {after // RowAssignment ctx n cols next after} := do
  match checkAssignedRow ctx n cols with
  | .ok assigned => return ⟨assigned.val,.ordinary assigned.property⟩
  | .error gap =>
    let ⟨dynamic⟩ ← requireProof (ctx.mutableRows.lookup n = some true) gap
    match fresh : ctx.records.lookup n, typed : ctx.unknownFieldRows.lookup n, result : ctx.rowResult, shape : cols with
    | some [], none, some (.named dest), _ :: _ =>
      let ⟨fits⟩ ← requireProof (rowResultAccepts (.named dest) cols = true) gap
      let ⟨tail⟩ ← requireProof (positionalTail n ctx.rowSet next = true) gap
      return ⟨_,.positional dynamic fresh typed result (by rw [shape]; simp) fits tail⟩
    | _, _, _, _ => throw gap

private def constructorFields (fuel : Nat) (p : Profile) (ctx : Context) (locals : Locals) :
    (es : List Advanced.Expr) → Except Failure {types // ConstructorFields p ctx locals es types}
  | [] => return ⟨[],.nil⟩
  | e :: es => do
    let field ← checkScalar fuel p ctx locals e
    let tail ← constructorFields fuel p ctx locals es
    return ⟨_,.cons field.property tail.property⟩

private def constructorFits (r : RowResult) (ts : List (Option ScalarType)) :=
  requireProof (r.acceptsConstructor ts = true) (if r.unboundTrigger then
    unsupported "plpgsql_record_result" "A trigger return needs a firing-site descriptor"
    else invalid "postgresql.42804" "The returned row does not match the expected field count, types or modifiers")

private def checkReturnedRow (fuel : Nat) (profile : Profile) (ctx : Context) (locals : Locals)
    (e : Advanced.Expr) (shape : RowResult) : Except Failure (PLift (CompositeValue profile ctx locals shape e)) := do
  if undetermined : shape.unboundTrigger then
    match spell : e with
    | .column none name none =>
      if original : ctx.triggerImages.contains name then return ⟨spell ▸ .image undetermined original⟩
    | _ => pure ()
  match form : e with
  | .null => return ⟨form ▸ .null⟩
  | .row es =>
    let fields ← constructorFields fuel profile ctx locals es
    return ⟨form ▸ .constructor fields.property (← constructorFits shape fields.val).down⟩
  | .cast .null ⟨.named schema n,[]⟩ =>
    match h : ctx.compositeRow? schema n with
    | none => throw (unsupported "plpgsql_row_type" "The composite cast needs a registered descriptor")
    | some cols =>
      let ⟨fits⟩ ← requireProof (rowResultAccepts shape cols = true)
        (unsupported "plpgsql_record_result" "Conversion of a typed NULL between these row descriptors requires another rule")
      return ⟨form ▸ .typedNull h fits⟩
  | .cast (.row es) ⟨.named schema table,[]⟩ =>
    match source : ctx.compositeRow? schema table with
    | none => throw (unsupported "plpgsql_row_type" "Composite cast needs a known composite descriptor")
    | some cols =>
      let vals ← checkFields fuel profile ctx locals cols es
      let ⟨fits⟩ ← requireProof (rowResultAccepts shape cols = true)
        (invalid "plpgsql_record_result" "Cast row differs from the declared return descriptor")
      return ⟨form ▸ .rowCast source vals.down fits⟩
  | _ =>
    if h : ((rowVariable? e).bind (fun n => ctx.unknownFieldRows.lookup n)).isSome then
      let types := ((rowVariable? e).bind (fun n => ctx.unknownFieldRows.lookup n)).get h
      return ⟨.unknownFields (Option.some_get h).symm (← constructorFits shape types).down⟩
    match h : ctx.returnedRow? e with
    | none => throw (unsupported "plpgsql_return_record" "A record return needs an established composite descriptor")
    | some cols =>
      let ⟨fits⟩ ← requireProof (rowResultAccepts shape cols = true)
        (invalid "plpgsql_record_result" "Returned row does not match the declared composite descriptor")
      return ⟨.bound h fits⟩

private def checkDynamicTargets (ctx : Context) (locals : Locals) (emptyNull : Bool)
    (cols : List OutputColumn) (targets : List Name) :
    Except Failure {after // DynamicTargets ctx locals emptyNull cols targets after} := do
  match dest : ctx.rowDestination? targets with
  | some n =>
    let assigned ← checkAssignedRow ctx n cols
    return ⟨_, .record dest assigned.property⟩
  | none =>
    let ⟨ordinary⟩ ← requireProof (targets.any ctx.special = false)
      (unsupported "plpgsql_dynamic_target" "The target list requires further composite assignment rules")
    return ⟨ctx, .scalars ordinary (← checkRowTargets ctx locals emptyNull cols targets).down⟩

private def checkMutationDestination (ctx : Context) (locals : Locals) (cols : List OutputColumn) (readable : Bool) :
    (into : Option (Bool × List Name)) → Except Failure {after // MutationDestination ctx locals cols readable into after}
  | none => do
    let ⟨noRows⟩ ← requireProof (readable = false)
      (invalid "postgresql.42601" "A PL/pgSQL mutation with RETURNING requires an INTO destination")
    return ⟨ctx,noRows ▸ .command⟩
  | some (strict,targets) => do
    let ⟨rows⟩ ← requireProof (readable = true)
      (invalid "postgresql.42601" "INTO requires a command with RETURNING")
    let dest ← checkDynamicTargets ctx locals (!strict) cols targets
    return ⟨dest.val,rows ▸ .into dest.property⟩

private def checkWritePortal (ctx : Context) (cmd : WithBody) : (cursor : Option Name) →
    Except Failure (PLift (WritePortal ctx cmd cursor))
  | none => pure ⟨.ordinary⟩
  | some n => do
    match portal : positionedOrigin? ctx n with
    | none => throw (unsupported "plpgsql_cursor_origin" "CURRENT OF requires a checked portal over a simple base-table scan")
    | some origin =>
      let target ← requireProof (writeRelation? ctx cmd = some origin)
        (unsupported "plpgsql_cursor_target" "The cursor scan and write target must resolve to the same represented table")
      return ⟨.current portal target.down⟩

private def checkPositionedDestination (ctx : Context) (locals : Locals) (cols : List OutputColumn)
    (readable : Bool) : (into : Option (Bool × List (Name × Option Name))) →
    Except Failure {after // PositionedDestination ctx locals cols readable into after}
  | none => do
    let ⟨noRows⟩ ← requireProof (readable = false)
      (invalid "postgresql.42601" "A PL/pgSQL mutation with RETURNING requires an INTO destination")
    return ⟨ctx,noRows ▸ .command⟩
  | some (strict,targets) => do
    let ⟨rows⟩ ← requireProof (readable = true)
      (invalid "postgresql.42601" "INTO requires a command with RETURNING")
    if plain : targets.all (fun t => t.2.isNone) then
      if ordinary : (targets.map Prod.fst).any ctx.special = false then
        let writes ← checkProjection ctx locals (!strict) cols (targets.map Prod.fst)
        return ⟨ctx,rows ▸ .scalars plain ordinary writes.down⟩
      let dest ← checkDynamicTargets ctx locals (!strict) cols (targets.map Prod.fst)
      return ⟨dest.val,rows ▸ .into plain dest.property⟩
    let writes ← checkFieldDestinations ctx locals strict targets cols
    return ⟨ctx,rows ▸ .fields writes.down⟩

private def checkDynamicDestination (ctx : Context) (locals : Locals) (tuples : Bool)
    (cols : List OutputColumn) : (dest : PLDestination) →
    Except Failure {after // DynamicDestination ctx locals dest tuples cols after}
  | .discard => pure ⟨ctx, .discard⟩
  | .qualifiedInto .. => .error (unsupported "plpgsql_qualified_destination" "EXECUTE INTO requires the declaring block and record descriptor")
  | .intoFields strict targets => do
    let ⟨tuples⟩ ← requireProof (tuples = true) (invalid "postgresql.42601" "INTO requires a command returning rows")
    return ⟨ctx,tuples ▸ .intoFields (← checkFieldDestinations ctx locals strict targets cols).down⟩
  | .into strict targets => do
    let ⟨h⟩ ← requireProof (tuples = true) (invalid "postgresql.42601" "INTO requires a command returning rows")
    let writes ← checkDynamicTargets ctx locals (!strict) cols targets
    return ⟨writes.val,h ▸ .into writes.property⟩
  | .returnRows => do
    let ⟨h⟩ ← requireProof (tuples = true) (invalid "postgresql.42601" "RETURN QUERY requires a command returning rows")
    let ⟨mode⟩ ← requireProof (ctx.acceptsDynamicSet cols = true)
      (invalid "plpgsql_dynamic_result" "Dynamic RETURN QUERY needs compatible SETOF output")
    return ⟨ctx,h ▸ .returnRows mode⟩

private def checkCaseConditions (fuel : Nat) (p : Profile) (ctx : Context) (locals : Locals)
    (subject : Option Advanced.Expr) : (arms : PLCaseArms) → Except Failure (PLift (CaseConditions p ctx locals subject arms))
  | .missing => pure ⟨.missing⟩
  | .elseArm _ => pure ⟨.otherwise⟩
  | .whenArm terms _ rest => do
    match h : caseWhen? subject terms with
    | none => throw (invalid "postgresql.42601" "A searched CASE WHEN requires one condition")
    | some test =>
      let typed ← checkScalar fuel p ctx locals test
      let ⟨boolean⟩ ← requireProof (conditionFits true test typed.val = true)
        (conditionFailure true test)
      return ⟨.arm h typed.property boolean (← checkCaseConditions fuel p ctx locals subject rest).down⟩

private def checkOpenTarget (ctx : Context) (locals : Locals) (n : Name) : Except Failure (PLift (OpenTarget ctx locals n)) := do
  match bound : ctx.cursors.lookup n with
  | some _ => throw (invalid "postgresql.42601" "A bound cursor already declares its query")
  | none =>
    match h : locals.find? (·.name == n) with
    | none => throw (invalid "plpgsql_cursor_binding" "OPEN requires a declared refcursor")
    | some v =>
      let ⟨type⟩ ← requireProof (v.type.base = .catalogAtom .refcursor) (invalid "postgresql.42804" "OPEN requires a refcursor")
      let ⟨w⟩ ← requireProof (v.constant = false ∨ ctx.constantPortals.lookup n = some true)
        (if ctx.constantPortals.lookup n == some false then invalid "postgresql.22005" "A null CONSTANT refcursor cannot receive a generated portal name"
         else unsupported "plpgsql_constant_portal" "A CONSTANT refcursor requires a nonnull supplied portal name")
      return ⟨.variable h type bound w⟩

private def lockedScroll (locked : Option Bool) : Failure :=
  if locked == some true then invalid "postgresql.0A000" "A SCROLL cursor cannot use row locking"
  else unsupported "plpgsql_cursor_locks" "SCROLL requires evidence that no result relation has row marks"

private def cursorOpenFailure (decl : BoundCursor) : Failure :=
  if decl.cursorable then lockedScroll decl.rowLocked
  else invalid "postgresql.42P11" "Cannot open a non-returning command as a cursor"

private def checkRowArrayIndex (fuel : Nat) (p : Profile) (ctx : Context) (locals : Locals)
    (n : Name) (xs : List Subscript) (field : Bool) :
    Except Failure { cols // RowArrayIndex p ctx locals n xs cols } := do
  match target : ctx.rowArrays.lookup n with
  | some (true,_) => throw (invalid "postgresql.22005" "The target array is declared CONSTANT")
  | none =>
    if field then
      if let .ok base := arrayTarget ctx locals n none then
        if base.arrayElement matches .smallInt | .int32 | .int64 | .bool | .text then
          throw (invalid "postgresql.42804" "The array element is a scalar without composite fields")
    throw (unsupported "plpgsql_array_element" "A named composite array descriptor is required")
  | some (false,cols) =>
    let ⟨point⟩ ← requireProof (pointIndices xs = true)
      (if field && !xs.isEmpty then invalid "postgresql.42804" "An array slice has no composite fields"
       else unsupported "plpgsql_array_slice" "Composite slice assignment needs a compatible array")
    let ⟨size⟩ ← requireProof (xs.length ≤ 6)
      (invalid "postgresql.54000" "More than six array dimensions")
    let bounds ← checkArrayBoundsWith p ctx locals true (checkScalar fuel p ctx locals) (boundExpressions xs)
    let ⟨nonNull⟩ ← requireProof ((boundExpressions xs).contains .null = false)
      (invalid "postgresql.22004" "Array assignment indices cannot be NULL")
    return ⟨cols,⟨target,point,size,bounds.down,nonNull⟩⟩

private def checkRowArrayValue (fuel : Nat) (p : Profile) (ctx : Context) (locals : Locals)
    (cols : List OutputColumn) (e : Advanced.Expr) : Except Failure (PLift (RowArrayValue p ctx locals cols e)) := do
  match form : e with
  | .subscript (.column none source none) ys =>
    match h : ctx.rowArrays.lookup source with
    | some (_,other) =>
      let ⟨point⟩ ← requireProof (pointIndices ys = true)
        (unsupported "plpgsql_array_slice" "A composite slice is itself an array")
      let ⟨size⟩ ← requireProof (ys.length ≤ 6)
        (invalid "postgresql.54000" "More than six array dimensions")
      let bounds ← checkArrayBoundsWith p ctx locals true (checkScalar fuel p ctx locals) (boundExpressions ys)
      let ⟨fits⟩ ← requireProof (rowResultAccepts (.named cols) other = true)
        (unsupported "plpgsql_array_element" "Composite element conversion needs compatible descriptors")
      return ⟨form ▸ .element h point size bounds.down fits⟩
    | none => pure ()
  | _ => pure ()
  return ⟨.direct (← checkRowInput fuel p ctx locals cols false e).down⟩

private def checkRowArrayField (fuel : Nat) (p : Profile) (ctx : Context) (locals : Locals)
    (cols : List OutputColumn) (e : Advanced.Expr) :
    (path : List RoutineNameStep) → Except Failure (PLift (RowArrayField p ctx locals cols path e))
  | [.field f] => do
    match h : cols.find? (·.name == f) with
    | none => throw (invalid "postgresql.42703" "No such composite field")
    | some c =>
      if let .literal (.text s) := e then
        if let .refused code := LiteralInput.classify c.type.base s then
          throw (invalid ("postgresql." ++ code) "The string is not a valid input for the composite field")
      return ⟨.field h (← checkValue fuel p ctx locals c.type e).down⟩
  | [.field f,.subscripts ys] => do
    match h : cols.find? (·.name == f) with
    | none => throw (invalid "postgresql.42703" "No such composite field")
    | some c =>
      let ⟨array⟩ ← requireProof (c.type.base.isArray = true)
        (unsupported "plpgsql_subscript_type" "The nested target requires an array field")
      let ⟨width⟩ ← requireProof (ys.length > 0 ∧ ys.length ≤ 6)
        (invalid "postgresql.54000" "Expected one to six array dimensions")
      let bounds ← checkArrayBoundsWith p ctx locals true (checkScalar fuel p ctx locals) (boundExpressions ys)
      let ⟨nonNull⟩ ← requireProof ((boundExpressions ys).contains .null = false)
        (invalid "postgresql.22004" "Array assignment indices cannot be NULL")
      let value ← checkValue fuel p ctx locals (storeTargetType c.type.base ys) e
      return ⟨.array h array width bounds.down nonNull value.down⟩
  | _ => throw (unsupported "plpgsql_element_path" "Further target steps require a nested field descriptor")

def checkProgram (profile : Profile) (ctx : Context) : (fuel : Nat) → (loops : List (Option Name)) → (locals : Locals) → (body : PLProgram) →
    Except Failure (PLift (ValidProgram profile ctx loops locals body))
  | 0, _, _, _ => .error exhausted
  | _ + 1, _, _, .done => .ok ⟨.done⟩
  | _ + 1, _, _, .configured opts _ => .error (if opts.any (fun | .invalidStrictParams _ => true | _ => false) then
      invalid "postgresql.XX000" "Unrecognized print_strict_params option" else invalid "postgresql.42601" "Compiler directives precede the outer block")
  | fuel + 1, loops, locals, .skip next => do
    return ⟨.skip (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .returnVoid next => do
    if void : ctx.needsReturn = false then
      return ⟨.returnVoid void (← checkProgram profile ctx fuel loops locals next).down⟩
    else throw (invalid "plpgsql_return" "A scalar PL/pgSQL function must RETURN a value")
  | fuel + 1, loops, locals, .block body next => do
    return ⟨.block (← checkProgram profile ctx fuel loops locals body).down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .namedBlock name ds body next => do
    let ⟨free⟩ ← requireProof (ctx.blockNameFree loops name = true)
      (unsupported "plpgsql_label_shadow" "The block label shadows another procedural qualifier")
    let inner ← checkBlockDeclarations profile fuel (ctx.startNamed name) locals [] ds
    let inside ← checkProgram profile inner.val.1.endDecls fuel loops inner.val.2 body
    return ⟨.namedBlock free inner.property inside.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .assignPath ⟨n,.subscripts xs :: path⟩ e next => do
    let ix ← checkRowArrayIndex fuel profile ctx locals n xs (path.head?.any (· matches .field _))
    let field ← checkRowArrayField fuel profile ctx locals ix.val e path
    return ⟨.arrayField ix.property field.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | _ + 1, _, _, .assignPath .. =>
    throw (unsupported "plpgsql_element_path" "The target requires a nested field descriptor")
  | fuel + 1, loops, locals, .assignSubscript name field indices e next => do
    if plain : field = none then
      if (ctx.rowArrays.lookup name).isSome then
        let ix ← checkRowArrayIndex fuel profile ctx locals name indices false
        let value ← checkRowArrayValue fuel profile ctx locals ix.val e
        let rest ← checkProgram profile ctx fuel loops locals next
        return ⟨plain ▸ .arrayElement ix.property value.down rest.down⟩
    match target : arrayTarget ctx locals name field with
    | .error .constant => throw (invalid "plpgsql_constant" "Assignment to a CONSTANT variable")
    | .error .missingField => throw (invalid "postgresql.42703" "No such record field")
    | .error .unknownVariable => throw (unsupported "plpgsql_subscript_variable" "Array variable or parameter is absent from the local scope")
    | .error .unknownRecord => throw (unsupported "plpgsql_record_descriptor" "Expected a writable record with a known descriptor")
    | .error .nonArray => throw (unsupported "plpgsql_subscript_type" "Subscript assignment requires further rules for this container type")
    | .ok array =>
      if many : 6 < indices.length then
        let rhs ← checkScalar fuel profile ctx locals e
        let bounds ← checkArrayBoundsWith profile ctx locals true
          (checkScalar fuel profile ctx locals) (boundExpressions indices)
        throw (dimensionError (.write target rhs.property bounds.down many))
      let dim ← requireProof (indices.length > 0 ∧ indices.length ≤ 6)
        (invalid "empty_subscripts" "Array assignment requires at least one subscript")
      let bounds ← checkArrayBoundsWith profile ctx locals false
        (checkScalar fuel profile ctx locals) (boundExpressions indices)
      let value ← checkValue fuel profile ctx locals (storeTargetType array indices) e
      let rest ← checkProgram profile ctx fuel loops locals next
      return ⟨.subscriptAssignment target dim.down bounds.down value.down rest.down⟩
  | fuel + 1, loops, locals, .assignField n f e next => do
    if ctx.constantRows.contains n then throw (invalid "postgresql.22005" "The target record is declared CONSTANT")
    match dest : ctx.blockTarget? n f with
    | some v =>
      let ⟨write⟩ ← requireProof (v.constant = false) (invalid "plpgsql_constant" "Assignment to a CONSTANT variable")
      let value ← checkValue fuel profile ctx locals v.type e
      return ⟨.blockAssignment dest write value.down (← checkProgram profile ctx fuel loops locals next).down⟩
    | none => pure ()
    if unknownQualifier ctx locals n then throw (invalid "postgresql.42601" "Unknown procedural variable")
    let ⟨w⟩ ← requireProof ((ctx.mutableRows.lookup n).isSome = true) (unsupported "plpgsql_field_assignment" "Expected a writable record variable")
    if ctx.unknownRecord n then throw (unsupported "plpgsql_record_descriptor" "The record has no established descriptor")
    match h : ctx.records.lookup n with
    | none => throw (unsupported "plpgsql_record_descriptor" "Record fields are unknown")
    | some fields =>
      match field : fields.find? (·.name == f) with
      | none => throw (invalid "postgresql.42703" "No such record field")
      | some c =>
        let v ← checkValue fuel profile ctx locals c.type e
        return ⟨.field w h field v.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .assign name expr next => do
    match bound : ctx.cursors.lookup name with
    | none => pure ()
    | some decl =>
      let ⟨visible⟩ ← requireProof (ctx.exposeBoundNames = true) (unsupported "plpgsql_bound_portal_alias"
        "Using a bound cursor as an assignable portal name in this body requires portal alias information")
      let value ← checkValue fuel profile ctx locals ⟨.catalogAtom .refcursor,true⟩ expr
      return ⟨.assignBoundName visible bound value.down (← checkProgram profile ctx fuel loops locals next).down⟩
    if dynamic : ctx.mutableRows.lookup name = some true then
      match form : expr with
      | .row es =>
        match source : constructorQuery? es with
        | none =>
          let fields ← constructorFields fuel profile ctx locals es
          match h : assignUnknownFields? ctx name fields.val with
          | none => throw (unsupported "plpgsql_record_assignment" "The assigned record has a different field descriptor")
          | some after =>
            let rest ← checkProgram profile after fuel loops locals next
            return ⟨form ▸ .assignUnknownConstructor fields.property h rest.down⟩
        | some q =>
          let fields ← checkRows fuel profile ctx locals q
          let after ← checkAssignedRow ctx name fields.val
          let rest ← checkProgram profile after.val fuel loops locals next
          return ⟨form ▸ .assignConstructor dynamic source fields.property after.property rest.down⟩
      | .cast (.row es) ⟨.named schema table,[]⟩ =>
        match source : ctx.compositeRow? schema table with
        | none => throw (unsupported "plpgsql_row_type" "Composite cast needs a known composite descriptor")
        | some cols =>
          let values ← checkFields fuel profile ctx locals cols es
          let after ← checkAssignedRow ctx name cols
          let rest ← checkProgram profile after.val fuel loops locals next
          return ⟨form ▸ .assignRowCast dynamic source values.down after.property rest.down⟩
      | _ => pure ()
    if fixed : ctx.mutableRows.lookup name = some false then
      match form : expr with
      | .null =>
        let ⟨nullable⟩ ← requireProof (name ∉ ctx.requiredRows)
          (invalid "postgresql.22004" "A NOT NULL composite variable cannot be assigned NULL")
        return ⟨form ▸ .clearRow fixed nullable (← checkProgram profile ctx fuel loops locals next).down⟩
      | .row es =>
        match h : ctx.records.lookup name with
        | some fields =>
          let vals ← checkFields fuel profile ctx locals fields es
          return ⟨form ▸ .rowConstructor fixed h vals.down (← checkProgram profile ctx fuel loops locals next).down⟩
        | none => throw (unsupported "plpgsql_record_descriptor" "Unknown composite descriptor")
      | _ => pure ()
    simpleDestinations ctx [name]
    match found : locals.find? (fun v => v.name == name) with
    | none => throw (missingScalarTarget ctx name (invalid "plpgsql_assignment_name" "Unknown PL/pgSQL assignment target"))
    | some dest =>
      let writable ← requireProof (dest.constant = false) (invalid "plpgsql_constant" "Assignment to a CONSTANT variable")
      let value ← checkValue fuel profile ctx locals dest.type expr
      return ⟨.assign found writable.down value.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .declared ds body next => do
    let inner ← checkBlockDeclarations profile fuel ctx locals [] ds
    return ⟨.declared inner.property (← checkProgram profile inner.val.1 fuel loops inner.val.2 body).down
      (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .selectInto values strict targets predicate next => do
    match dest : ctx.rowDestination? targets with
    | none => pure ()
    | some n =>
      let row ← checkRows fuel profile ctx locals (localSelect values predicate)
      let after ← checkRowAssignment ctx n row.val next
      return ⟨.selectRecord row.property dest after.property (← checkProgram profile after.val fuel loops locals next).down⟩
    simpleDestinations ctx targets
    let nonempty ← requireProof (values ≠ []) (unsupported "plpgsql_into_empty" "Expected a nonempty SELECT projection")
    let guard ← checkGuard false fuel profile ctx locals predicate
    let writes ← checkInto fuel profile ctx locals (predicate.isSome && !strict) values targets
    return ⟨.selectInto nonempty.down guard.down writes.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .performRows q next => do
    let rows ← checkRows fuel profile ctx locals q
    return ⟨.performRows rows.property (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .perform expr next => do
    match form : expr, supplied : ctx.registry with
    | .call name args, some reg =>
        if (CallContract.functionCall? reg name args).isSome then
          let inputs ← callInputs fuel profile ctx locals args
          let ⟨r,binding⟩ ← CallContract.resolveFunction reg name args inputs.val
          match kind : r.result with
          | .voidFunction =>
            return ⟨form.symm ▸ ValidProgram.performVoid supplied inputs.property binding kind (← checkProgram profile ctx fuel loops locals next).down⟩
          | _ => pure ()
    | _, _ => pure ()
    let value ← checkScalar fuel profile ctx locals expr
    return ⟨.perform value.property (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .returnNextOutputs next => do
    let ⟨outputs⟩ ← requireProof (ctx.outputVariables = true) (invalid "plpgsql_output_return" "Bare RETURN NEXT needs output variables")
    let ⟨set⟩ ← requireProof (ctx.rowSet = true) (invalid "plpgsql_output_return" "RETURN NEXT requires a set-returning function")
    return ⟨.nextOutputs outputs set (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .returnNext expr next => do
    let ⟨ordinary⟩ ← requireProof (ctx.outputVariables = false)
      (invalid "plpgsql_output_return" "RETURN NEXT must omit the expression when output variables supply its value")
    match expected : ctx.rowResult with
    | none => pure ()
    | some shape =>
      let ⟨mode⟩ ← requireProof (ctx.rowSet = true) (invalid "plpgsql_return" "Return statement conflicts with set-returning mode")
      let row ← checkReturnedRow fuel profile ctx locals expr shape
      return ⟨.nextRecord ordinary expected mode row.down (← checkProgram profile ctx fuel loops locals next).down⟩
    match ht : ctx.setElement with
    | none => throw (invalid "plpgsql_return_next" "RETURN NEXT requires a set-returning function")
    | some base =>
      let value ← checkValue fuel profile ctx locals ⟨base,true⟩ expr
      return ⟨.returnNext ordinary ht value.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, _, locals, .returnIntoRelation _ q _ => do
    unless ctx.setElement.isSome || ctx.rowSet do
      throw (invalid "plpgsql_return_query" "RETURN QUERY requires a set-returning function")
    let _ ← checkRows fuel profile ctx locals q
    throw (invalid "postgresql.42601" "RETURN QUERY requires tuples. A table-creating SELECT INTO yields none at invocation")
  | fuel + 1, loops, locals, .returnRows q next => do
    match expected : ctx.rowResult with
    | none => pure ()
    | some shape =>
      let ⟨mode⟩ ← requireProof (ctx.rowSet = true) (invalid "plpgsql_return_query" "RETURN QUERY requires SETOF")
      let row ← checkRows fuel profile ctx locals q
      let ⟨fits⟩ ← requireProof (rowResultAccepts shape row.val = true) (invalid "plpgsql_record_result" "Query result does not match the declared row descriptor")
      return ⟨.recordQuery expected mode row.property fits (← checkProgram profile ctx fuel loops locals next).down⟩
    match elem : ctx.setElement with
    | none => throw (invalid "plpgsql_return_query" "RETURN QUERY requires a set-returning function")
    | some base =>
      let row ← checkRows fuel profile ctx locals q
      match width : row.val with
      | [col] =>
        let ⟨same⟩ ← requireProof (col.type.base.unmodified = base)
          (invalid "plpgsql_return_query_type" "RETURN QUERY column type differs from the declared set element")
        return ⟨.returnRows elem (width ▸ row.property) same (← checkProgram profile ctx fuel loops locals next).down⟩
      | _ => throw (invalid "plpgsql_return_query_type" "Scalar SETOF requires exactly one RETURN QUERY column")
  | fuel + 1, loops, locals, .intoRows q strict targets next => do
    let row ← checkRows fuel profile ctx locals q
    match dest : ctx.rowDestination? targets with
    | none => pure ()
    | some n =>
      let after ← checkRowAssignment ctx n row.val next
      return ⟨.intoRecord row.property dest after.property (← checkProgram profile after.val fuel loops locals next).down⟩
    simpleDestinations ctx targets
    if ordinary : strict = false then
      if let some writes := BigintCapture.certify? ctx locals row.val targets then
        return ⟨.intoBigint row.property ordinary writes.down (← checkProgram profile ctx fuel loops locals next).down⟩
    let writes ← checkProjection ctx locals (!strict) row.val targets
    return ⟨.intoRows row.property writes.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .qualifiedCursor l n cmd next => do
    if unknownQualifier ctx locals l then throw (invalid "postgresql.42601" "Unknown qualified cursor variable")
    if (ctx.records.lookup l).isSome then throw (invalid "postgresql.42804" "A cursor must be a simple variable")
    match shape : cmd with
    | .openFor scroll source =>
      match binding : ctx.blockTarget? l n with
      | none => throw (unsupported "plpgsql_cursor_binding" "Supply a bound block-qualified cursor variable")
      | some v =>
        let ty ← requireProof (v.type.base = .catalogAtom .refcursor) (invalid "postgresql.42804" "Cursor must have type refcursor")
        let writable ← requireProof (v.constant = false) (unsupported "plpgsql_cursor_constant" "A constant refcursor needs a preassigned portal name")
        let rows ← checkIterationRows fuel profile ctx locals source
        let allowed ← requireProof (scrollAllowed scroll (sourceRowLocks source) = true) (lockedScroll (sourceRowLocks source))
        let stable ← requireProof (stablePortalSuffix locals next = true) (unsupported "plpgsql_portal_rebinding" "The cursor descriptor may change")
        let rest ← checkProgram profile (ctx.withQualifiedRef l n scroll rows.val) fuel loops locals next
        return ⟨shape ▸ .qualifiedOpen binding ty.down writable.down rows.property allowed.down stable.down rest.down⟩
    | .action a =>
      match binding : ctx.qualifiedPortal? l n with
      | none => throw (unsupported "plpgsql_cursor_binding" "The qualified cursor requires a known portal descriptor")
      | some decl =>
        let opened ← requireProof (requiresBoundOpen a = true → (ctx.qualifiedBound.lookup (l,n)).isSome = true ∧ decl.canOpen = true)
          (if decl.rowLocked != some false then lockedScroll decl.rowLocked else invalid "postgresql.42P11" "Only a bound tuple-producing cursor can be opened without FOR")
        let action ← checkCursorAction fuel profile ctx locals decl.columns decl.formals a
        return ⟨shape ▸ .qualifiedAction binding opened.down action.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .openRows n scroll source next => do
    let target ← checkOpenTarget ctx locals n
    let rows ← checkIterationRows fuel profile ctx locals source
    let allowed ← requireProof (scrollAllowed scroll (sourceRowLocks source) = true) (lockedScroll (sourceRowLocks source))
    let stable ← requireProof (stablePortalSuffix locals next = true) (unsupported "plpgsql_portal_rebinding" "The following statements may change the refcursor descriptor")
    return ⟨.openRows target.down rows.property allowed.down stable.down (← checkProgram profile (ctx.withRefPortal n scroll rows.val) fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .openQuery n scroll q next => do
    let target ← checkOpenTarget ctx locals n
    let rows ← checkRows fuel profile ctx locals q
    let allowed ← requireProof (scrollAllowed scroll (CursorContract.topRowLock? q) = true) (lockedScroll (CursorContract.topRowLock? q))
    let stable ← requireProof (stablePortalSuffix locals next = true) (unsupported "plpgsql_portal_rebinding" "The following statements may change the refcursor descriptor")
    return ⟨.openQuery target.down rows.property allowed.down stable.down (← checkProgram profile (ctx.withRefPortal n scroll rows.val (cursorOrigin? ctx q)) fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .openExecute n scroll cmd args next => do
    let target ← checkOpenTarget ctx locals n
    let result ← checkDynamic fuel profile ctx locals none args cmd
    let ⟨rows⟩ ← requireProof (result.tuples = true) (invalid "postgresql.42P11" "Cannot open a non-returning command as a cursor")
    let allowed ← requireProof (scrollAllowed scroll (dynamicRowLocks cmd) = true) (lockedScroll (dynamicRowLocks cmd))
    let stable ← requireProof (stablePortalSuffix locals next = true) (unsupported "plpgsql_portal_rebinding" "The following statements may change the refcursor descriptor")
    return ⟨.openExecute target.down (rows ▸ result.valid) allowed.down stable.down (← checkProgram profile (ctx.withRefPortal n scroll result.output) fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .cursorAction n a next => do
    match h : ctx.portal? n with
    | none =>
      match hv : locals.find? (·.name == n) with
      | some v =>
        if t : v.type.base = .catalogAtom .refcursor then
          match ha : a with
          | .closeCursor => return ⟨ha ▸ .closeRef hv t (← checkProgram profile ctx fuel loops locals next).down⟩
          | .openCursor | .openWith _ => throw (invalid "postgresql.42601" "An unbound cursor requires OPEN FOR")
          | .move m => return ⟨ha ▸ .moveRef hv t (← checkMotion fuel profile ctx locals m).down (← checkProgram profile ctx fuel loops locals next).down⟩
          | .fetch .. | .fetchFields .. | .fetchQualified .. => throw (unsupported "plpgsql_portal_descriptor" "FETCH requires the portal's row descriptor")
        else throw (invalid "plpgsql_cursor_type" "Variable must have type refcursor")
      | none => throw (invalid "postgresql.42601" "Cursor name is not a declared PL/pgSQL variable")
    | some decl =>
      match cmdEq : a with
      | .fetch m targets =>
        match dest : ctx.rowDestination? targets with
        | none => pure ()
        | some r =>
          let ⟨single⟩ ← requireProof (PLCursorMotion.single m = true) (invalid "plpgsql_cursor_multifetch" "FETCH requires one row")
          let motion ← checkMotion fuel profile ctx locals m
          let after ← checkAssignedRow ctx r decl.columns
          return ⟨cmdEq ▸ .fetchRecord h single motion.down dest after.property (← checkProgram profile after.val fuel loops locals next).down⟩
      | _ => pure ()
      let cmd ← checkCursorAction fuel profile ctx locals decl.columns decl.formals a
      let ⟨bound⟩ ← requireProof (requiresBoundOpen a = true → (ctx.cursors.lookup n).isSome = true)
        (invalid "postgresql.42601" "An unbound cursor requires OPEN FOR")
      let ready ← requireProof (requiresBoundOpen a = true → decl.canOpen = true) (cursorOpenFailure decl)
      let after := ctx.afterCursorAction locals n decl a next
      return ⟨.cursorAction h ready.down bound cmd.down (← checkProgram profile after fuel loops locals next).down⟩
  | _ + 1, _, _, .qualifiedInto .. | _ + 1, _, _, .qualifiedDiagnostics .. =>
    .error (unsupported "plpgsql_qualified_destination" "This destination requires the declaring block and record descriptor")
  | _ + 1, _, _, .forQualifiedRows .. | _ + 1, _, _, .forQualifiedEach .. =>
    .error (unsupported "plpgsql_qualified_loop" "This loop needs a checked binding for its block-qualified cursor or field")
  | fuel + 1, loops, locals, .forQualifiedCursor label r l n body next actuals => do
    let visible ← requireProof (ctx.records.lookup l = none ∧ some l ∉ loops)
      (unsupported "plpgsql_qualified_loop" "The cursor qualifier overlaps a record or loop label")
    match h : ctx.qualifiedBound.lookup (l,n) with
    | none => throw (unsupported "plpgsql_qualified_loop" "A qualified cursor loop requires a bound cursor in the named block")
    | some decl =>
      let binding ← checkCursorArguments fuel profile ctx locals decl.formals actuals
      let shape ← requireProof (recordShape ctx r decl.columns)
        (unsupported "plpgsql_cursor_record" "Record field names, type collations or qualifying labels require more binding rules")
      let inside ← checkProgram profile (ctx.withRecord r decl.columns) fuel (label :: loops) (withoutScalar locals r) body
      let ready ← requireProof (decl.canOpen = true) (cursorOpenFailure decl)
      return ⟨.forQualifiedCursor visible.down h ready.down binding.down shape.down inside.down
        (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .forCursor label r n body next actuals => do
    match h : ctx.cursors.lookup n with
    | none => throw (unsupported "plpgsql_cursor_binding" "Cursor loop requires a visible bound cursor")
    | some decl =>
      let binding ← checkCursorArguments fuel profile ctx locals decl.formals actuals
      let ⟨shape⟩ ← requireProof (recordShape ctx r decl.columns)
        (unsupported "plpgsql_cursor_record" "Record field names, type collations or qualifying labels require more binding rules")
      let inside ← checkProgram profile ({ctx with loopPortals := n :: ctx.loopPortals}.withRecord r decl.columns) fuel (label :: loops) (withoutScalar locals r) body
      let ready ← requireProof (decl.canOpen = true) (cursorOpenFailure decl)
      return ⟨.forCursor h ready.down binding.down shape inside.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .forExplain label targets opts q body next => do
    let closed ← requireProof (closedRowQuery ctx locals fuel q = true) (unsupported "plpgsql_plan_binding" "An EXPLAIN source may bind a PL variable")
    let query ← ExplainContract.check profile ctx.readCatalog [] opts q fuel
    let options ← requireProof (ExplainContract.OptionsValid opts) (invalid "plpgsql_explain_options" "Incompatible EXPLAIN options")
    let writes ← checkRowTargets ctx locals true [planColumn opts] targets
    let inside ← checkProgram profile ctx fuel (label :: loops) locals body
    return ⟨.forExplain closed.down options.down query writes.down inside.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .forRows label targets cmd body next => do
    let row ← checkIterationRows fuel profile ctx locals cmd
    match layout : targets with
    | [(n,none)] =>
      if h : (ctx.rowDestination? [n]).isSome then
        let assigned := (ctx.rowDestination? [n]).get h
        have bound : ctx.rowDestination? [n] = some assigned := (Option.some_get h).symm
        let after ← checkAssignedRow ctx assigned row.val
        let inside ← checkProgram profile after.val fuel (label :: loops) locals body
        let rest ← checkProgram profile after.val fuel loops locals next
        return ⟨layout ▸ .forRowRecord row.property bound after.property inside.down rest.down⟩
    | _ => pure ()
    let writes ← checkFieldDestinations ctx locals true targets row.val
    let inside ← checkProgram profile ctx fuel (label :: loops) locals body
    return ⟨.forRows row.property writes.down inside.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .forQuery label targets q body next => do
    let row ← checkRows fuel profile ctx locals q
    match dest : ctx.rowDestination? targets with
    | none => pure ()
    | some n =>
      let after ← checkAssignedRow ctx n row.val
      let inside ← checkProgram profile after.val fuel (label :: loops) locals body
      return ⟨.forRecord row.property dest after.property inside.down (← checkProgram profile after.val fuel loops locals next).down⟩
    simpleDestinations ctx targets
    let writes ← checkProjection ctx locals true row.val targets
    let inside ← checkProgram profile ctx fuel (label :: loops) locals body
    return ⟨.forQuery row.property writes.down inside.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .returnQuery expr condition next => do
    match expected : ctx.rowResult with
    | none => pure ()
    | some shape =>
      let ⟨mode⟩ ← requireProof (ctx.rowSet = true) (invalid "plpgsql_return_query" "RETURN QUERY requires SETOF")
      let row ← checkRows fuel profile ctx locals (localSelect [expr] condition)
      let ⟨fits⟩ ← requireProof (rowResultAccepts shape row.val = true) (invalid "plpgsql_record_result" "Query result does not match the declared row descriptor")
      return ⟨.recordPlainQuery expected mode row.property fits (← checkProgram profile ctx fuel loops locals next).down⟩
    match ht : ctx.setElement with
    | none => throw (invalid "plpgsql_return_query" "RETURN QUERY requires a set-returning function")
    | some base =>
      let value ← checkScalar fuel profile ctx locals expr
      if matchesType : (projectedType value.val).base.unmodified = base then
        let guard ← checkGuard false fuel profile ctx locals condition
        return ⟨.returnQuery ht value.property matchesType guard.down (← checkProgram profile ctx fuel loops locals next).down⟩
      else throw (invalid "plpgsql_return_query_type" "The SELECT output type must match the declared set element")
  | fuel + 1, loops, locals, .returnSource q next => do
    match expected : ctx.result with
    | none => throw (if ctx.rowResult.isSome then unsupported "plpgsql_record_result" "Expected a composite return descriptor" else
        invalid "plpgsql_return" "A void or set-returning block cannot return a query expression")
    | some base =>
      let t ← checkQueryValue fuel profile ctx locals q
      let fits ← requireProof (implicitCast t.val.base base = true)
        (unsupported "plpgsql_query_cast" "The returned query expression needs an assignment conversion")
      return ⟨.returnSource expected t.property fits.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .returnValue expr next => do
    match expected : ctx.rowResult with
    | none => pure ()
    | some shape =>
      let ⟨mode⟩ ← requireProof (ctx.rowSet = false) (invalid "plpgsql_return" "Return statement conflicts with set-returning mode")
      let row ← checkReturnedRow fuel profile ctx locals expr shape
      return ⟨.returnRecord expected mode row.down (← checkProgram profile ctx fuel loops locals next).down⟩
    match ht : ctx.result with
    | none => throw (invalid "plpgsql_return" "A void PL/pgSQL block cannot RETURN a value")
    | some type =>
      let value ← checkValue fuel profile ctx locals ⟨type, true⟩ expr
      return ⟨.returnValue ht value.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .sqlStatement (.merge m) next => do
    checkLeadingTable (fuel+1) profile ctx (some (.table m.table m.alias [] m.schema))
    let lowered ← checkBoundMerge (fuel+1) profile ctx locals m
    let result ← MutationContract.analyzeIn (fuel+1) profile ctx.catalog lowered.val.1 [] (.merge lowered.val.2)
    let empty ← requireProof (result.output = []) (unsupported "plpgsql_merge_output" "Expected a PostgreSQL 16 MERGE without a returning list")
    return ⟨.merge lowered.property (empty.down ▸ result.valid) (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .sqlStatement (.setting cmd) next => do
    let known ← requireProof (ioSetting cmd = true) (unsupported "plpgsql_setting" "Additional session setting effects require binding rules")
    match bound : ctx.settings with
    | none => throw (unsupported "guc.catalog" "Supply the active sessionSettings catalog for this SET")
    | some state =>
      let operation ← SessionGucContract.check state cmd (fuel+1)
      return ⟨.setting bound known.down operation (← checkProgram profile {ctx with settings := some operation.output.state} fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .fieldInto cmd strict targets next => do
    match form : cmd with
    | .query q =>
      let row ← checkRows fuel profile ctx locals q
      let writes ← checkFieldDestinations ctx locals strict targets row.val
      return ⟨form.symm ▸ ValidProgram.selectFields row.property writes.down (← checkProgram profile ctx fuel loops locals next).down⟩
    | _ =>
      let output ← checkMutation fuel profile ctx locals cmd
      let returning ← requireProof (output.val ≠ []) (invalid "postgresql.42601" "INTO requires a returning projection")
      let writes ← checkFieldDestinations ctx locals strict targets output.val
      return ⟨.mutationFields output.property returning.down writes.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | _ + 1, _, _, .sqlStatement (.rejectedSQL sql) _ | _ + 1, _, _, .rejectedForQuery _ _ sql _ _ =>
    if (PostgresGrammar.exclude? .default sql).isSome then
      throw (invalid "postgresql.42601" "No PostgreSQL grammar tree derives the embedded SQL fragment")
    else throw (unsupported "plpgsql_missing_exclusion" "The supplied fragment requires a SQL rejection certificate")
  | fuel + 1, loops, locals, .installRoutine h b next => do
    let linear ← requireProof (ctx.linearSchema = true) (unsupported "plpgsql_schema_flow" "Nested definitions need a linear namespace")
    match step : installNested ctx h b with
    | .error code => if code.length == 5 && code.toList.head?.any Char.isDigit then
                       throw (invalid ("postgresql." ++ code) "PostgreSQL rejects the nested routine definition")
                     else throw (unsupported "plpgsql_nested_function" ("Nested routine requires additional " ++ code ++ " evidence"))
    | .ok (reg,inner) =>
      let body ← checkProgram profile (inner.forBody b) fuel [] inner.entryLocals b.core
      let ret ← requireProof ((!inner.needsReturn || alwaysReturns b.core) = true)
        (unsupported "plpgsql_nested_return" "The nested scalar function can fall through without returning")
      let tail ← checkProgram profile {ctx with registry := some reg, callables := none, catalogObjects := none, extensions := none} fuel loops locals next
      return ⟨.installRoutine linear.down step body.down ret.down tail.down⟩
  | _ + 1, _, _, .sqlStatement (.privileges _) _ | _ + 1, _, _, .sqlStatement (.tablespace _) _ =>
    throw (unsupported "plpgsql_embedded_utility" "The command needs privilege or tablespace state along its execution path")
  | _ + 1, _, _, .sqlStatement (.sqlRoutine ..) _
  | _ + 1, _, _, .sqlStatement (.linkRoutine ..) _ | _ + 1, _, _, .sqlStatement (.conversion _) _ =>
    throw (unsupported "plpgsql_embedded_catalog" "Supply the ordered routine and cast catalog transitions before checking the remaining block")
  | fuel + 1, _, _, .sqlStatement (.foreignTable cmd) next => do
    let operation ← ForeignTableContract.check ctx.foreign ctx.foreignTables cmd (fuel+1)
    match shape : next with
    | .done => return ⟨shape ▸ .foreignTable operation⟩
    | _ => throw (unsupported "plpgsql_import_successor" "Further statements need the imported foreign table descriptors")
  | fuel + 1, loops, locals, .sqlStatement (.extension cmd) next => do
    let linear ← requireProof (ctx.linearSchema = true) (unsupported "plpgsql_schema_flow" "A conditional installation needs namespace flow")
    let suffix ← requireProof (localSchemaTail next = true) (unsupported "plpgsql_install_inventory" "The following statement needs the extension's post-install schema")
    let op ← ExtensionContract.check ctx.extensions cmd fuel
    return ⟨.extension linear.down suffix.down op.supplied op.evidence (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .sqlStatement (.callable cmd) next => do
    let linear ← requireProof (ctx.linearSchema = true) (unsupported "plpgsql_schema_flow" "A conditional definition needs namespace flow")
    let suffix ← requireProof (localSchemaTail next = true) (unsupported "plpgsql_install_inventory" "The following statement needs the updated operator and aggregate catalog")
    let op ← CallableDefinitionContract.check ctx.callables cmd fuel
    return ⟨.callable linear.down suffix.down op (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .sqlStatement (.catalog cmd) next => do
    let linear ← requireProof (ctx.linearSchema = true) (unsupported "plpgsql_schema_flow" "A conditional catalog edit needs namespace flow")
    let suffix ← requireProof (localSchemaTail next = true) (unsupported "plpgsql_install_inventory" "The following statement needs the updated catalog")
    let op ← CatalogObjectContract.check ctx.catalogObjects cmd fuel
    return ⟨.catalog linear.down suffix.down op (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .sqlStatement (.index cmd) next => do
    let linear ← requireProof (ctx.linearSchema = true) (unsupported "plpgsql_schema_flow" "A conditional index requires catalog flow")
    let site ← requireProof ((ctx.triggerImages.isEmpty || ctx.activeTable.isSome) = true) (unsupported "plpgsql_trigger_site" "Supply the invoking relation")
    let blocking ← requireProof (cmd.concurrently = false) (invalid "postgresql.25001" "CREATE INDEX CONCURRENTLY cannot run in a function")
    let active ← requireProof (activeTarget ctx cmd.schema cmd.table = false) (invalid "postgresql.55006" "The invoking SQL command is using this table")
    let operation ← IndexContract.check profile ctx.catalog ctx.indexes cmd fuel
    let tail ← checkProgram profile {ctx.afterPhysical operation.afterTables with indexes := some operation.after} fuel loops locals next
    return ⟨.index linear.down site.down active.down blocking.down operation tail.down⟩
  | fuel + 1, loops, locals, .sqlStatement (.key c) next => do
    let linear ← requireProof (ctx.linearSchema = true) (unsupported "plpgsql_schema_flow" "A conditional constraint requires catalog flow")
    let site ← requireProof ((ctx.triggerImages.isEmpty || ctx.activeTable.isSome) = true) (unsupported "plpgsql_trigger_site" "Supply the invoking relation")
    let active ← requireProof (activeTarget ctx c.table.schema c.table.name = false) (invalid "postgresql.55006" "The invoking SQL command is using this table")
    match h : constraintIndex? ctx c with
    | none => throw (unsupported "plpgsql_constraint" "Supply the table and constraint name inventory")
    | some cmd =>
      let primary ← requireProof ((indexTarget ctx c.table.schema c.table.name).all (fun t =>
        !primaryKey c || (t.primaryKey.isEmpty && !t.columns.any (·.primaryKey))) = true)
        (invalid "postgresql.42P16" "A table can have only one primary key")
      let distinct ← requireProof ((keyColumns c).Nodup) (invalid "postgresql.42701" "A key column is repeated")
      let operation ← IndexContract.check profile ctx.catalog ctx.indexes cmd fuel
      let inv ← requireProof (IndexContract.inventory profile (afterConstraint ctx c operation.requested.name).catalog operation.before = true)
        (unsupported "plpgsql_constraint_inventory" "The resulting key inventory requires additional metadata")
      let tail ← checkProgram profile (afterConstraint ctx c operation.requested.name) fuel loops locals next
      return ⟨.key linear.down site.down active.down h primary.down distinct.down operation inv.down tail.down⟩
  | _ + 1, _, _, .sqlStatement (.deallocate _) _ | _ + 1, _, _, .sqlStatement (.dropView ..) _ =>
    throw (unsupported "plpgsql_session_object" "Removing a prepared statement or view needs its session binding at this point")
  | fuel + 1, loops, locals, .sqlStatement (.view d) next => do
    let linear ← requireProof (ctx.linearSchema = true) (unsupported "plpgsql_schema_flow" "A conditional view requires catalog flow")
    let current ← requireProof (ctx.viewsCurrent = true) (unsupported "plpgsql_view_inventory" "The view needs a current namespace inventory")
    let bound ← requireProof (closedRowQuery ctx locals fuel d.query = true) (unsupported "plpgsql_view_query" "The view query may bind a procedural variable")
    let distinct ← requireProof ((!ctx.catalog.any (·.name == d.name) &&
      (ctx.views.getD {}).views.all (fun v => !ctx.catalog.any (·.name == v.name))) = true)
      (unsupported "plpgsql_view_shadow" "A view can shadow a base table in this namespace")
    let operation ← ViewDefinitionContract.check profile ctx.catalog ctx.viewNamespace (ctx.views.getD {}) d fuel
    let tail ← checkProgram profile (afterView profile ctx d operation) fuel loops locals next
    return ⟨.view linear.down current.down bound.down distinct.down operation tail.down⟩
  | fuel + 1, loops, locals, .sqlStatement (.table cmd) next => do
    let linear ← requireProof (ctx.linearSchema = true)
      (unsupported "plpgsql_ddl_sequence" "A conditional schema change requires catalog flow at the next statement")
    let unshadowed ← requireProof (ctx.readViews.isEmpty = true) (unsupported "plpgsql_view_ddl" "A preceding view requires namespace-aware table DDL")
    -- A PL child catalog alone does not close name lookup for CASCADE.
    -- The initial-call contract can independently prove a temporary
    -- relation absent under its explicit namespace assumptions.
    let operation ← DDLContract.check profile ctx.catalog [] (embeddedTableStatement cmd) fuel false
    let tail ← checkProgram profile (ctx.afterPhysical operation.outputCatalog) fuel loops locals next
    return ⟨.tableCommand linear.down unshadowed.down operation tail.down⟩
  | fuel + 1, loops, locals, .sqlStatement (.truncate cmd) next => do
    let operation ← TruncateContract.check profile ctx.catalog [] cmd fuel
    return ⟨.truncate operation (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .sqlStatement (.maintenance cmd) next => do
    let form ← requireProof (cmd.vacuum = false) (invalid "postgresql.25001" "VACUUM cannot be executed from a function")
    match options : MaintenanceContract.interpret cmd with
    | .error _ => throw (unsupported "plpgsql_analyze_options" "ANALYZE needs a recognized option and value")
    | .ok settings =>
      if let t :: _ := cmd.targets then
        if t.relation.database.isNone && !settings.skipLocked then
          checkLeadingTable (fuel+1) profile ctx (some (.table t.relation.name none [] t.relation.schema))
      let targets ← requireProof (∀ t ∈ cmd.targets, (ctx.catalog.filter (·.matchesReference t.relation.name t.relation.schema)).any
        (fun table => t.relation.database.isNone && t.columns.Nodup && t.columns.all (fun n => table.columns.any (·.name == n))) = true)
        (unsupported "plpgsql_analyze_relation" "ANALYZE requires the relation and column metadata")
      return ⟨.analyze form.down options targets.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .sqlStatement (.materialization cmd) next => do
    let linear ← requireProof (ctx.linearSchema = true) (unsupported "plpgsql_schema_flow" "A conditional schema change requires catalog flow")
    let bound ← requireProof (materializationClosed ctx locals fuel cmd = true) (unsupported "plpgsql_materialization_binding" "A source reference may bind a PL variable")
    let operation ← MaterializationContract.check profile ctx.materialization cmd fuel
    let coherent ← requireProof ((ctx.catalog == MaterializationContract.catalog operation.before) = true)
      (unsupported "plpgsql_materialization_catalog" "The SQL and materialization relation descriptors must agree")
    let tail ← checkProgram profile {ctx.afterPhysical (MaterializationContract.catalog operation.after) with materialization := some operation.after} fuel loops locals next
    return ⟨.materialization linear.down bound.down operation coherent.down tail.down⟩
  | fuel + 1, loops, locals, .sqlStatement (.queryInto cmd) next => do
    let linear ← requireProof (ctx.linearSchema = true) (unsupported "plpgsql_schema_flow" "A conditional schema change requires catalog flow")
    let bound ← requireProof (closedRowQuery ctx locals fuel cmd.query = true) (unsupported "plpgsql_materialization_binding" "A source reference may bind a PL variable")
    let operation ← QueryMaterialization.check profile ctx.materialization ctx.placement cmd .create fuel
    let coherent ← requireProof ((ctx.catalog == MaterializationContract.catalog operation.before) = true)
      (unsupported "plpgsql_materialization_catalog" "The SQL and materialization relation descriptors must agree")
    let tail ← checkProgram profile {ctx.afterPhysical ((operation.after.map MaterializationContract.catalog).getD ctx.catalog) with materialization := operation.after} fuel loops locals next
    return ⟨.queryInto linear.down bound.down operation coherent.down tail.down⟩
  | fuel + 1, _, _, .sqlStatement (.alterTable n actions) next => do
    match continuation : next with
    | .done =>
      let isolated ← requireProof (ctx.isolatedAlter = true) (unsupported "plpgsql_ddl_sequence" "Catalog-changing DDL requires an isolated block")
      let operation ← DDLContract.check profile ctx.catalog [] (.alterTable n actions) (fuel+1) false
      return ⟨continuation ▸ .alterTable isolated.down operation⟩
    | _ => throw (unsupported "plpgsql_ddl_sequence" "Subsequent statements require the new table catalog")
  | fuel + 1, loops, locals, .routineComment c next => do
    let operation ← CatalogObjectContract.check ctx.catalogObjects c.command (fuel+1)
    let after := {operation.before with descriptions := operation.after.descriptions, membership := operation.after.membership}
    return ⟨.routineComment operation (← checkProgram profile {ctx with catalogObjects := some after} fuel loops locals next).down⟩
  | _ + 1, _, _, .mutationRows .. =>
    throw (unsupported "plpgsql_mutation_rows" "This mutation requires a written SQL tree and a matching PL/pgSQL destination derivation")
  | fuel + 1, loops, locals, .writeTree tree into next => do
    if writeWidthError tree then
      throw (invalid "plpgsql_write_width" "The number of assignment targets differs from the number of source columns")
    match projection : writeProjection? tree with
    | none => throw (unsupported "plpgsql_write_projection" "The written assignment needs further target or query analysis")
    | some (cmd,cursor) =>
      let portal ← checkWritePortal ctx cmd cursor
      let result ← checkMutation fuel profile ctx locals cmd
      let dest ← checkPositionedDestination ctx locals result.val (WithContract.readable cmd) into
      let rest ← checkProgram profile dest.val fuel loops locals next
      return ⟨.writeTree projection portal.down result.property dest.property rest.down⟩
  | fuel + 1, loops, locals, .positioned write n next => do
    match cursor : positionedOrigin? ctx n with
    | none => throw (unsupported "plpgsql_cursor_origin" "CURRENT OF requires a checked portal over a simple base-table scan")
    | some origin =>
      let target ← requireProof (writeOrigin? ctx write = some origin)
        (unsupported "plpgsql_cursor_target" "The cursor scan and write target must resolve to the same represented table")
      let result ← checkMutation fuel profile ctx locals write.command
      let dest ← checkPositionedDestination ctx locals result.val (WithContract.readable write.command) write.clauses.into
      let rest ← checkProgram profile dest.val fuel loops locals next
      return ⟨.positioned cursor target.down result.property dest.property rest.down⟩
  | fuel + 1, loops, locals, .mutation cmd into next => do
    let result ← checkMutation fuel profile ctx locals cmd
    let dest ← checkMutationDestination ctx locals result.val (WithContract.readable cmd) into
    return ⟨.mutation result.property dest.property (← checkProgram profile dest.val fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .executeSQL (.batch first middle last) args dest next => do
    let values ← checkUsing fuel profile ctx locals args
    let earlier ← checkBatchPrefix fuel profile ctx values.val dest (first :: middle)
    let sql ← WithContract.analyze fuel profile ctx.catalog (usingParameters values.val) [] last
    let ⟨numbered⟩ ← requireProof (∀ p ∈ sql.uses, NumberedPositive p)
      (invalid "plpgsql_dynamic_parameter" "Dynamic SQL uses numbered PostgreSQL parameters")
    let target ← checkDynamicDestination ctx locals (WithContract.readable last) sql.output dest
    let rest ← checkProgram profile target.val fuel loops locals next
    return ⟨.executeBatch values.property earlier.down sql.valid numbered target.property rest.down⟩
  | fuel + 1, loops, locals, .executeSQL cmd args dest next => do
    let sql ← checkDynamic fuel profile ctx locals (some dest) args cmd
    let target ← checkDynamicDestination ctx locals sql.tuples sql.output dest
    return ⟨.executeSQL sql.valid target.property (← checkProgram profile target.val fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .forExecute label targets cmd args body next => do
    let sql ← checkDynamic fuel profile ctx locals none args cmd
    let ⟨tuples⟩ ← requireProof (sql.tuples = true) (invalid "postgresql.42P11" "A query loop requires a command returning rows")
    let target ← checkDynamicTargets ctx locals true sql.output targets
    let inside ← checkProgram profile target.val fuel (label :: loops) locals body
    return ⟨.forExecute (tuples ▸ sql.valid) target.property inside.down (← checkProgram profile target.val fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .rethrow next => do
    let active ← requireProof (ctx.canReadDiagnostics = true) (unsupported "plpgsql_rethrow" "RAISE without parameters requires an active exception at execution")
    return ⟨.rethrow active.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .handled ds body handlers next => do
    let conditions ← requireProof (knownHandlers handlers = true) (invalid "plpgsql_condition" "Unknown exception condition or invalid SQLSTATE")
    let declared ← checkBlockDeclarations profile fuel ctx locals [] ds
    let inside ← checkProgram profile (declared.val.1.protectedBody handlers) fuel loops declared.val.2 body
    let arms ← allActions _ (checkProgram profile declared.val.1.forHandler fuel loops (handlerLocals declared.val.2)) (actions handlers)
    return ⟨.handled declared.property inside.down conditions.down arms.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .raiseStructured _ form opts next => do
    let header ← checkRaiseHeader fuel profile ctx locals opts form
    let options ← checkRaiseOptions fuel profile ctx locals header.val opts
    return ⟨.raiseStructured header.property options.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .raiseMessage _level msg args next => do
    if arity : formatSlots msg.toList = args.length then
      let values ← checkFormatArguments fuel profile ctx locals args
      return ⟨.raiseMessage arity values.down (← checkProgram profile ctx fuel loops locals next).down⟩
    else throw (invalid "plpgsql_raise_format" "RAISE argument count differs from its format string")
  | fuel + 1, loops, locals, .assertion expr message next => do
    let value ← checkScalar fuel profile ctx locals expr
    if boolean : conditionFits true expr value.val then
      let detail : PLift (MessageValid profile ctx locals message) ← match h : message with
        | none => pure ⟨h.symm ▸ .none⟩
        | some expr => do
          let checked ← checkScalar fuel profile ctx locals expr
          pure ⟨h.symm ▸ .some checked.property⟩
      return ⟨.assertion value.property boolean detail.down (← checkProgram profile ctx fuel loops locals next).down⟩
    else throw (conditionFailure true expr)
  | fuel + 1, loops, locals, .procedureCall cmd next => do
    let unbound := fun n => locals == initialLocals && n != "found" && ctx.arguments.isEmpty &&
      ctx.records.isEmpty && ctx.mutableRows.isEmpty && ctx.triggerImages.isEmpty &&
      ctx.rangeBindings.isEmpty && !ctx.inHandler && ctx.cursors.isEmpty &&
      ctx.refPortals.isEmpty && ctx.argumentAliases.isEmpty && ctx.scalarAliases.isEmpty
    if let some fault := CallContract.ArgumentAnalysis.check? unbound cmd.arguments then
      throw (.invalid fault.val.diagnostic)
    match env : ctx.registry with
    | none => throw (unsupported "call_environment" "Supply the complete routineRegistry for a procedural CALL")
    | some reg =>
      let ⟨concrete⟩ ← requireProof (reg.concrete = true) (unsupported "call_registry" "Require qualified concrete signatures and a unique search path")
      let ⟨arity⟩ ← requireProof (cmd.arguments.length ≤ 100) (invalid "postgresql.54023" "CALL has at most 100 argument positions")
      let inputs ← callInputs fuel profile ctx locals cmd.arguments
      let ⟨r,resolved⟩ ← CallContract.resolve reg cmd inputs.val
      match result : r.result with
      | .procedure =>
        match target : procedureWriteFailure? locals r cmd with
        | some code => throw (invalid ("postgresql." ++ code) "CALL output argument is not writable")
        | none =>
          let ⟨outputs⟩ ← requireProof (procedureWrites locals r cmd = true)
            (unsupported "plpgsql_call_output" "OUT and INOUT arguments must denote writable, nullable, compatible scalar variables")
          return ⟨.procedureCall env concrete arity inputs.property resolved result target outputs (← checkProgram profile ctx fuel loops locals next).down⟩
      | _ => throw (invalid "postgresql.42809" "CALL requires a procedure")
  | fuel + 1, loops, locals, .anonymous body next => do
    let stable ← requireProof (containsTableEffect body.core = false)
      (unsupported "plpgsql_schema_flow" "Nested DO requires catalog flow for its schema changes")
    return ⟨.anonymous stable.down (← checkProgram profile (ctx.forAnonymous.forBody body) fuel [] initialLocals body.core).down
      (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .transaction _ _ next => do
    let ⟨allow⟩ ← requireProof (ctx.nonAtomic = true)
      (invalid "postgresql.2D000" "Transaction termination requires non-atomic invocation outside an active subtransaction")
    return ⟨.transaction allow (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .caseStmt subject arms next => do
    let ⟨nonempty⟩ ← requireProof ((arms matches .whenArm ..) = true) (invalid "postgresql.42601" "CASE requires WHEN")
    let test : {operand // CaseSubject profile ctx locals subject operand} ← match h : subject with
      | none => pure ⟨none,by rw [h]; exact .searched⟩
      | some e => do
        let typed ← checkScalar fuel profile ctx locals e
        match ht : typed.val with
        | none => throw (unsupported "plpgsql_case_subject" "The simple CASE subject needs a known type")
        | some type => pure ⟨some (.cast e (slotDataType type.base)),by rw [h]; exact .simple (ht ▸ typed.property)⟩
    let cases ← checkCaseConditions fuel profile ctx locals test.val arms
    let bodies ← allActions _ (checkProgram profile ctx fuel loops locals) (caseActions arms)
    return ⟨.caseStmt nonempty test.property cases.down bodies.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .assignQuery n f q next => do
    match dest : writableTarget ctx locals n f with
    | .error .constant => throw (invalid "plpgsql_constant" "Assignment to a CONSTANT variable")
    | .error .missingField => throw (invalid "postgresql.42703" "No such record field")
    | .error _ => throw (unsupported "plpgsql_query_destination" "Expected a writable scalar or record field")
    | .ok t =>
      let v ← checkQueryValue fuel profile ctx locals q
      let cast ← requireProof (implicitCast v.val.base t.base = true)
        (unsupported "plpgsql_query_cast" "Query result needs another assignment conversion")
      let nulls ← requireProof ((t.nullable || !v.val.nullable) = true)
        (unsupported "plpgsql_query_null" "This PL query expression can produce a NULL value")
      return ⟨.assignQuery dest v.property cast.down nulls.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .branchQuery q yes no next => do
    let v ← checkQueryValue fuel profile ctx locals q
    let boolean ← requireProof (v.val.base = .bool) (unsupported "plpgsql_condition_cast" "Query predicate needs a boolean conversion")
    let y ← checkProgram profile ctx fuel loops locals yes
    let n ← checkProgram profile ctx fuel loops locals no
    return ⟨.branchQuery v.property boolean.down y.down n.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .branch expr yes no next => do
    let value ← checkScalar fuel profile ctx locals expr
    if boolean : conditionFits true expr value.val then
      return ⟨.branch value.property boolean (← checkProgram profile (ctx.branchArm expr true) fuel loops locals yes).down
        (← checkProgram profile (ctx.branchArm expr false) fuel loops locals no).down (← checkProgram profile ctx fuel loops locals next).down⟩
    else throw (conditionFailure true expr)
  | fuel + 1, loops, locals, .diagnosticFields stacked entries next => do
    let nonempty ← requireProof (entries ≠ []) (invalid "plpgsql_diagnostic_items" "Expected at least one diagnostic item")
    let active ← requireProof (stacked = true → ctx.canReadDiagnostics = true)
      (unsupported "plpgsql_diagnostic_handler" "Stacked diagnostics require an active exception")
    if !entries.all (fun e => diagnosticArea stacked e.2) then
      throw (invalid "plpgsql_diagnostic_area" "This item belongs to a different diagnostics area")
    for ((n,f),_) in entries do
      match writableTarget ctx locals n f with
      | .error .missingField => throw (invalid "postgresql.42703" "The target record has no such field")
      | .error .unknownRecord => if unknownQualifier ctx locals n then throw (invalid "postgresql.42601" "Unknown qualified diagnostics target")
      | .error .unknownVariable => throw (missingScalarTarget ctx n (invalid "postgresql.42601" "Unknown diagnostics target"))
      | .error .constant => throw (invalid "postgresql.22005" "The diagnostics target is declared CONSTANT")
      | _ => pure ()
    let entriesValid ← requireProof (entries.all (diagnosticFieldAssignment ctx locals stacked) = true)
      (unsupported "plpgsql_diagnostic_target" "A diagnostic target requires a writable scalar or record field and an applicable assignment conversion")
    return ⟨.diagnosticFields nonempty.down active.down entriesValid.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .forEachTargets label targets slice array body next => do
    match shape : targets with
    | [(n,f)] =>
      match bound : writableTarget ctx locals n f with
      | .error .missingField => throw (invalid "postgresql.42703" "The target record has no such field")
      | .error .constant => throw (invalid "postgresql.22005" "The FOREACH target is declared CONSTANT")
      | .error _ => throw (unsupported "plpgsql_foreach_target" "FOREACH requires a writable scalar or record field")
      | .ok dest =>
        let value ← checkScalar fuel profile ctx locals array
        match atype : value.val with
        | some ⟨.array elem, _⟩ =>
          let assign ← requireProof (foreachFits slice elem ⟨n,dest,false,none⟩ = true)
            (unsupported "plpgsql_foreach_assignment" "The array element or slice needs a supported writable target")
          let inside ← checkProgram profile ctx fuel (label :: loops) locals body
          let rest ← checkProgram profile ctx fuel loops locals next
          return ⟨shape ▸ .forEachTarget bound (atype ▸ value.property) assign.down inside.down rest.down⟩
        | _ => throw (unsupported "plpgsql_foreach_array" "Expected an array-valued FOREACH input")
    | _ =>
      match hs : slice, ha : array, descriptor : ctx.arrayElement? locals with
      | 0, .parameter (.numbered 1), some cols =>
        let writes ← checkFieldDestinations ctx locals true targets cols
        let inside ← checkProgram profile ctx fuel (label :: loops) locals body
        let rest ← checkProgram profile ctx fuel loops locals next
        return ⟨hs ▸ ha ▸ .forEachTargetList descriptor writes.down inside.down rest.down⟩
      | _, _, _ => throw (unsupported "plpgsql_foreach_rows" "Supply a concrete composite array argument for the target list")
  | fuel + 1, loops, locals, .diagnostics stacked entries next => do
    let nonempty ← requireProof (entries ≠ []) (invalid "plpgsql_diagnostic_items" "Expected at least one diagnostic item")
    let active ← requireProof (stacked = true → ctx.canReadDiagnostics = true)
      (unsupported "plpgsql_diagnostic_handler" "Stacked diagnostics require an active exception")
    if !entries.all (fun e => diagnosticArea stacked e.2) then
      throw (invalid "plpgsql_diagnostic_area" "This item belongs to a different diagnostics area")
    if entries.any (fun (n,_) => (locals.find? (·.name == n)).isNone && !ctx.special n) then
      throw (invalid "postgresql.42601" "Unknown diagnostics target")
    let entriesValid ← requireProof (entries.all (diagnosticAssignment locals stacked) = true)
      (unsupported "plpgsql_diagnostic_target" "The diagnostic target must be writable with a supported assignment conversion")
    return ⟨.diagnostics nonempty.down active.down entriesValid.down (← checkProgram profile ctx fuel loops locals next).down⟩
  | fuel + 1, loops, locals, .forEach label first slice array body next (second :: others) => do
    match hs : slice, ha : array, descriptor : ctx.arrayElement? locals with
    | 0, .parameter (.numbered 1), some cols =>
      let targets ← checkRowTargets ctx locals true cols (first :: second :: others)
      let inside ← checkProgram profile ctx fuel (label :: loops) locals body
      let rest ← checkProgram profile ctx fuel loops locals next
      return ⟨hs ▸ ha ▸ .forEachFields descriptor targets.down inside.down rest.down⟩
    | _, _, _ => throw (unsupported "plpgsql_foreach_rows" "Supply a concrete composite array argument for this element-wise target list")
  | fuel + 1, loops, locals, .forEach label name slice array body next [] => do
    match ht : locals.find? (·.name == name) with
    | none =>
      if ctx.mutableRows.lookup name == some true then
        throw (unsupported "plpgsql_foreach_record" "The declared row target needs element values and a matching descriptor")
      throw (missingScalarTarget ctx name (invalid "plpgsql_foreach_target" "FOREACH refers to an undeclared variable"))
    | some dest =>
      let value ← checkScalar fuel profile ctx locals array
      match atype : value.val with
      | some ⟨.array elem, _⟩ =>
        let assign ← requireProof (foreachFits slice elem dest = true)
          (unsupported "plpgsql_foreach_assignment" "The array element or slice needs a supported writable target")
        let inside ← checkProgram profile ctx fuel (label :: loops) locals body
        let rest ← checkProgram profile ctx fuel loops locals next
        return ⟨.forEach ht (atype ▸ value.property) assign.down inside.down rest.down⟩
      | _ => throw (unsupported "plpgsql_foreach_array" "Expected an array-valued FOREACH input")
  | fuel + 1, loops, locals, .forRange label indexName _reverse first last step body next => do
    let name ← requireProof (localNameValid indexName = true) (invalid "plpgsql_loop_variable" "Invalid integer FOR variable name")
    let firstBound ← checkValue fuel profile ctx locals ⟨.int32, true⟩ first
    let lastBound ← checkValue fuel profile ctx locals ⟨.int32, true⟩ last
    let stride : PLift (RangeStep profile ctx locals step) ← match h : step with
      | none => pure ⟨h.symm ▸ .omitted⟩
      | some e => do pure ⟨h.symm ▸ .explicit (← checkValue fuel profile ctx locals ⟨.int32, true⟩ e).down⟩
    let inside ← checkProgram profile (ctx.enterRange label indexName) fuel (label :: loops) (rangeLocals locals indexName) body
    let rest ← checkProgram profile ctx fuel loops locals next
    return ⟨.forRange name.down firstBound.down lastBound.down stride.down inside.down rest.down⟩
  | fuel + 1, loops, locals, .loopStmt label condition body next => do
    let guard ← checkGuard true fuel profile ctx locals condition
    let inside ← checkProgram profile ctx fuel (label :: loops) locals body
    let rest ← checkProgram profile ctx fuel loops locals next
    return ⟨.loopStmt guard.down inside.down rest.down⟩
  | fuel + 1, loops, locals, .transfer kind target condition next => do
    match binding : loopTarget? loops target with
    | some _ =>
      let guard ← checkGuard true fuel profile ctx locals condition
      return ⟨.transfer binding guard.down (← checkProgram profile ctx fuel loops locals next).down⟩
    | none =>
      match k : kind, t : target with
      | false, some label =>
        if visible : ctx.blockLabels.contains label = true then
          let guard ← checkGuard true fuel profile ctx locals condition
          return ⟨k ▸ t ▸ .exitBlock visible guard.down (← checkProgram profile ctx fuel loops locals next).down⟩
      | _, _ => pure ()
      if !kind && target.isSome && (target == ctx.label || target == some "inline_code_block") then
        throw (unsupported "plpgsql_block_exit" "EXIT targeting the outer procedural block needs block-label rules")
      else throw (invalid "plpgsql_loop_target" "The jump has no matching enclosing loop")

private def strictWidthFailure? (profile : Profile) (ctx : Context) (fuel : Nat)
    (locals : Locals) (body : PLProgram) : Option (PLift (StrictWidthFailure profile ctx locals body)) := do
  if h : ctx.strictMultiAssignment = true ∧ (locals == initialLocals) = true ∧ singletonMismatch body = true then
    let ordinary := {ctx with strictMultiAssignment := false}
    let bound ← (checkProgram profile (ordinary.entryContext body) fuel [] locals body.core).toOption
    return ⟨⟨h.1,h.2.1,h.2.2,bound.down⟩⟩
  none

def checkCompiled (profile : Profile) (ctx : Context) (fuel : Nat) (locals : Locals) (body : PLProgram) :
    Except Failure (PLift (Compiled profile ctx locals body)) := do
  match checkProgram profile (ctx.entryContext body) fuel [] locals body.core with
  | .error (.unsupported d) =>
    if d.code == "plpgsql_into_width" && (strictWidthFailure? profile ctx fuel locals body).isSome then
      throw (invalid "postgresql.42804" "The singleton SELECT and its target list differ in width under strict_multi_assignment")
    if !ctx.canReadDiagnostics && (d.code == "plpgsql_rethrow" || d.code == "plpgsql_diagnostic_handler") &&
        needsActiveError locals body.core then
      throw (invalid "postgresql.0Z002" "This statement requires an active exception handler on entry")
    throw (.unsupported d)
  | .error reason => throw reason
  | .ok checked =>
    if ctx.needsReturn && ctx.result.isSome && !ctx.canReadDiagnostics && (caughtFallthrough body.core).isSome then
      throw (invalid "postgresql.2F005" "The first matching exception handler completes without a scalar RETURN")
    if ctx.needsReturn && ctx.result.isSome && (directFallthrough body.core).isSome then
      throw (invalid "postgresql.2F005" "Control reaches the end of this scalar function without RETURN")
    if ctx.needsReturn && locals == ctx.entryLocals && (initialFoundFallthrough body.core).isSome then
      throw (invalid "postgresql.2F005" "FOUND starts false and the selected path finishes without RETURN")
    return checked

def check (profile : Profile) (fuel : Nat) (body : PLProgram) (catalog : Catalog := []) (caller : Caller := {}) :
    Except Failure (PLift (Certificate profile body catalog caller)) := do
  let ⟨env⟩ ← checkEnvironment profile catalog []
  return ⟨⟨env.wellFormed, env.collations, env.supported,
    (← checkCompiled profile (caller.anonymous catalog) fuel initialLocals body).down⟩⟩

/-- The missing witness concerns the RETURNING column. Establish the
declarations and underlying INSERT first, then leave the continuation
and the enclosing block for the ordinary checker on the supplied facts. -/
structure HeapReview (profile : Profile) (outer : Context) (body : PLProgram) where
  declarations : List PLDeclaration
  insert : Insert
  into : Bool × List Name
  rest : PLProgram
  shape : body = .declared declarations
    (.loopStmt none none (.mutation (.insert insert) (some into) rest) .done) .done
  ctx : Context
  locals : Locals
  declared : BlockDeclarations profile outer initialLocals [] declarations ctx locals
  base : MutationValid profile ctx locals (.insert {insert with returning := []}) []
  absent : ctx.heaps = []
  target : HeapTarget
  selected : heapTarget? {ctx with heaps := []} locals insert = some target

theorem HeapReview.discharge {profile outer body} (c : HeapReview profile outer body)
    {facts : List HeapRelation} (witness : c.target.supports facts = true)
    : MutationValid profile {c.ctx with heaps := facts} c.locals (.insert c.insert) [c.target.column] := by
  apply MutationValid.returningTid ((returningTid_iff c.selected facts).mpr witness)
  cases c.base with
  | checked target exactSlots source plain other binding analysis =>
    exact .checked target exactSlots source plain other binding analysis

def heapReview? (profile : Profile) (outer : Context) (body : PLProgram) :
    Option (HeapReview profile outer body) := do
  match shape : body with
  | .declared ds (.loopStmt none none (.mutation (.insert i) (some dest) rest) .done) .done =>
    let env ← (checkBlockDeclarations profile 1023 outer initialLocals [] ds).toOption
    let write ← (checkMutationBase 1019 profile env.val.1 env.val.2 (.insert {i with returning := []})).toOption
    if empty : write.val = [] ∧ env.val.1.heaps = [] then
      match selected : heapTarget? {env.val.1 with heaps := []} env.val.2 i with
      | some t => return ⟨ds,i,dest,rest,shape,env.val.1,env.val.2,env.property,
          empty.1 ▸ write.property,empty.2,t,selected⟩
      | none => none
    else none
  | _ => none

def HeapReview.report {profile outer body} (c : HeapReview profile outer body) : Lean.Json :=
  Lean.Json.mkObj [
    ("kind","heap-returning"),("stage","insert-returning"),
    ("schema",Lean.toJson c.target.schema),("table",Lean.toJson c.target.name),
    ("column","ctid"),("outputLabel",Lean.toJson c.target.label),("type","tid"),
    ("conditions",Lean.toJson ["The lexical declarations and INSERT without RETURNING type check. The caller must supply the physical heap identity for the bound table."]),
    ("obligations",Lean.toJson ["plpgsqlHeaps must contain one record for this schema and name with kind r, accessMethod heap and a unique nonzero 32-bit OID.",
      "Recheck the full block after supplying the catalog. Tuple locations, loop termination and writes are execution conditions."])]

end SQLean.PLpgSQL
