import SQLean.AggregateContract.Checker
import SQLean.RenderContract.Admissibility
import SQLean.WindowContract.Spec
import SQLean.SelectContract.Checker

namespace SQLean.WindowContract
open Advanced SelectContract

def checkKeys (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) : (fuel : Nat) → (list : List WindowColumn) →
    Except Failure (PLift (KeysValid profile catalog params scope list))
  | _, [] => .ok ⟨.nil⟩
  | 0, _ :: _ => .error exhausted
  | n + 1, key :: rest => do
    let name ← if h : keyNameSupported key then pure (PLift.up h)
      else throw (unsupported "window_key_name" "Window key identifiers require PostgreSQL name normalization")
    let value ← checkCompleteExprCore _ [] (checkExpressionSubquery (n + 1) profile catalog params [])
      (n + 1) profile params scope (keyExpr key)
    match concrete : value.type with
    | none => throw (unsupported "window_key_type" "Window keys require a concrete input column")
    | some t =>
      if cmp : t.base.orderable then
        if coll : keyCollation t value.derivation then
          if uses : value.uses = [] then
            return ⟨.cons name.down (concrete ▸ uses ▸ value.valid) (concrete ▸ value.collationValid) cmp coll
              (← checkKeys profile catalog params scope n rest).down⟩
          else throw (unsupported "window_key" "Window keys must be input column references")
        else throw (unsupported "window_collation" "Window comparison needs a resolved key collation")
      else throw (operatorFailure [some t] false "window_comparison" "Window key has no supported comparison operator")

private def frameDiagnostic (_refuted : FramedRefuted profile catalog params source readScope w es state) : Failure :=
  invalid ("postgresql." ++ state) "PostgreSQL rejects the window frame, offset or aggregate modifiers"

def checkFramed (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (source readScope : Scope) (fuel : Nat) (w : WindowApplication) (es : List Advanced.Expr) :
    Except Failure ((c : OutputColumn) × {uses // FramedValid profile catalog params source readScope w es c uses}) := do
  let keyProof ← checkKeys profile catalog params readScope fuel (keys w.window)
  let typed ← checkExprList fuel params readScope es
  let colls ← checkCollationList fuel profile params readScope es
  if equal : colls.types = typed.types then
    let states := equal ▸ colls.valid
    match selected : selectFrame source readScope w es typed.types colls.derivations with
    | .ok choice => return ⟨choice.column,typed.uses,⟨keyProof.down,⟨_,_,choice.offsetTypes,typed.valid,states,selected⟩⟩⟩
    | .error cause => match status : cause.sqlstate with
      | some _ => throw (frameDiagnostic (FramedRefuted.mk keyProof.down ⟨_,_,_,_,typed.valid,states,selected,status⟩))
      | none => throw (unsupported "window_frame" "This frame requires further key, operator, coercion or variable-scope rules")
  else throw (unsupported "window_frame_input" "Window operands require a consistent type and collation derivation")

private def compoundGap := unsupported "window_expression"
  "This use of a window result needs an additional operator, coercion or collation rule"

private def checkArm (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (source readScope : Scope) : (fuel : Nat) → (e : Advanced.Expr) →
    Except Failure ((t : ScalarInput) × {uses // ResultArm p catalog params source readScope e t uses})
  | 0, _ => throw exhausted
  | n+1, e => do
    unless windowTerm e do
      let a ← checkCompleteExpr (n+1) p params readScope e
      if bare : scalarInput e a.type == .unknown false → (pgStringLiteral e).isSome = true then
        return ⟨_,_,.scalar a.valid bare a.collationValid⟩
      throw compoundGap
    match h : e with
    | .rowNumber w =>
      let cols ← checkKeys p catalog params readScope (n+1) (keys w)
      return ⟨_,[],h.symm ▸ ResultArm.row cols.down⟩
    | .pgScalar (.windowed w) es =>
      let ⟨_,uses,checked⟩ ← checkFramed p catalog params source readScope (n+1) w es
      return ⟨_,uses,h.symm ▸ ResultArm.framed checked⟩
    | .binary op a b =>
      let ⟨.known ta,lhs⟩ ← checkArm p catalog params source readScope n a | throw compoundGap
      let ⟨.known tb,rhs⟩ ← checkArm p catalog params source readScope n b | throw compoundGap
      if numeric : ta.base.numericRank.isSome && tb.base.numericRank.isSome then
        match sig : binarySignature op (some ta) (some tb) with
        | some (some _) => return ⟨_,_,h.symm ▸ ResultArm.binary lhs.property rhs.property numeric sig⟩
        | _ => throw compoundGap
      throw compoundGap
    | .cast a target =>
      let ⟨.known t,arg⟩ ← checkArm p catalog params source readScope n a | throw compoundGap
      if numeric : t.base.numericRank.isSome then
        if decl : DataTypeWellFormed target then
          match ty : transientType target with
          | some base =>
            if allowed : base.numericRank.isSome || base.isString then
              return ⟨_,_,h.symm ▸ ResultArm.cast arg.property numeric decl ty allowed⟩
            throw compoundGap
          | none => throw compoundGap
      throw compoundGap
    | _ => throw compoundGap

private def checkArmList (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (source readScope : Scope) : (fuel : Nat) → (es : List Advanced.Expr) →
    Except Failure ((ts : List ScalarInput) × {uses // ArmList p catalog params source readScope es ts uses})
  | _, [] => return ⟨[],[],.nil⟩
  | 0, _ => throw exhausted
  | n+1, e :: es => do
    let ⟨t,a⟩ ← checkArm p catalog params source readScope (n+1) e
    let ⟨ts,tail⟩ ← checkArmList p catalog params source readScope n es
    return ⟨t :: ts,_,.cons a.property tail.property⟩

private def checkWhen (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (source readScope : Scope) (fuel : Nat) (e : Advanced.Expr) :
    Except Failure {uses // WhenValid p catalog params source readScope e uses} := do
  let mismatch := invalid "postgresql.42804" "CASE WHEN requires a Boolean condition"
  if windowTerm e then
    let ⟨.known t,a⟩ ← checkArm p catalog params source readScope fuel e | throw compoundGap
    if boolean : t.base = .bool then return ⟨_,.comparison a.property boolean⟩
    if t.base.numericRank.isSome then throw mismatch
    throw compoundGap
  let cond ← (checkPredicateCore NoSubqueries [] noSubqueryChecker fuel p params readScope (some e)).mapError fun
    | .invalid d => if d.code == "predicate_type" then mismatch else .invalid d
    | other => other
  return ⟨_,.scalar cond.property⟩

private def checkArms (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (source readScope : Scope) : (fuel : Nat) → (arms : List (Advanced.Expr × Advanced.Expr)) →
    Except Failure ((ts : List ScalarInput) × {uses // CaseArms p catalog params source readScope arms ts uses})
  | _, [] => return ⟨[],[],.nil⟩
  | 0, _ => throw exhausted
  | n+1, (guardExpr,e) :: rest => do
    let cond ← checkWhen p catalog params source readScope (n+1) guardExpr
    let ⟨t,arm⟩ ← checkArm p catalog params source readScope (n+1) e
    let ⟨ts,tail⟩ ← checkArms p catalog params source readScope n rest
    return ⟨t :: ts,_,.cons cond.property arm.property tail.property⟩

private def mixed (_ : Incompatible inputs) : Failure :=
  invalid "postgresql.42804" "A common type cannot match numeric and Boolean inputs"

private def commonFailure (ts : List ScalarInput) : Failure := Id.run do
  if number : ts.any (fun i => i.base.any (·.numericRank.isSome)) then
    if boolean : ts.any (fun i => i.base == some .bool) then return mixed ⟨number,boolean⟩
  return compoundGap

def checkCompound (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (source readScope : Scope) (fuel : Nat) (item : Advanced.SelectItem) :
    Except Failure ((c : OutputColumn) × {uses // CompoundValid p catalog params source readScope item c uses}) := do
  match form : item with
  | .expression (.caseExpr none branches other) alias =>
    if present : searchedWindow (.caseExpr none branches other) then
      let ⟨ts,arms⟩ ← checkArms p catalog params source readScope fuel branches
      let ⟨fallback,alt⟩ ← checkArm p catalog params source readScope fuel (other.getD .null)
      match common : conditionalBase (fallback :: ts) with
      | none => throw (commonFailure (fallback :: ts))
      | some target =>
        if numeric : target.numericRank.isSome then
          let inputs ← checkLiteralInputs (commonLiteralInputs target
            (other.bind pgStringLiteral :: branches.map (fun b => pgStringLiteral b.2)))
          if label : exactName (outputName (.caseExpr none branches other) alias) then
            return ⟨_,_,form.symm ▸ CompoundValid.searched present arms.property alt.property common
              numeric inputs.property label⟩
        throw compoundGap
    throw compoundGap
  | .expression (.coalesce es) alias =>
    if present : es.any windowTerm then
      let ⟨ts,inputs⟩ ← checkArmList p catalog params source readScope fuel es
      match sig : coalesceSignature ts with
      | some result =>
        if numeric : result.base.numericRank.isSome then
          let literals ← checkLiteralInputs (commonLiteralInputs result.base (es.map pgStringLiteral))
          if label : exactName (outputName (.coalesce es) alias) then
            return ⟨_,_,form.symm ▸ CompoundValid.coalesce present inputs.property sig numeric literals.property label⟩
        throw compoundGap
      | none => throw (commonFailure ts)
    throw compoundGap
  | .expression e alias =>
    if shape : compoundTerm e then
      let ⟨.known t,typed⟩ ← checkArm p catalog params source readScope fuel e | throw compoundGap
      if label : exactName (outputName e alias) then
        return ⟨⟨_,t,_⟩,_,form.symm ▸ CompoundValid.expression shape typed.property label⟩
    throw compoundGap
  | _ => throw compoundGap

private def positionalFailure (_ : PositionalRefuted p params scope spec call operands state) : Failure :=
  invalid ("postgresql." ++ state) "The stock window signature cannot accept these arguments"

def checkStock (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : Scope) (fuel : Nat) (spec : WindowSpecification) (call : Advanced.Expr)
    (operands : List Advanced.Expr) : Except Failure
      ((c : OutputColumn) × {uses // StockValid p catalog params scope spec call operands c uses}) := do
  let gap := unsupported "window_signature" "The window function needs an additional stock signature or resolved collation"
  match bound : stockCall spec call operands with
  | none => throw gap
  | some a =>
    let typed ← checkExprList fuel params scope a.args
    let colls ← checkCollationList fuel p params scope a.args
    if eq : colls.types = typed.types then
      match problem : positionalError? a typed.types with
      | none => pure ()
      | some _ => throw (positionalFailure (PositionalRefuted.mk
          ⟨a,_,_,_,bound,typed.valid,eq ▸ colls.valid,problem⟩))
      match resolved : stockResult a typed.types colls.derivations with
      | none => throw gap
      | some column =>
        let ⟨probe,uses,frame⟩ ← checkFramed p catalog params scope scope fuel a.frame a.offsets
        return ⟨column,typed.uses ++ uses,⟨a,probe,uses,typed.uses,_,_,bound,typed.valid,
          eq ▸ colls.valid,resolved,frame,rfl⟩⟩
    else throw gap

private def checkFunction? (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : Scope) (fuel : Nat) (call : Advanced.Expr) :
    Option {col // ComputedFunction p catalog params scope call col} := do
  match found : rankingResult call with
  | some col => return ⟨col,.ranking found⟩
  | none => pure ()
  if shape : jsonWindow call then
    let ⟨col,uses,checked⟩ ← (AggregateContract.checkValue p catalog params scope [] fuel call).toOption
    if noUses : uses = [] then return ⟨col,.json shape (noUses ▸ checked)⟩
    none
  match args : stockArgs call with
  | none => none
  | some (fn,es) =>
    let typed ← (checkExprList fuel params scope es).toOption
    let colls ← (checkCollationList fuel p params scope es).toOption
    if equal : colls.types = typed.types then
      if noUses : typed.uses = [] then
        match found : valueResult fn es typed.types colls.derivations with
        | none => none
        | some col => return ⟨col,.stock args (noUses ▸ typed.valid) (equal ▸ colls.valid) found⟩
    none

private def checkComputed? (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : Scope) (fuel : Nat) (spec : WindowSpecification) (call : Advanced.Expr)
    (operands : List Advanced.Expr) :
    Option {col // ComputedValid p catalog params scope spec call operands col} := do
  guard (stockCall spec call operands).isNone
  match parts : operands with
  | [] => none
  | key :: offsets =>
    if allowed : computedKey key then
      let ⟨col,fn⟩ ← checkFunction? p catalog params scope fuel call
      let value ← (checkCompleteExprCore _ [] (checkExpressionSubquery fuel p catalog params [])
        fuel p params scope key).toOption
      match concrete : value.type with
      | none => none
      | some t =>
        if cmp : t.base.orderable then
          if coll : keyCollation t value.derivation then
            if uses : value.uses = [] then
              let typed ← (checkExprList fuel params scope offsets).toOption
              let colls ← (checkCollationList fuel p params scope offsets).toOption
              if equal : colls.types = typed.types then
                if noUses : typed.uses = [] then
                  match chosen : computedFrame scope spec t.base offsets typed.types with
                  | none => none
                  | some targets =>
                    return ⟨col,fn,⟨key,offsets,t,_,_,_,targets,parts,allowed,concrete ▸ uses ▸ value.valid,
                      concrete ▸ value.collationValid,cmp,coll,noUses ▸ typed.valid,equal ▸ colls.valid,chosen⟩⟩
        none
    none

private structure Projection (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) (items : List Advanced.SelectItem) where
  output : List OutputColumn
  uses : List Parameter
  valid : ItemsValid profile catalog params scope items output uses

private def checkItems (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) : (fuel : Nat) → (items : List Advanced.SelectItem) →
    Except Failure (Projection profile catalog params scope items)
  | _, [] => .ok ⟨[], [], .nil⟩
  | 0, _ :: _ => .error exhausted
  | n + 1, item :: rest => do
    if extendedTarget item then
      let ⟨c,head⟩ ← checkCompound profile catalog params scope scope (n+1) item
      let tail ← checkItems profile catalog params scope n rest
      return ⟨c :: tail.output,_,.conditional head.property tail.valid⟩
    if ordinary : direct item = false then
      let head ← checkReturningIn (n + 1) profile catalog params [] scope [item]
      let tail ← checkItems profile catalog params scope n rest
      return ⟨head.output ++ tail.output, head.uses ++ tail.uses, .ordinary ordinary head.valid tail.valid⟩
    else
      match eq : item with
      | .expression (.call path [.pgScalar (.windowed w) es,.literal (.text _format)]) alias =>
        if name : builtinName path = some "to_char" then
          if label : ∀ n ∈ alias, n ≠ "" then
            let ⟨col,uses,witness⟩ ← checkFramed profile catalog params scope scope (n+1) w es
            if numeric : col.type.base = .doublePrecision then
              let tail ← checkItems profile catalog params scope n rest
              return ⟨⟨alias.getD "to_char",⟨.text,col.type.nullable⟩,some .databaseDefault⟩ :: tail.output,
                uses ++ tail.uses,eq.symm ▸ .formatted name witness numeric label tail.valid⟩
        throw (unsupported "window_format" "Expected to_char(float8,text) over a checked window value")
      | .expression (.pgScalar (.windowed w) es) alias =>
        if label : ∀ n ∈ alias, n ≠ "" then
          let ⟨c,uses,witness⟩ ← checkFramed profile catalog params scope scope (n+1) w es
          let tail ← checkItems profile catalog params scope n rest
          return ⟨{c with name := alias.getD c.name} :: tail.output, uses ++ tail.uses,
            eq.symm ▸ .framed witness label tail.valid⟩
        else throw (invalid "empty_alias" "A projection alias must be nonempty")
      | .expression (.pgScalar (.appliedWindow (.inline spec)) (call :: operands)) alias =>
        if label : ∀ name ∈ alias, name ≠ "" then
          if let some ⟨c,proof⟩ := checkComputed? profile catalog params scope (n+1) spec call operands then
            let tail ← checkItems profile catalog params scope n rest
            return ⟨{c with name := alias.getD c.name} :: tail.output, tail.uses,
              eq.symm ▸ .computed proof label tail.valid⟩
          let ⟨c,uses,proof⟩ ← checkStock profile catalog params scope (n+1) spec call operands
          let tail ← checkItems profile catalog params scope n rest
          return ⟨{c with name := alias.getD c.name} :: tail.output, uses ++ tail.uses,
            eq.symm ▸ .stock proof label tail.valid⟩
        else throw (invalid "empty_alias" "A projection alias must be nonempty")
      | .expression (.rowNumber w) alias =>
        if label : ∀ name ∈ alias, name ≠ "" then
          let columns ← checkKeys profile catalog params scope (n + 1) (keys w)
          let tail ← checkItems profile catalog params scope n rest
          return ⟨rowNumberColumn alias :: tail.output, tail.uses, eq.symm ▸ .window columns.down label tail.valid⟩
        else throw (invalid "empty_alias" "A projection alias must be nonempty")
      | _ => throw (unsupported "window_projection" "Expected a direct window-function projection")

private def checkBase (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat := 1024) : Except Failure (Certificate profile catalog params q) := do
  if fuel = 0 then throw exhausted
  let _ ← (RenderContract.inspectQuery q).mapError (fun _ =>
    unsupported "window_representation" "Query fields must have an exact PostgreSQL representation")
  let ⟨env⟩ ← checkEnvironment profile catalog params
  let gap := unsupported "window_query" "This profile supports direct window-function projections in a plain SELECT with FROM and WHERE"
  match eq : q with
  | ⟨.select ⟨items, src, whereClause, [], none, false, []⟩, [], false, [], none, none, [], false⟩ =>
    if present : items.any direct then
      let source ← checkSource fuel profile catalog params [] src
      let columns ← checkItems profile catalog params source.scope fuel items
      let labels ← if h : columns.output.all (fun col => exactName col.name) then pure (PLift.up h)
        else throw (unsupported "window_label" "Projection labels require PostgreSQL identifier normalization")
      let predicate ← checkPredicateCore _ [] (checkExpressionSubquery fuel profile catalog params [])
        fuel profile params source.scope whereClause
      if ordered : ParameterOrder (columns.uses ++ source.uses ++ predicate.val) then
        return ⟨columns.output, eq.symm ▸ .plain env.wellFormed env.collations env.supported
          present source.valid columns.valid labels.down predicate.property ordered⟩
      else throw (invalid "parameter_notation" "Window queries must use a consistent parameter notation")
    else throw gap
  | _ => throw gap

private structure DeclarationResults (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (probes : List Advanced.Query) where
  entries : List (Advanced.Query × List OutputColumn)
  listed : entries.map Prod.fst = probes
  valid : ∀ e ∈ entries, Valid profile catalog params e.1 e.2

private def checkDeclarations (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (fuel : Nat) :
    (probes : List Advanced.Query) → Except Failure (DeclarationResults profile catalog params probes)
  | [] => return ⟨[],rfl,by simp⟩
  | p :: ps => do
    let cert ← checkBase profile catalog params p fuel
    let rest ← checkDeclarations profile catalog params fuel ps
    return ⟨(p,cert.output) :: rest.entries,by simp [rest.listed],by
      intro e member
      rcases List.mem_cons.mp member with h | h
      · subst e; exact cert.valid
      · exact rest.valid e h⟩

/-- Binding a positional window call can succeed before ORDER BY or LIMIT
has been checked. Its FROM clause still binds before any of those clauses. -/
private def positionalTarget : Advanced.SelectItem → Bool
  | .expression (.pgScalar (.appliedWindow _) (call :: _)) _ =>
    (stockArgs call).any fun (name,args) =>
      ["ntile","nth_value"].contains name || (["lead","lag"].contains name && args.length == 3)
  | _ => false

private def checkResolved (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat := 1024) : Except Failure (Certificate profile catalog params q) := do
  if fuel == 0 then throw exhausted
  if needsBinding q then
    match binding : resolvedQueries q with
    | .error (.sql code) => throw (invalid ("postgresql." ++ code) "Invalid window name or specification inheritance")
    | .error (.outside why) =>
      -- A window clause cannot supply a missing input relation. Defer if a
      -- WITH clause could supply that relation or the source needs more context.
      if q.ctes.isEmpty && !q.recursive then
        match q.body with
        | .select s | .namedWindows s .. =>
          if let .error (.invalid d) := checkSource fuel profile catalog params [] s.source then
            if d.code == "relation_binding" && !s.source.any needsSystemSource then throw (.invalid d)
        | _ => pure ()
      throw (unsupported "window.declarations" why)
    | .ok (child,probes) =>
      if let .select s := q.body then
        if q.ctes.isEmpty && !q.recursive && s.items.any positionalTarget && !s.source.any needsSystemSource then
          if let .error (.invalid d) := checkSource fuel profile catalog params [] s.source then
            if d.code == "relation_binding" then throw (.invalid d)
      let declarations ← checkDeclarations profile catalog params fuel probes
      if handles child then
        let cert ← checkBase profile catalog params child fuel
        return ⟨cert.output,.named binding cert.valid declarations.entries declarations.listed declarations.valid⟩
      let cert ← checkQuery profile catalog params child fuel
      return ⟨cert.output,.plainNamed binding cert.valid declarations.entries declarations.listed declarations.valid⟩
  checkBase profile catalog params q fuel

private def ordered? (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat) : Option (Certificate p catalog params q) := do
  match shape : orderedProjection? q with
  | none => none
  | some (s,child) =>
    if quiet : params = [] then
      let .ok _ := RenderContract.inspectQuery q | none
      let base ← (checkResolved p catalog params child fuel).toOption
      let src ← (checkSource fuel p catalog params [] s.source).toOption
      let orders ← (checkOrdersCore NoSubqueries [] noSubqueryChecker fuel p params
        src.scope s.items base.output false q.orderBy).toOption
      let colls ← (checkOrdersCollationCore NoSubqueries [] noSubqueryChecker fuel p params
        src.scope (knownColumns base.output) q.orderBy).toOption
      let page ← (checkPaginationBounds p params q fuel).toOption
      if fromNone : src.uses = [] then
        if sorting : orders.val = [] then
          if lim : page.limitUses = [] then
            if off : page.offsetUses = [] then
              return ⟨base.output,.ordered shape quiet base.valid (fromNone ▸ src.valid)
                (sorting ▸ orders.property) colls.property (by simpa only [lim,off] using page.valid)⟩
    none

private def derived? (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat) : Option (Certificate p catalog params q) := do
  match shape : windowSource? q with
  | none => none
  | some source =>
    if quiet : params = [] then
      let .ok _ := RenderContract.inspectQuery q | none
      let child ← (checkResolved p catalog params source.query fuel).toOption
      if aliases : ColumnAliasesValid source.columns child.output then
        let scope := source.scope child.output
        let cols ← (checkItems p catalog params scope fuel source.items).toOption
        let cond ← (checkPredicateCore _ [] (checkExpressionSubquery fuel p catalog params [])
          fuel p params scope source.predicate).toOption
        if labels : cols.output.all (fun c => exactName c.name) then
          if projected : cols.uses = [] then
            if filtered : cond.val = [] then
              return ⟨cols.output,.derived shape quiet child.valid aliases
                (projected ▸ cols.valid) labels (filtered ▸ cond.property)⟩
    none

private def checkParts? (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat) : Option (Certificate p catalog params q) := do
  match shape : temporalSeries? q with
  | some form =>
    let args ← (checkExprList fuel params .empty form.endpoints).toOption
    if resolved : temporalPair args.types then
      if noUses : args.uses = [] then
        let c ← (checkResolved p catalog params form.query fuel).toOption
        return ⟨c.output,.temporal shape (noUses ▸ args.valid) resolved c.valid⟩
    none
  | none => pure ()
  if noParams : params = [] then
    match shape : singleCte? q with
    | some child =>
      let c ← (checkResolved p catalog params child fuel).toOption
      return ⟨c.output,.singleCte shape noParams c.valid⟩
    | none => pure ()
    match shape : groupedParts? q with
    | none => none
    | some (key,aggs,ranking) =>
      let keyCert ← (checkQuery p catalog params key fuel).toOption
      let values ← (AggregateContract.check p catalog params aggs fuel).toOption
      let win ← (checkBase p catalog params ranking fuel).toOption
      match single : keyCert.output with
      | [col] =>
        return ⟨col :: (values.output ++ win.output),
          .grouped shape noParams (single ▸ keyCert.valid) values.valid win.valid⟩
      | _ => none
  none

private def stepRefutation? (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat) :
    Option {code // StepRefuted p catalog params q code} := do
  match shape : badStep? p q with
  | none => none
  | some (args,state) =>
    let ⟨env⟩ ← (checkEnvironment p catalog params).toOption
    let es ← (checkExprList fuel params .empty args).toOption
    if temporal : temporalPair es.types then
      if noUses : es.uses = [] then
        return ⟨state,⟨env.wellFormed,env.collations,env.supported,args,_,shape,noUses ▸ es.valid,temporal⟩⟩
    none

private def groupedRefutation? (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat) : Option (PLift (UngroupedRefuted p catalog params q)) := do
  if quiet : params = [] then
    match shape : groupedParts? q true with
    | none => none
    | some (key,aggs,ranking) =>
      let keyCert ← (checkQuery p catalog params key fuel).toOption
      let values ← (AggregateContract.check p catalog params aggs fuel).toOption
      let win ← (checkBase p catalog params ranking fuel).toOption
      match single : keyCert.output with
      | [col] => return ⟨⟨key,aggs,ranking,col,_,_,shape,quiet,single ▸ keyCert.valid,values.valid,win.valid⟩⟩
      | _ => none
  else none

private def offsetRefutation? (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat) : Option {code // OffsetRefuted p catalog params q code} := do
  match shape : offsetProbe? q with
  | none => none
  | some probe =>
    let projection ← (checkBase p catalog params probe.projection fuel).toOption
    let src ← (checkSource fuel p catalog params [] probe.source).toOption
    let args ← (checkExprList fuel params src.scope probe.offsets).toOption
    if quiet : src.uses = [] then
      if bound : args.uses = [] then
        match issue : probe.failure? src.scope args.types with
        | none => none
        | some code =>
          return ⟨code,⟨probe,_,_,_,shape,projection.valid,quiet ▸ src.valid,bound ▸ args.valid,issue⟩⟩
    none

private def temporalOffset? (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat) : Option {code // TemporalOffsetRefuted p catalog params q code} := do
  match shape : temporalSeries? q with
  | none => none
  | some form =>
    let args ← (checkExprList fuel params .empty form.endpoints).toOption
    if resolved : temporalPair args.types then
      if noUses : args.uses = [] then
        if stock : stockSeries p then
          let err ← offsetRefutation? p catalog params form.query fuel
          return ⟨err.val,⟨stock,form,_,shape,noUses ▸ args.valid,resolved,err.property⟩⟩
    none

private def arrayOrderRefutation? (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat) : Option (PLift (ArrayOrderRefuted p catalog params q)) := do
  match shape : arrayOrder? q with
  | none => none
  | some form =>
    let .ok _ := RenderContract.inspectQuery q | none
    let ⟨env⟩ ← (checkEnvironment p catalog params).toOption
    let src ← (checkSource fuel p catalog params [] form.source).toOption
    if absent : form.inputs.any (jsonArrayKey src.scope) then
      let predicate ← (checkPredicateCore _ [] (checkExpressionSubquery fuel p catalog params [])
        fuel p params src.scope form.predicate).toOption
      if ordered : ParameterOrder (src.uses ++ predicate.val) then
        let other ← (checkKeys p catalog params src.scope fuel
          (form.inputs.filter (fun k => !jsonArrayKey src.scope k))).toOption
        return ⟨⟨env.wellFormed,env.collations,env.supported,form,_,_,_,shape,src.valid,predicate.property,ordered,absent,other.down⟩⟩
    none

private def missingPredicate? (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat) : Option (PLift (MissingPredicate p catalog params q)) := do
  match shape : arrayOrder? q with
  | none => none
  | some form =>
    let .ok _ := RenderContract.inspectQuery q | none
    let ⟨env⟩ ← (checkEnvironment p catalog params).toOption
    let src ← (checkSource fuel p catalog params [] form.source).toOption
    if h : form.inputs.any (jsonArrayKey src.scope) then
      if absent : missingPredicate src.scope form.predicate then
        return ⟨⟨env.wellFormed,env.collations,env.supported,form,_,_,shape,src.valid,h,absent⟩⟩
    none

private def rankingProjection (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat) : Option (Certificate p catalog params q) := do
  match shape : rankingProjection? q with
  | none => none
  | some form =>
    let src ← (checkSource fuel p catalog params [] form.source).toOption
    let groups ← (checkKeys p catalog params src.scope fuel form.groups).toOption
    let child ← (checkBase p catalog params form.child fuel).toOption
    return ⟨child.output,.ranking shape src.valid groups.down child.valid⟩

private def clauseRefutation? (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat) : Option {code // ClauseRefuted p catalog params q code} := do
  match shape : prohibitedClause? q with
  | none => none
  | some (child,code) =>
    let args ← (checkBase p catalog params child fuel).toOption
    return ⟨code,⟨child,args.output,shape,args.valid⟩⟩

/-- The expanded checker has no precise result for these additional
clause and conversion cases. Route only certified decisions through the
window checker. A failed premise leaves the prior expanded path intact. -/
def refinesExpanded (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat) : Bool :=
  (match q.body with | .select s => s.items.any extendedTarget | _ => false) ||
  (derived? p catalog params q fuel).isSome || (ordered? p catalog params q fuel).isSome ||
  (rankingParts? q).any (fun form => !form.grouped && (form.source matches some (.table _ _ [] _))) ||
  (missingPredicate? p catalog params q fuel).isSome ||
  (arrayOrderRefutation? p catalog params q fuel).isSome ||
  (rankingProjection p catalog params q fuel).isSome ||
  (clauseRefutation? p catalog params q fuel).isSome ||
  (stepRefutation? p catalog params q fuel).isSome ||
  (offsetRefutation? p catalog params q fuel).isSome

structure NestedRefuted (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) : Prop where
  evidence : ∃ child out, nestedRanking? q = some child ∧ Valid p catalog params child out

private def nestingError (_proof : NestedRefuted p catalog params q) : Failure :=
  invalid "postgresql.42P20" "Window functions are not allowed in window definitions"

def check (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat := 1024) : Except Failure (Certificate profile catalog params q) := do
  if let some c := derived? profile catalog params q fuel then return c
  let result := checkResolved profile catalog params q fuel
  if let .error (.unsupported _) := result then
    if let some c := ordered? profile catalog params q fuel then return c
    if let some c := checkParts? profile catalog params q fuel then return c
    if let some _ := missingPredicate? profile catalog params q fuel then
      throw (invalid "postgresql.42703" "The bare column in the WHERE condition has no visible binding")
    if let some _ := arrayOrderRefutation? profile catalog params q fuel then
      throw (invalid "postgresql.42883" "The window key needs comparison support for every JSON array element")
    if let some c := rankingProjection profile catalog params q fuel then return c
    if let some e := clauseRefutation? profile catalog params q fuel then
      throw (invalid ("postgresql." ++ e.val) "Window projection conflicts with a WHERE, ORDER BY or locking clause")
    if let some e := stepRefutation? profile catalog params q fuel then
      throw (invalid ("postgresql." ++ e.val) "Invalid interval input for the temporal series step")
    if let some e := offsetRefutation? profile catalog params q fuel then
      throw (invalid ("postgresql." ++ e.val) "Frame offset cannot be converted to the selected type")
    if let some e := temporalOffset? profile catalog params q fuel then
      throw (invalid ("postgresql." ++ e.val) "Temporal series window has an invalid frame offset")
    if let some _ := groupedRefutation? profile catalog params q fuel then
      throw (invalid "postgresql.42803" "Window ordering references an ungrouped input column")
    match shape : nestedRanking? q with
    | some child =>
      if let .ok c := checkBase profile catalog params child fuel then
        throw (nestingError (NestedRefuted.mk ⟨child,c.output,shape,c.valid⟩))
    | none => pure ()
    if needsBinding q then
      if let .ok c := checkBase profile catalog params q fuel then return c
  result

/-- Compound targets and derived windows extend ordinary SELECT analysis.
Leave the ordinary source diagnostic in place if a source cannot bind. -/
def routes (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat) : Bool := Id.run do
  unless handles q do return false
  let .select s := q.body | return true
  if s.items.any (fun i => direct i && !extendedTarget i) then return true
  return match check p catalog params q fuel with
    | .error (.unsupported _) => false
    | .error (.invalid d) => d.code != "relation_binding"
    | _ => true

end SQLean.WindowContract
