import SQLean.SelectContract.Spec

/-! Projection rules for PostgreSQL ranking and aggregate window functions.
Window keys resolve in the query input namespace. The frame rules select the
offset type using the frame mode and stock ordering support functions. -/
namespace SQLean.WindowContract
open Advanced SelectContract

def profileName := "sqlean-pg16-window-v0.1"

def direct : Advanced.SelectItem → Bool
  | .expression (.rowNumber _) _ | .expression (.pgScalar (.windowed _) _) _ => true
  | _ => false

def needsBinding (q : Advanced.Query) : Bool := match q.body with
  | .namedWindows .. => true
  | .select s => s.items.any (fun | .expression (.pgScalar (.appliedWindow _) _) _ => true | _ => false)
  | _ => false

def handles (q : Advanced.Query) : Bool :=
  match q.body with
  | .select s => s.items.any (fun | .expression (.pgScalar (.appliedWindow _) _) _ => true | i => direct i)
  | .namedWindows s ds _ => !NamedWindow.inert ds || s.items.any (fun
    | .expression (.pgScalar (.appliedWindow _) _) _ => true
    | i => direct i)
  | _ => false

def exactName (name : Name) : Bool :=
  !name.isEmpty && !name.toList.contains '\u0000' && name.utf8ByteSize < 64

/-- Window inputs after lookup and copying of an earlier named definition. -/
structure BoundWindow where
  partition : List WindowColumn
  sorting : List WindowSort
  frame : Option WindowFrame
  offsets : List Advanced.Expr
  deriving Repr, Inhabited

inductive BindingIssue where | sql (code : String) | outside (detail : String)
abbrev BindResult := Except BindingIssue
abbrev WindowBindings := List (Name × BoundWindow)

private def inputKey : Advanced.Expr → BindResult WindowColumn
  | .column qualifier name schema => return ⟨name,qualifier,schema⟩
  | _ => throw (.outside "window key expressions requiring a computed sort operator")

private def findWindow (env : WindowBindings) (n : Name) : BindResult BoundWindow := do
  let some (_,w) := env.find? (·.1 == n) | throw (.sql "42704")
  return w

private def copyWindow (env : WindowBindings) (s : WindowSpecification) (args : List Advanced.Expr) :
    BindResult BoundWindow := do
  unless s.arity == args.length do throw (.outside "window operand count")
  let partition ← (args.take s.partitionCount).mapM inputKey
  let tail := args.drop s.partitionCount
  let keys ← (tail.take s.ordering.length).mapM inputKey
  unless s.ordering.all (fun o => o.direction.stock) do throw (.outside "window ordering operator membership")
  let sorting := s.ordering.zipWith (fun o k => WindowSort.mk k o.descending o.nullsFirst) keys
  let offsets := tail.drop s.ordering.length
  if let some n := s.inherited then
    let parent ← findWindow env n
    if parent.frame.isSome || !partition.isEmpty || (!parent.sorting.isEmpty && !sorting.isEmpty) then
      throw (.sql "42P20")
    return ⟨parent.partition,if sorting.isEmpty then parent.sorting else sorting,s.frame,offsets⟩
  return ⟨partition,sorting,s.frame,offsets⟩

private def bindDefinitions (defs : List NamedWindow) (args : List Advanced.Expr) : BindResult WindowBindings := do
  let mut env := []
  let mut remaining := args
  for d in defs do
    if !exactName d.name then throw (.outside "normalized window name")
    if env.any (fun p => p.1 == d.name) then throw (.sql "42P20")
    let len := d.specification.arity
    let w ← copyWindow env d.specification (remaining.take len)
    env := env ++ [(d.name,w)]
    remaining := remaining.drop len
  unless remaining.isEmpty do throw (.outside "window operand count")
  return env

private def windowExpression (w : BoundWindow) (fn : WindowFn) (qualified : Bool)
    (inputs filter : List Advanced.Expr) : Advanced.Expr :=
  let keys : RowNumberWindow := ⟨w.partition,w.sorting,qualified⟩
  if fn == .rowNumber && w.frame.isNone && filter.isEmpty then .rowNumber keys
  else .pgScalar (.windowed ⟨fn,!filter.isEmpty,keys,w.frame⟩) (inputs ++ filter ++ w.offsets)

private def applyCall (w : BoundWindow) (call : Advanced.Expr) : BindResult Advanced.Expr := do
  let (base, filter) := match call with
    | .filteredAggregate f predicate => (f,[predicate])
    | _ => (call,[])
  match base with
  | .countAll => return windowExpression w .countStar false [] filter
  | .aggregate f a distinct => return windowExpression w (.aggregate f distinct) false [a] filter
  | .call names [] =>
    let qualified := names.length == 2 && names.head? == some "pg_catalog"
    unless names.length == 1 || qualified do throw (.outside "catalog-defined window function")
    let fn ← match names.getLastD "" with
      | "row_number" => pure WindowFn.rowNumber | "rank" => pure .rank | "dense_rank" => pure .denseRank
      | "percent_rank" => pure .percentRank | "cume_dist" => pure .cumeDist
      | _ => throw (.outside "catalog-defined window function")
    return windowExpression w fn qualified [] filter
  | _ => throw (.outside "window aggregate or callable signature")

private def bindItem (env : WindowBindings) : Advanced.SelectItem → BindResult Advanced.SelectItem
  | .expression (.pgScalar (.appliedWindow form) (call :: operands)) alias => do
    let w ← match form with
      | .reference n => do
        unless operands.isEmpty do throw (.outside "window reference operands")
        findWindow env n
      | .inline s => copyWindow env s operands
    return .expression (← applyCall w call) alias
  | other => return other

/-- Every declaration is checked, including declarations absent from the target list.
The probes type their partition, ordering and frame in the original input scope. -/
def resolvedQueries (q : Advanced.Query) : BindResult (Advanced.Query × List Advanced.Query) := do
  let (select,ds,es) ← match q.body with
    | .namedWindows s ds es => do
      if ds.isEmpty then throw (.outside "empty WINDOW clause")
      pure (s,ds,es)
    | .select s => pure (s,[],[])
    | _ => throw (.outside "named window query")
  let env ← bindDefinitions ds es
  let items ← select.items.mapM (bindItem env)
  let probes := env.map fun (_,w) =>
    {q with body := .select {select with items := [.expression (windowExpression w .rowNumber false [] [])]}}
  return ({q with body := .select {select with items}},probes)

def keyNameSupported (key : WindowColumn) : Bool :=
  exactName key.name && key.schema.all exactName && key.qualifier.all exactName

def keyExpr (c : WindowColumn) : Advanced.Expr := .column c.qualifier c.name c.schema

def keys (w : RowNumberWindow) : List WindowColumn := w.partitionBy ++ w.orderBy.map (·.column)

/-- Every registered orderable scalar also has the equality needed for
partitioning. Restrict collatable keys to columns with a resolved identity. -/
def keyCollation (t : ExactType) (c : CollationDerivation) : Bool :=
  c.determinate && (!t.base.collatable || c.identity.isSome)

inductive KeysValid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) : List WindowColumn → Prop where
  | nil : KeysValid profile catalog params scope []
  | cons (name : keyNameSupported key = true)
      (typed : ExprValidCore (QueryValid profile catalog params) params [] scope (keyExpr key) (some t) [])
      (collation : ExprCollationValidCore (QueryValid profile catalog params) profile params [] scope
        (keyExpr key) (some t) c)
      (comparison : t.base.orderable = true) (determinate : keyCollation t c = true)
      (tail : KeysValid profile catalog params scope rest) :
      KeysValid profile catalog params scope (key :: rest)

inductive FrameError where
  | unsupported | window | feature | datatype | variable | overflow | distinctWindow
  deriving Repr, BEq, DecidableEq

def FrameError.sqlstate : FrameError → Option String
  | .unsupported => none | .window => some "42P20" | .feature | .distinctWindow => some "0A000"
  | .datatype => some "42804" | .variable => some "42P10"
  | .overflow => some "22003"

private def inRangeTypes : ScalarType → List ScalarType
  | .smallInt | .int32 => [.smallInt,.int32,.int64]
  | .int64 => [.int64] | .real | .doublePrecision => [.doublePrecision]
  | .numeric _ | .negativeScaleNumeric .. => [.numeric []]
  | .date | .time _ | .timeTZ _ | .timestamp _ | .timestampTZ _ | .interval _ | .intervalRange .. => [.interval []]
  | _ => []

/-- A SQL function parameter is a Param and can supply a frame offset. An input
    column is a Var and cannot. The surrounding judgment independently proves
    the expression resolves in its actual read namespace. -/
def offsetHasVariable (source : Scope) : Advanced.Expr → Option Bool
  | .literal _ | .decimal _ | .null | .parameter _ => some false
  | .column q n s => some ((source.columns q s).any fun c => c.name == n)
  | .cast a _ | .unary _ a => offsetHasVariable source a
  | .binary _ a b => return (← offsetHasVariable source a) || (← offsetHasVariable source b)
  | _ => none

private def offsetTarget (mode : WindowMode) (order : Option ScalarType) (input : ScalarInput) :
    Except FrameError ScalarType := do
  let candidates ← if mode == .range then do
      let some key := order | throw .window
      pure (inRangeTypes key)
    else pure [ScalarType.int64]
  if candidates.isEmpty then throw .feature
  match input with
  | .unknown _ =>
    let pref := (order.map ScalarType.unmodified).getD .int64
    return if candidates.contains pref then pref else candidates.headD .int64
  | .known t =>
    let base := t.base.unmodified
    if mode != .range then
      if base.numericRank.isSome then return .int64
      if base.isString || base == .bool || base == .interval [] then throw .datatype
      throw .unsupported
    if candidates.contains base then return base
    match candidates.filter (implicitCast base) with
    | [dest] => return dest
    | [] => if base matches .catalogAtom _ then throw .unsupported else throw .feature
    | _ => throw .unsupported

private def integerOffset (dest : ScalarType) (s : String) : Except FrameError Unit := do
  let some n := s.trimAscii.toString.toInt? | throw .unsupported
  let limit := match dest with | .smallInt => 32768 | .int32 => 2147483648 | _ => 9223372036854775808
  unless -limit ≤ n && n < limit do throw .overflow

private def frameOffsets (source : Scope) (mode : WindowMode) (order : Option ScalarType) :
    List Advanced.Expr → List ScalarInput → Except FrameError (List ScalarType)
  | [],[] => .ok []
  | e :: es,a :: args => do
    let target ← offsetTarget mode order a
    if a == .unknown false then
      let some s := pgStringLiteral e | throw .unsupported
      if [.smallInt,.int32,.int64].contains target then integerOffset target s
      else if target.numericRank.isSome && (s.trimAscii.toString.toInt?).any (fun n => n.natAbs ≤ 32767) then pure ()
      else throw .unsupported
    let some hasVar := offsetHasVariable source e | throw .unsupported
    if hasVar then throw .variable
    return target :: (← frameOffsets source mode order es args)
  | _,_ => .error .unsupported

private def windowType (w : WindowFn) (types : List ScalarInput) (collations : List CollationDerivation) :
    Except FrameError (ExactType × Option CollationId) := do
  match w with
  | .rowNumber | .rank | .denseRank | .countStar => return (⟨.int64,false⟩,none)
  | .percentRank | .cumeDist => return (⟨.doublePrecision,false⟩,none)
  | .aggregate fn distinct =>
    if distinct then throw .distinctWindow
    let some arg := types.head? | throw .unsupported
    if fn == .count then return (⟨.int64,false⟩,none)
    let some base := arg.base | throw .unsupported
    let some result := aggregateSignature fn base | throw .unsupported
    let derivation := result.collationResult (collations.headD .none)
    unless !result.collatable || (derivation.determinate && derivation.identity.isSome) do throw .unsupported
    return (⟨result,true⟩,derivation.identity)

structure FrameSelection where
  offsetTypes : List ScalarType
  column : OutputColumn
  deriving Repr, BEq, DecidableEq

def selectFrame (source readScope : Scope) (w : WindowApplication) (es : List Advanced.Expr)
    (types : List ExprType) (collations : List CollationDerivation) : Except FrameError FrameSelection := do
  unless es.length == w.arity && types.length == es.length && collations.length == es.length do throw .unsupported
  let inputs := scalarInputs es types
  let (result,collation) ← windowType w.function inputs collations
  if w.filtered then
    unless w.function matches .aggregate .. | .countStar do throw .feature
    match inputs[w.function.argCount]? with
    | some (.known t) => unless t.base == .bool do throw .datatype
    | some (.unknown true) => pure ()
    | _ => throw .unsupported
  let mut offsets := []
  if let some frame := w.frame then
    unless frame.legal do throw .window
    if frame.mode == .groups && w.window.orderBy.isEmpty then throw .window
    if frame.arity != 0 then
      let order ← if frame.mode == .range then do
          if w.window.orderBy.isEmpty then throw .window
          let [key] := w.window.orderBy | throw .unsupported
          let [col] := (readScope.columns key.column.qualifier key.column.schema).filter (fun c => c.name == key.column.name) | throw .unsupported
          pure (some col.type.base)
        else pure none
      let skip := w.function.argCount + (if w.filtered then 1 else 0)
      offsets ← frameOffsets source frame.mode order (es.drop skip) (inputs.drop skip)
  return ⟨offsets,⟨w.function.label,result,collation⟩⟩

structure FramedValid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (source readScope : Scope) (w : WindowApplication) (es : List Advanced.Expr)
    (result : OutputColumn) (uses : List Parameter) : Prop where
  keysValid : KeysValid profile catalog params readScope (keys w.window)
  derivation : ∃ types collations offsets, ExprListValid params readScope es types uses ∧
    ExprCollationListValid profile params readScope es types collations ∧
    selectFrame source readScope w es types collations = .ok ⟨offsets,result⟩

structure FramedRefuted (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (source readScope : Scope) (w : WindowApplication) (es : List Advanced.Expr) (state : String) : Prop where
  keysValid : KeysValid profile catalog params readScope (keys w.window)
  cause : ∃ types collations uses reason, ExprListValid params readScope es types uses ∧
    ExprCollationListValid profile params readScope es types collations ∧
    selectFrame source readScope w es types collations = .error reason ∧ reason.sqlstate = some state

def rowNumberColumn (alias : Option Name) : OutputColumn :=
  ⟨alias.getD "row_number", ⟨.int64, false⟩, none⟩

inductive ItemsValid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) : List Advanced.SelectItem → List OutputColumn → List Parameter → Prop where
  | nil : ItemsValid profile catalog params scope [] [] []
  | window (keysValid : KeysValid profile catalog params scope (keys w))
      (label : ∀ n ∈ alias, n ≠ "")
      (tail : ItemsValid profile catalog params scope items out uses) :
      ItemsValid profile catalog params scope (.expression (.rowNumber w) alias :: items)
        (rowNumberColumn alias :: out) uses
  | framed (checked : FramedValid profile catalog params scope scope w es result uses)
      (label : ∀ n ∈ alias, n ≠ "")
      (tail : ItemsValid profile catalog params scope items out otherUses) :
      ItemsValid profile catalog params scope (.expression (.pgScalar (.windowed w) es) alias :: items)
        ({result with name := alias.getD result.name} :: out) (uses ++ otherUses)
  | ordinary (notWindow : direct item = false)
      (head : ItemsValidCore (QueryValid profile catalog params) profile params [] scope [item] cols uses)
      (tail : ItemsValid profile catalog params scope items out restUses) :
      ItemsValid profile catalog params scope (item :: items) (cols ++ out) (uses ++ restUses)

inductive Valid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) :
    Advanced.Query → List OutputColumn → Prop where
  | plain (wellFormed : WellFormedEnvironment catalog params) (collations : CollationEnvironment profile catalog)
      (supported : SupportedEnvironment catalog params)
      (hasWindow : items.any direct = true)
      (source : SourceValid profile catalog params [] src scope sourceUses)
      (columns : ItemsValid profile catalog params scope items out itemUses)
      (labels : out.all (fun col => exactName col.name) = true)
      (predicate : PredicateValidCore (QueryValid profile catalog params) profile params [] scope whereClause condUses)
      (order : ParameterOrder (itemUses ++ sourceUses ++ condUses)) :
      Valid profile catalog params ⟨.select ⟨items, src, whereClause, [], none, false, []⟩,
        [], false, [], none, none, [], false⟩ out

  | named (binding : resolvedQueries q = .ok (child,probes))
      (result : Valid profile catalog params child out)
      (entries : List (Advanced.Query × List OutputColumn)) (listed : entries.map Prod.fst = probes)
      (declarations : ∀ e ∈ entries, Valid profile catalog params e.1 e.2) :
      Valid profile catalog params q out
  | plainNamed (binding : resolvedQueries q = .ok (child,probes))
      (result : SelectValid profile catalog params child out)
      (entries : List (Advanced.Query × List OutputColumn)) (listed : entries.map Prod.fst = probes)
      (declarations : ∀ e ∈ entries, Valid profile catalog params e.1 e.2) :
      Valid profile catalog params q out

structure Certificate (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) where
  output : List OutputColumn
  valid : Valid profile catalog params q output

end SQLean.WindowContract
