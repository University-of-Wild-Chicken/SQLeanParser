import SQLean.AggregateContract.Spec
import SQLean.SelectContract.Spec

/-! Projection rules for PostgreSQL ranking and aggregate window functions.
Window keys resolve in the query input namespace. The frame rules select the
offset type using the frame mode and stock ordering support functions. -/
namespace SQLean.WindowContract
open Advanced SelectContract

def profileName := "sqlean-pg16-window-v0.1"

/-- The timestamp and timestamptz overloads of generate_series both take an
interval step. An unknown string can be given that type once the first two
arguments select the same temporal family. Check both endpoints before
inserting a typed input, and retain the original step for input validation. -/
structure TemporalSeries where
  endpoints : List Advanced.Expr
  query : Advanced.Query

def temporalSeries? (q : Advanced.Query) : Option TemporalSeries := do
  let .select sel := q.body | none
  let some (.rangeFunction (.call path [lo,hi,.literal (.text step)]) alias columns lateral ord) :=
    sel.source | none
  guard (builtinName path == some "generate_series" &&
    LiteralInput.classify (.interval []) step == .accepted)
  let args := [lo,hi,.cast (.literal (.text step)) ⟨.interval,[]⟩]
  let src := Advanced.From.rangeFunction (.call path args) alias columns lateral ord
  return ⟨[lo,hi],{q with body := .select {sel with source := some src}}⟩

def temporalPair : List ExprType → Bool
  | [some a,some b] => a.base.unmodified == b.base.unmodified &&
      [ScalarType.timestamp [],.timestampTZ []].contains a.base.unmodified
  | _ => false

/-- An explicitly supplied competing table function leaves stock
generate_series overload selection open. -/
def stockSeries (p : Profile) : Bool :=
  !p.tableFunctions.any (fun f => f.name == "generate_series" &&
    (f.exposeUnqualified || f.schema == "pg_catalog"))

/-- A malformed implicit interval step is rejected while transforming
FROM. No WITH entry or earlier FROM item may precede this diagnosis. -/
def badStep? (p : Profile) (q : Advanced.Query) : Option (List Advanced.Expr × String) := do
  guard (stockSeries p && q.ctes.isEmpty && !q.recursive)
  let sel ← match q.body with
    | .select sel | .namedWindows sel .. => some sel
    | _ => none
  let some (.rangeFunction (.call path [lo,hi,.literal (.text step)]) _ _ _ _) := sel.source | none
  guard (builtinName path == some "generate_series")
  let .refused code := LiteralInput.classify (.interval []) step | none
  return ([lo,hi],code)

structure StepRefuted (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (code : String) : Prop where
  environment : WellFormedEnvironment catalog params
  collations : CollationEnvironment p catalog
  supported : SupportedEnvironment catalog params
  endpoints : ∃ args ts, badStep? p q = some (args,code) ∧
    ExprListValid params .empty args ts [] ∧ temporalPair ts = true

def formatted : Advanced.SelectItem → Bool
  | .expression (.call path [.pgScalar (.windowed w) _, .literal (.text _)]) _ =>
    (w.function matches .aggregate ..) && builtinName path == some "to_char"
  | _ => false

/-- The projection may combine numeric windows from different OVER
clauses. Ordinary subexpressions retain the scalar contract. -/
def windowTerm : Advanced.Expr → Bool
  | .rowNumber _ | .pgScalar (.windowed _) _ => true
  | .binary _ a b => windowTerm a || windowTerm b
  | .cast e _ => windowTerm e
  | _ => false

def searchedWindow : Advanced.Expr → Bool
  | .caseExpr none branches other =>
    branches.any (fun b => windowTerm b.1 || windowTerm b.2) || other.any windowTerm
  | _ => false

def compoundTerm : Advanced.Expr → Bool
  | e@(.binary ..) | e@(.cast ..) => windowTerm e
  | _ => false

def extendedTarget : Advanced.SelectItem → Bool
  | .expression (.coalesce es) _ => es.any windowTerm
  | .expression e _ => searchedWindow e || compoundTerm e
  | _ => false

def direct : Advanced.SelectItem → Bool
  | .expression (.rowNumber _) _ | .expression (.pgScalar (.windowed _) _) _
  | .expression (.pgScalar (.appliedWindow _) _) _ => true
  | i => formatted i || extendedTarget i

def needsBinding (q : Advanced.Query) : Bool := match q.body with
  | .namedWindows .. => true
  | .select s => (s.items.any direct && (temporalSeries? q).isSome) ||
      s.items.any (fun | .expression (.pgScalar (.appliedWindow _) _) _ => true | i => formatted i)
  | _ => false

def exactName (name : Name) : Bool :=
  !name.isEmpty && !name.toList.contains '\u0000' && name.utf8ByteSize < 64

/-- A derived window result is an input to a new query level. Its
columns obtain their final labels and collations before another
window function can refer to them. -/
structure WindowSource where
  query : Advanced.Query
  alias : Name
  columns : List Name
  items : List Advanced.SelectItem
  predicate : Option Advanced.Expr

def windowSource? (q : Advanced.Query) : Option WindowSource := do
  let ⟨.select ⟨items,some (.derived child alias names false),predicate,[],none,false,[]⟩,
    [],false,[],none,none,[],false⟩ := q | none
  let .select s := child.body | none
  guard (!items.isEmpty && s.items.any direct && exactName alias && names.all exactName)
  return ⟨child,alias,names,items,predicate⟩

def WindowSource.scope (source : WindowSource) (cols : List OutputColumn) : Scope :=
  .ofOutput source.alias (renameOutput source.columns cols)

def handles (q : Advanced.Query) : Bool :=
  match q.body with
  | .select s => s.items.any direct || (windowSource? q).isSome
  | .namedWindows s ds _ => !NamedWindow.inert ds || s.items.any direct
  | _ => false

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

private def statistics : List Name :=
  ["var_pop","var_samp","variance","stddev_pop","stddev_samp","stddev"]

def stockArgs (call : Advanced.Expr) : Option (Name × List Advanced.Expr) := do
  let .call path args := call | none
  let fn ← builtinName path
  if ["lag","lead"].contains fn then
    guard (args.length == 1 || args.length == 2 || args.length == 3)
  else if fn == "nth_value" then guard (args.length == 2)
  else if fn == "ntile" then guard (args.length == 1)
  else
    guard (args.length == 1 && (statistics.contains fn ||
      ["bool_and","bool_or","every","first_value","last_value","array_agg"].contains fn))
  return (fn,args)

/-- Keep the original callable in the AST. Only the inherited keys and
frame are expanded here. This avoids changing the signature or hiding
argument errors behind an aggregate of a different type. -/
private def stockExpression (w : BoundWindow) (call : Advanced.Expr) : BindResult Advanced.Expr := do
  unless (stockArgs call).isSome do throw (.outside "window aggregate or callable signature")
  let ordering := w.sorting.map fun s => WindowSortClause.mk (.basic s.descending) s.nullsFirst
  let keys := w.partition ++ w.sorting.map (·.column)
  let operands := keys.map fun c => Advanced.Expr.column c.qualifier c.name c.schema
  let spec : WindowSpecification := ⟨none,w.partition.length,ordering,w.frame⟩
  return .pgScalar (.appliedWindow (.inline spec)) (call :: (operands ++ w.offsets))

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
  | _ => stockExpression w call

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
      else if target == .interval [] && LiteralInput.classify target s == .accepted then pure ()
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

/-- Frame legality and the window function signature are independent.
The frame probe consumes only offsets. It never determines the result
type, collation, name or nullability of a value window. -/
structure StockCall where
  frame : WindowApplication
  offsets : List Advanced.Expr
  name : Name
  args : List Advanced.Expr

def stockCall (spec : WindowSpecification) (call : Advanced.Expr) (operands : List Advanced.Expr) :
    Option StockCall := do
  let (fn,args) ← stockArgs call
  let .ok w := copyWindow [] spec operands | none
  let keys := RowNumberWindow.mk w.partition w.sorting false
  return ⟨⟨.rowNumber,false,keys,w.frame⟩,w.offsets,fn,args⟩

/-- These positions are int4 parameters. Small integers widen, an
untyped NULL takes the declared type. Zero and negative values are
execution conditions of ntile and nth_value. -/
private def indexInput : ScalarInput → Bool
  | .unknown true => true
  | .known t => [.smallInt,.int32].contains t.base
  | _ => false

/-- PostgreSQL 16 resolves the first and third lag/lead arguments as
anycompatible. Resolve the numeric common type before erasing typmods.
The distance argument is independent of that selection. -/
private def shifted (name : Name) (inputs : List ScalarInput) : Option OutputColumn := do
  let [a,n,b] := inputs | none
  guard (indexInput n && [a,b].all fun
    | .known t => t.base.numericRank.isSome
    | .unknown nullable => nullable)
  let base ← conditionalBase [a,b]
  guard base.numericRank.isSome
  return ⟨name,⟨base.unmodified,true⟩,none⟩

private def shiftedText (name : Name) (inputs : List ScalarInput) (colls : List CollationDerivation) :
    Option OutputColumn := do
  let [.known a,n,.known b] := inputs | none
  let [first,_,last] := colls | none
  guard (indexInput n && a.base == .text && b.base == .text && first.determinate &&
    last.determinate && first.identity.isSome && last.identity == first.identity)
  return ⟨name,⟨.text,true⟩,first.identity⟩

/-- The single stock NTILE signature accepts int4 and its implicit
inputs. NTH_VALUE has an anyelement input that must be resolved.
LAG and LEAD must select one anycompatible family for value and default. -/
def positionalError? (a : StockCall) (types : List ExprType) : Option String := do
  match a.name, scalarInputs a.args types with
  | "ntile", [.known t] =>
    guard ([.int64,.bool,.text].contains t.base)
    some "42883"
  | "ntile", [.unknown false] =>
    let [.literal (.text s)] := a.args | none
    let .refused code := LiteralInput.classify .int32 s | none
    some code
  | "nth_value", [.unknown _,n] =>
    let first :: _ := a.args | none
    guard (indexInput n && (first matches .null | .literal (.text _)))
    some "42804"
  | "lag", [.known t,n,.known d] | "lead", [.known t,n,.known d] =>
    guard (indexInput n && ((t.base.numericRank.isSome && d.base == .bool) ||
      (d.base.numericRank.isSome && t.base == .bool)))
    some "42883"
  | _,_ => none

structure PositionalRefuted (p : Profile) (params : SelectContract.ParameterEnv)
    (scope : Scope) (spec : WindowSpecification) (call : Advanced.Expr)
    (operands : List Advanced.Expr) (state : String) : Prop where
  cause : ∃ a types uses colls, stockCall spec call operands = some a ∧
    ExprListValid params scope a.args types uses ∧
    ExprCollationListValid p params scope a.args types colls ∧
    positionalError? a types = some state

def valueResult (name : Name) (args : List Advanced.Expr) (types : List ExprType) (colls : List CollationDerivation) :
    Option OutputColumn := do
  guard (types.length == args.length && colls.length == types.length)
  let inputs := scalarInputs args types
  if name == "ntile" then
    let [n] := inputs | none
    if let [.literal (.text s)] := args then
      guard (LiteralInput.classify .int32 s == .accepted)
    else guard (indexInput n)
    return ⟨name,⟨.int32,n.nullable⟩,none⟩
  if ["lag","lead"].contains name && args.length == 3 then
    return ← shifted name inputs <|> shiftedText name inputs colls
  if name == "nth_value" then
    let [.known t,n] := inputs | none
    guard (indexInput n)
    let base := t.base.unmodified
    let coll := base.collationResult (colls.headD .none)
    guard (!base.collatable || (coll.determinate && coll.identity.isSome))
    return ⟨name,⟨base,true⟩,coll.identity⟩
  let some t ← types.head? | none
  let result ← if statistics.contains name then
      match t.base with
      | .smallInt | .int32 | .int64 | .numeric _ | .negativeScaleNumeric .. => some (ScalarType.numeric [])
      | .real | .doublePrecision => some ScalarType.doublePrecision
      | _ => none
    else if ["bool_and","bool_or","every"].contains name then do
      guard (t.base == .bool)
      pure ScalarType.bool
    else if name == "array_agg" then do
      guard (!t.base.isArray && !(t.base matches .catalogAtom _))
      pure t.base.unmodified.asArray
    else if ["lag","lead","first_value","last_value"].contains name then do
      if types.length == 2 then
        let some n ← types[1]? | none
        guard ([ScalarType.smallInt,.int32].contains n.base)
      pure t.base.unmodified
    else none
  let derivation := result.collationResult (colls.headD .none)
  guard (!result.collatable || (derivation.determinate && derivation.identity.isSome))
  return ⟨name,⟨result,true⟩,derivation.identity⟩

def stockResult (a : StockCall) := valueResult a.name a.args

structure StockValid (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : Scope) (spec : WindowSpecification) (call : Advanced.Expr) (operands : List Advanced.Expr)
    (column : OutputColumn) (uses : List Parameter) : Prop where
  derivation : ∃ a probe frameUses argUses types colls,
    stockCall spec call operands = some a ∧
    ExprListValid params scope a.args types argUses ∧
    ExprCollationListValid p params scope a.args types colls ∧
    stockResult a types colls = some column ∧
    FramedValid p catalog params scope scope a.frame a.offsets probe frameUses ∧
    uses = argUses ++ frameUses

/-- A computed partition or order expression is bound in the input namespace.
No ordinal or output-column lookup occurs here. Restrict these keys to ordinary
scalar expressions so they cannot hide a window or an aggregate. -/
def computedKey : Advanced.Expr → Bool
  | .column q n s | .binary .mod (.column q n s) (.literal (.int _))
  | .cast (.column q n s) ⟨.smallInt,[]⟩ => keyNameSupported ⟨n,q,s⟩
  | .call path [.literal (.text _)] => builtinName path == some "length"
  | .call path [] => builtinName path == some "random"
  | _ => false

def computedFrame (scope : Scope) (spec : WindowSpecification) (key : ScalarType)
    (offsets : List Advanced.Expr) (types : List ExprType) : Option (List ScalarType) := do
  guard (spec.inherited.isNone && spec.partitionCount + spec.ordering.length == 1 &&
    spec.arity == 1 + offsets.length && spec.ordering.all (·.direction.stock))
  let some frame := spec.frame | return []
  guard (frame.legal && (frame.mode != .groups || !spec.ordering.isEmpty))
  let order := if spec.ordering.isEmpty then none else some key
  (frameOffsets scope frame.mode order offsets (scalarInputs offsets types)).toOption

def rankingResult (e : Advanced.Expr) : Option OutputColumn := do
  let .call path [] := e | none
  let fn ← builtinName path
  guard (["row_number","rank","dense_rank"].contains fn)
  return ⟨fn,⟨.int64,false⟩,none⟩

/-- ORDER BY inside the aggregate is legal for grouped SQL/JSON aggregates,
but PostgreSQL 16 does not support it when the aggregate has OVER. -/
def jsonWindow (e : Advanced.Expr) : Bool :=
  let base := match e with | .filteredAggregate a _ => a | _ => e
  (AggregateContract.invocation base).any fun a =>
    a.json.isSome && a.sort.isEmpty && a.ordering.isEmpty

inductive ComputedFunction (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : Scope) (e : Advanced.Expr) : OutputColumn → Prop where
  | ranking (choice : rankingResult e = some col) : ComputedFunction p catalog params scope e col
  | json (shape : jsonWindow e = true)
      (checked : AggregateContract.ValueValid p catalog params scope [] e col []) :
      ComputedFunction p catalog params scope e col
  | stock (args : stockArgs e = some (fn,es))
      (typed : ExprListValid params scope es ts [])
      (collations : ExprCollationListValid p params scope es ts ds)
      (choice : valueResult fn es ts ds = some col) : ComputedFunction p catalog params scope e col

structure ComputedValid (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : Scope) (spec : WindowSpecification) (call : Advanced.Expr) (operands : List Advanced.Expr)
    (column : OutputColumn) : Prop where
  function : ComputedFunction p catalog params scope call column
  binding : ∃ key offsets t c ts ds selected, operands = key :: offsets ∧ computedKey key = true ∧
    ExprValidCore (QueryValid p catalog params) params [] scope key (some t) [] ∧
    ExprCollationValidCore (QueryValid p catalog params) p params [] scope key (some t) c ∧
    t.base.orderable = true ∧ keyCollation t c = true ∧ ExprListValid params scope offsets ts [] ∧
    ExprCollationListValid p params scope offsets ts ds ∧ computedFrame scope spec t.base offsets ts = some selected

def rowNumberColumn (alias : Option Name) : OutputColumn :=
  ⟨alias.getD "row_number", ⟨.int64, false⟩, none⟩

/-- A window contributes its actual projection type. Ordinary inputs
preserve unknown strings until an enclosing common type has been selected.
Keep the frame source separate from the read scope of a SQL routine. -/
inductive ResultArm (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (source readScope : Scope) : Advanced.Expr → ScalarInput → List Parameter → Prop where
  | scalar (typed : ExprValidCore NoSubqueries params [] readScope e t uses)
      (bare : (scalarInput e t == .unknown false → (pgStringLiteral e).isSome = true))
      (collation : ExprCollationValidCore NoSubqueries p params [] readScope e t d) :
      ResultArm p catalog params source readScope e (scalarInput e t) uses
  | row (valid : KeysValid p catalog params readScope (keys w)) :
      ResultArm p catalog params source readScope (.rowNumber w) (.known ⟨.int64,false⟩) []
  | framed (valid : FramedValid p catalog params source readScope w args col uses) :
      ResultArm p catalog params source readScope (.pgScalar (.windowed w) args) (.known col.type) uses
  | binary (left : ResultArm p catalog params source readScope a (.known ta) us)
      (right : ResultArm p catalog params source readScope b (.known tb) vs)
      (numeric : (ta.base.numericRank.isSome && tb.base.numericRank.isSome) = true)
      (signature : binarySignature op (some ta) (some tb) = some (some result)) :
      ResultArm p catalog params source readScope (.binary op a b) (.known result) (us ++ vs)
  | cast (arg : ResultArm p catalog params source readScope e (.known t) uses)
      (numeric : t.base.numericRank.isSome = true)
      (decl : DataTypeWellFormed target) (ty : transientType target = some base)
      (allowed : (base.numericRank.isSome || base.isString) = true) :
      ResultArm p catalog params source readScope (.cast e target) (.known ⟨base,t.nullable⟩) uses

inductive ArmList (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (source readScope : Scope) : List Advanced.Expr → List ScalarInput → List Parameter → Prop where
  | nil : ArmList p catalog params source readScope [] [] []
  | cons (head : ResultArm p catalog params source readScope e t us)
      (tail : ArmList p catalog params source readScope es ts vs) :
      ArmList p catalog params source readScope (e :: es) (t :: ts) (us ++ vs)

inductive WhenValid (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (source readScope : Scope) : Advanced.Expr → List Parameter → Prop where
  | scalar (condition : PredicateValidCore NoSubqueries p params [] readScope (some e) uses) :
      WhenValid p catalog params source readScope e uses
  | comparison (typed : ResultArm p catalog params source readScope e (.known t) uses)
      (boolean : t.base = .bool) : WhenValid p catalog params source readScope e uses

inductive CaseArms (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (source readScope : Scope) :
    List (Advanced.Expr × Advanced.Expr) → List ScalarInput → List Parameter → Prop where
  | nil : CaseArms p catalog params source readScope [] [] []
  | cons (condition : WhenValid p catalog params source readScope e lhs)
      (branch : ResultArm p catalog params source readScope arg t rhs)
      (tail : CaseArms p catalog params source readScope rest ts uses) :
      CaseArms p catalog params source readScope ((e,arg) :: rest) (t :: ts) (lhs ++ rhs ++ uses)

/-- ELSE is the first candidate for common type selection. An omitted
ELSE acts like a nullable unknown. COALESCE uses the written argument
order. A numeric result needs no collation. A text cast of a numeric
expression gets the target type's default collation. -/
inductive CompoundValid (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (source readScope : Scope) : Advanced.SelectItem → OutputColumn → List Parameter → Prop where
  | searched (present : searchedWindow (.caseExpr none branches other) = true)
      (arms : CaseArms p catalog params source readScope branches ts us)
      (fallback : ResultArm p catalog params source readScope (other.getD .null) otherwiseType vs)
      (common : conditionalBase (otherwiseType :: ts) = some target)
      (numeric : target.numericRank.isSome = true)
      (literals : commonLiteralInputs target
        (other.bind pgStringLiteral :: branches.map (fun b => pgStringLiteral b.2)) = .accepted)
      (label : exactName (outputName (.caseExpr none branches other) alias) = true) :
      CompoundValid p catalog params source readScope (.expression (.caseExpr none branches other) alias)
        ⟨outputName (.caseExpr none branches other) alias,
          ⟨target,(otherwiseType :: ts).any ScalarInput.nullable⟩,none⟩ (us ++ vs)
  | coalesce (present : es.any windowTerm = true)
      (inputs : ArmList p catalog params source readScope es ts uses)
      (signature : coalesceSignature ts = some result)
      (numeric : result.base.numericRank.isSome = true)
      (literals : commonLiteralInputs result.base (es.map pgStringLiteral) = .accepted)
      (label : exactName (outputName (.coalesce es) alias) = true) :
      CompoundValid p catalog params source readScope (.expression (.coalesce es) alias)
        ⟨outputName (.coalesce es) alias,result,none⟩ uses
  | expression (form : compoundTerm e = true)
      (typed : ResultArm p catalog params source readScope e (.known t) uses)
      (label : exactName (outputName e alias) = true) :
      CompoundValid p catalog params source readScope (.expression e alias)
        ⟨outputName e alias,t,t.base.defaultCollation⟩ uses

structure Incompatible (args : List ScalarInput) : Prop where
  number : args.any (fun i => i.base.any (·.numericRank.isSome)) = true
  boolean : args.any (fun i => i.base == some .bool) = true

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
  | stock (checked : StockValid profile catalog params scope spec call operands result uses)
      (label : ∀ n ∈ alias, n ≠ "")
      (tail : ItemsValid profile catalog params scope items out otherUses) :
      ItemsValid profile catalog params scope
        (.expression (.pgScalar (.appliedWindow (.inline spec)) (call :: operands)) alias :: items)
        ({result with name := alias.getD result.name} :: out) (uses ++ otherUses)
  | formatted (name : builtinName path = some "to_char")
      (checked : FramedValid profile catalog params scope scope w es result uses)
      (numeric : result.type.base = .doublePrecision)
      (label : ∀ n ∈ alias, n ≠ "")
      (tail : ItemsValid profile catalog params scope items out otherUses) :
      ItemsValid profile catalog params scope
        (.expression (.call path [.pgScalar (.windowed w) es,.literal (.text fmt)]) alias :: items)
        (⟨alias.getD "to_char",⟨.text,result.type.nullable⟩,some .databaseDefault⟩ :: out) (uses ++ otherUses)
  | computed (checked : ComputedValid profile catalog params scope spec call operands result)
      (label : ∀ n ∈ alias, n ≠ "")
      (tail : ItemsValid profile catalog params scope items out uses) :
      ItemsValid profile catalog params scope
        (.expression (.pgScalar (.appliedWindow (.inline spec)) (call :: operands)) alias :: items)
        ({result with name := alias.getD result.name} :: out) uses
  | conditional (checked : CompoundValid profile catalog params scope scope item result uses)
      (tail : ItemsValid profile catalog params scope items out otherUses) :
      ItemsValid profile catalog params scope (item :: items) (result :: out) (uses ++ otherUses)
  | ordinary (notWindow : direct item = false)
      (head : ItemsValidCore (QueryValid profile catalog params) profile params [] scope [item] cols uses)
      (tail : ItemsValid profile catalog params scope items out restUses) :
      ItemsValid profile catalog params scope (item :: items) (cols ++ out) (uses ++ restUses)

/-- A nonrecursive WITH relation referenced once, as the only input, has the
same read scope as a derived relation with the same column aliases. Require
the outer expressions to be free of further references to the WITH relation. -/
private def cteItem : Advanced.SelectItem → Bool
  | .expression (.column ..) _ | .expression (.rowNumber _) _ => true
  | .expression (.pgScalar (.appliedWindow (.reference _)) args) _
  | .expression (.pgScalar (.windowed _) args) _ =>
    args.all fun
      | .column .. | .literal _ | .countAll | .aggregate _ (.column ..) _ => true
      | _ => false
  | _ => false

def singleCte? (q : Advanced.Query) : Option Advanced.Query := do
  let ⟨body,[cte],false,[],none,none,[],false⟩ := q | none
  guard (cte.options == {} && exactName cte.name && cte.columns.all exactName)
  let (s,defs) ← match body with
    | .select s => pure (s,none)
    | .namedWindows s ds args => do
      guard (args.all fun | .column .. | .literal _ => true | _ => false)
      pure (s,some (ds,args))
    | _ => none
  let some (.table n alias [] none) := s.source | none
  guard (n == cte.name && alias.all exactName && s.whereClause.isNone && s.items.all cteItem)
  let input := {s with source := some (.derived cte.query (alias.getD n) cte.columns)}
  return {body := match defs with | none => .select input | some (ds,args) => .namedWindows input ds args}

/-- Changing only the integer divisor changes the grouping expression,
even if the two expressions happen to agree on every input row. The
ranking key must reference the same input column. Mere AST inequality
would also catch equivalent qualified and unqualified references. -/
private def changedKey (key ordered : Advanced.Expr) : Bool := Id.run do
  let .binary .mod (.column q n s) (.literal (.int i)) := key | return false
  match ordered with
  | .column .. => return ordered == .column q n s
  | .binary .mod field (.literal (.int j)) => return field == .column q n s && i != j
  | _ => return false

/-- GROUP BY one computed remainder, ordinary SQL/JSON aggregates, then a
ranking window over the same or a provably different key. Each part is checked
against the same FROM input. In the positive rule, equality of all keys excludes
ungrouped references, including in the window ordering. -/
def groupedParts? (q : Advanced.Query) (changed := false) : Option (Advanced.Query × Advanced.Query × Advanced.Query) := do
  let ⟨.select ⟨first :: others,src,none,[key],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  let .binary .mod (.column ..) (.literal (.int _)) := key | none
  let .expression projected _ := first | none
  let aggregates := others.dropLast
  let last ← others.getLast?
  let .expression (.pgScalar (.appliedWindow (.inline spec)) [call,ordered]) _ := last | none
  guard (projected == key && (if changed then changedKey key ordered else ordered == key) &&
    (rankingResult call).isSome &&
    spec.partitionCount == 0 && spec.ordering.length == 1 && spec.frame.isNone &&
    !aggregates.isEmpty && aggregates.all fun
      | .expression (.pgScalar (.jsonAggregate _) _) _ => true
      | _ => false)
  let part := fun items => ({body := .select {items,source := src}} : Advanced.Query)
  return (part [first],part aggregates,part [last])

/-- A window call is forbidden inside another window's ORDER BY.
Limit the diagnostic to a well-shaped outer ranking call without other
clauses and check the inner call independently in its original namespace. -/
def nestedRanking? (q : Advanced.Query) : Option Advanced.Query := do
  let ⟨.select ⟨[.expression (.pgScalar (.appliedWindow (.inline spec)) [call,inner]) alias],
    none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  let .pgScalar (.appliedWindow (.inline _)) [nested,_] := inner | none
  guard (alias.all exactName && spec.inherited.isNone && spec.partitionCount == 0 &&
    spec.ordering.length == 1 && spec.ordering.all (·.direction.stock) && spec.frame.isNone &&
    (rankingResult call).isSome && (rankingResult nested).isSome)
  return {body := .select {items := [.expression inner]}}

/-- All ranking results are sortable scalars. A DISTINCT over such results
requires no new projection type. A GROUP BY must bind every input used by
a ranking key. Restrict ORDER BY to existing target ordinals. -/
private def rankingKeys? : Advanced.SelectItem → Option (List WindowColumn)
  | .expression (.rowNumber w) _ => some (keys w)
  | .expression (.pgScalar (.windowed w) []) _ => do
    guard (!w.filtered && w.frame.isNone &&
      [.rowNumber,.rank,.denseRank,.percentRank,.cumeDist].contains w.function)
    return keys w.window
  | _ => none

structure RankingProjection where
  source : Option Advanced.From
  child : Advanced.Query
  groups : List WindowColumn
  inputs : List WindowColumn

/-- Remove ordinal ordering, grouping and DISTINCT only for a projection
of directly sortable ranking results. Every input key is retained for
independent resolution in the original FROM namespace. -/
def rankingParts? (q : Advanced.Query) : Option RankingProjection := do
  let ⟨.select ⟨items,src,predicate,groups,none,distinct,[]⟩,[],false,orders,none,none,[],false⟩ := q | none
  guard (distinct || !groups.isEmpty || !orders.isEmpty)
  let bound ← items.mapM rankingKeys?
  let groupKeys ← groups.mapM fun
    | .column qual name schema => some (WindowColumn.mk name qual schema)
    | _ => none
  for order in orders do
    let .literal (.int n) := order.expr | none
    guard (order.direction.stock && n > 0 && n ≤ items.length)
  return ⟨src,{body := .select {items,source := src,whereClause := predicate}},groupKeys,bound.flatten⟩

/-- With a single table and no column renaming, different qualifiers
identify the same attribute if both bind and the column name agrees.
The source, grouping and ranking derivations require all three bindings. -/
def RankingProjection.grouped (form : RankingProjection) : Bool :=
  let one := form.source matches some (.table _ _ [] _)
  form.groups.isEmpty || form.inputs.all fun key =>
    form.groups.any fun g => g == key || (one && g.name == key.name)

def rankingProjection? (q : Advanced.Query) : Option RankingProjection := do
  let form ← rankingParts? q
  guard form.grouped
  return form

/-- Missing array comparison support is a static error for a sort or
partition key of json[]. General scalar comparisons can reach execution
before inspecting the element type and are handled separately. The probe
retains the original source, WHERE and all independently checked keys. -/
structure ArrayOrder where
  source : Option Advanced.From
  predicate : Option Advanced.Expr
  inputs : List WindowColumn

def arrayOrder? (q : Advanced.Query) : Option ArrayOrder := do
  let ⟨.select ⟨[item],src,predicate,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  guard (src matches some (.table ..))
  return ⟨src,predicate,← rankingKeys? item⟩

def jsonArrayKey (s : Scope) (k : WindowColumn) : Bool := Id.run do
  let [c] := (s.columns k.qualifier k.schema).filter (·.name == k.name) | return false
  return keyNameSupported k && c.type.base == .array .json

structure ArrayOrderRefuted (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) : Prop where
  environment : WellFormedEnvironment catalog params
  collations : CollationEnvironment p catalog
  supported : SupportedEnvironment catalog params
  failure : ∃ form s uses tests, arrayOrder? q = some form ∧
    SourceValid p catalog params [] form.source s uses ∧
    PredicateValidCore (QueryValid p catalog params) p params [] s form.predicate tests ∧
    ParameterOrder (uses ++ tests) ∧ form.inputs.any (jsonArrayKey s) = true ∧
    KeysValid p catalog params s (form.inputs.filter (fun k => !jsonArrayKey s k))

/-- A bare attribute in WHERE binds before the comparison operators of
window clauses are chosen. Exclude implicit system and whole-row names. -/
def missingPredicate (s : Scope) : Option Advanced.Expr → Bool
  | some (.column none name none) =>
    exactName name && !["ctid","tableoid","xmin","xmax","cmin","cmax"].contains name &&
      (s.matchingRelations name).isEmpty && !(s.columns none).any (·.name == name)
  | _ => false

structure MissingPredicate (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) : Prop where
  environment : WellFormedEnvironment catalog params
  collations : CollationEnvironment p catalog
  supported : SupportedEnvironment catalog params
  failure : ∃ form s uses, arrayOrder? q = some form ∧
    SourceValid p catalog params [] form.source s uses ∧
    form.inputs.any (jsonArrayKey s) = true ∧ missingPredicate s form.predicate = true

/-- A locking clause cannot accompany window functions. In WHERE,
a leading ROW_NUMBER() is illegal before its surrounding comparison is
analyzed. A sort ordinal outside the target list fails before sorting.
All three diagnostics require the original projection to typecheck. -/
def prohibitedClause? (q : Advanced.Query) : Option (Advanced.Query × String) := do
  -- ORDER BY ordinal resolution precedes the grouping check.
  if let ⟨.select ⟨items,src,predicate,_ :: _,none,false,[]⟩,[],false,[sort],none,none,[],false⟩ := q then
    let .literal (.int pos) := sort.expr | none
    guard (sort.direction.stock && (items.mapM rankingKeys?).isSome &&
      pos ≤ 2147483647 && (pos == 0 || pos > items.length))
    return ({body := .select {items,source := src,whereClause := predicate}},"42P10")
  let ⟨.select ⟨items,src,predicate,[],none,false,[]⟩,[],false,orders,none,none,locks,false⟩ := q | none
  if !orders.isEmpty then
    let [sort] := orders | none
    let .literal (.int pos) := sort.expr | none
    guard (sort.direction.stock && locks.isEmpty && (items.mapM rankingKeys?).isSome &&
      pos ≤ 2147483647 && (pos == 0 || pos > items.length))
    return ({q with orderBy := []},"42P10")
  if !locks.isEmpty then
    guard (locks.all (·.targets.isEmpty) && (src matches some (.table ..)))
    return ({q with locking := []},"0A000")
  let some (.binary _ (.rowNumber w) _) := predicate | none
  guard ((keys w).isEmpty)
  return ({body := .select {items,source := src}},"42P20")

/-- Restrict the sortable projection to expressions whose complete input
types are known. Raw strings and untyped NULLs need the pending-column
contract of an ordinary SELECT. -/
def orderedProjection? (q : Advanced.Query) : Option (Advanced.Select × Advanced.Query) := do
  let ⟨.select s,[],false,orders,lim,off,[],_⟩ := q | none
  guard ((!orders.isEmpty || lim.isSome || off.isSome) && s.items.any direct &&
    !s.distinct && s.distinctOn.isEmpty && s.groupBy.isEmpty && s.having.isNone &&
    s.items.all (fun i => direct i || (i matches .expression (.column ..) _ | .all ..)) &&
    orders.all (fun o => o.expr matches .column .. | .literal (.int _)))
  return (s,{body := .select s})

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

  | ordered (shape : orderedProjection? q = some (s,child)) (quiet : params = [])
      (projection : Valid profile catalog params child out)
      (source : SourceValid profile catalog params [] s.source scope [])
      (orders : OrdersValidCore NoSubqueries profile params [] scope s.items out false q.orderBy [])
      (collations : OrdersCollationValidCore NoSubqueries profile params [] scope (knownColumns out) q.orderBy)
      (page : PaginationBoundsValid profile params q [] []) :
      Valid profile catalog params q out
  | derived (shape : windowSource? q = some source) (quiet : params = [])
      (child : Valid profile catalog params source.query cols)
      (aliases : ColumnAliasesValid source.columns cols)
      (projection : ItemsValid profile catalog params (source.scope cols) source.items out [])
      (labels : out.all (fun c => exactName c.name) = true)
      (predicate : PredicateValidCore (QueryValid profile catalog params) profile params []
        (source.scope cols) source.predicate []) :
      Valid profile catalog params q out
  | ranking (shape : rankingProjection? q = some form)
      (input : SourceValid profile catalog params [] form.source scope uses)
      (groups : KeysValid profile catalog params scope form.groups)
      (projection : Valid profile catalog params form.child out) :
      Valid profile catalog params q out
  | singleCte (shape : singleCte? q = some child) (noParameters : params = [])
      (inner : Valid profile catalog params child out) :
      Valid profile catalog params q out
  | grouped (shape : groupedParts? q = some (key,aggregates,ranking)) (noParameters : params = [])
      (groupKey : SelectValid profile catalog params key [col])
      (values : AggregateContract.Valid profile catalog params aggregates aggs)
      (window : Valid profile catalog params ranking ranked) :
      Valid profile catalog params q (col :: (aggs ++ ranked))
  | temporal (shape : temporalSeries? q = some form)
      (types : ExprListValid params .empty form.endpoints ts [])
      (matched : temporalPair ts = true) (inner : Valid profile catalog params form.query out) :
      Valid profile catalog params q out

structure UngroupedRefuted (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) : Prop where
  parts : ∃ key aggs ranking col values ranked,
    groupedParts? q true = some (key,aggs,ranking) ∧ params = [] ∧
    SelectValid profile catalog params key [col] ∧
    AggregateContract.Valid profile catalog params aggs values ∧
    Valid profile catalog params ranking ranked

/-- A single frame on the last projection of a plain SELECT. Removing the
frame retains the function, operand, FILTER, keys and all earlier targets.
That projection must typecheck before diagnosing an offset. -/
structure OffsetProbe where
  source : Option Advanced.From
  projection : Advanced.Query
  mode : WindowMode
  ordering : List WindowSort
  offsets : List Advanced.Expr

def offsetProbe? (q : Advanced.Query) : Option OffsetProbe := do
  let ⟨.select ⟨items,src,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  let .expression (.pgScalar (.windowed w) es) alias ← items.getLast? | none
  let some frame := w.frame | none
  guard (frame.legal && frame.arity > 0 && w.arity == es.length &&
    (frame.mode != .groups || !w.window.orderBy.isEmpty) &&
    items.dropLast.all fun | .expression (.column ..) _ | .expression (.literal _) _ => true | _ => false)
  let skip := w.function.argCount + (if w.filtered then 1 else 0)
  let plain := Advanced.SelectItem.expression (.pgScalar (.windowed {w with frame := none}) (es.take skip)) alias
  let projection : Advanced.Query := {body := .select {items := items.dropLast ++ [plain], source := src}}
  return ⟨src,projection,frame.mode,w.window.orderBy,es.drop skip⟩

/-- Inspect bounds in written order. An earlier bound must already have
a coercion and contain no Var before a later error can be selected. -/
private def offsetFailure (scope : Scope) (mode : WindowMode) (order : Option ScalarType) :
    List Advanced.Expr → List ScalarInput → Option String
  | e :: es,a :: args => do
    if mode != .range then
      if let .known t := a then
        if t.base.unmodified matches .date | .time _ | .timeTZ _ | .timestamp _ | .timestampTZ _ |
            .uuid | .interval _ | .intervalRange .. then return "42804"
    if a == .unknown false then
      let .literal (.text raw) := e | none
      let target ← (offsetTarget mode order a).toOption
      guard ([ScalarType.int64,.int32,.smallInt,.interval []].contains target)
      if let .refused code := LiteralInput.classify target raw then return code
    let _ ← (frameOffsets scope mode order [e] [a]).toOption
    offsetFailure scope mode order es args
  | _,_ => none

def OffsetProbe.failure? (probe : OffsetProbe) (scope : Scope) (types : List ExprType) : Option String := do
  let order ← if probe.mode == .range then do
      let [k] := probe.ordering | none
      let [c] := (scope.columns k.column.qualifier k.column.schema).filter (·.name == k.column.name) | none
      pure (some c.type.base)
    else pure none
  offsetFailure scope probe.mode order probe.offsets (scalarInputs probe.offsets types)

structure OffsetRefuted (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (code : String) : Prop where
  failure : ∃ probe out scope types, offsetProbe? q = some probe ∧
    Valid p catalog params probe.projection out ∧
    SourceValid p catalog params [] probe.source scope [] ∧
    ExprListValid params scope probe.offsets types [] ∧ probe.failure? scope types = some code

structure TemporalOffsetRefuted (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (code : String) : Prop where
  stock : stockSeries p = true
  series : ∃ form types, temporalSeries? q = some form ∧
    ExprListValid params .empty form.endpoints types [] ∧ temporalPair types = true ∧
    OffsetRefuted p catalog params form.query code

structure ClauseRefuted (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (code : String) : Prop where
  failure : ∃ child out, prohibitedClause? q = some (child,code) ∧ Valid p catalog params child out

structure Certificate (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) where
  output : List OutputColumn
  valid : Valid profile catalog params q output

end SQLean.WindowContract
