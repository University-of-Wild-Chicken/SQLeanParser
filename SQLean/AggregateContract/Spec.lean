import SQLean.CorrelatedContract.Spec

/-! PostgreSQL's built-in scalar aggregate signatures over an implicit group or
explicit comparable input-column keys. Without GROUP BY, an empty input returns
one row. COUNT is non-null; the other registered aggregates can return NULL
even for NOT NULL input columns. -/
namespace SQLean.AggregateContract
open Advanced SelectContract

deriving instance ReflBEq, LawfulBEq for WindowColumn

def profileName := "sqlean-pg16-aggregate-v0.1"

def name : AggregateFn → String
  | .count => "count" | .sum => "sum" | .avg => "avg" | .min => "min" | .max => "max"

abbrev signature := SelectContract.aggregateSignature

def arithmetic (op : BinOp) := [BinOp.add,.sub,.mul,.div,.mod].contains op

def scalarLeaf : Advanced.Expr → Bool
  | .literal _ | .parameter _ | .decimal _ => true
  | _ => false

/-- Each element contributes one alternative (ordinary keys and tuples), several alternatives
(ROLLUP, CUBE or SETS), or a mandatory Cartesian product (the outer GROUP BY list). -/
structure GroupShape where
  keys : List Advanced.Expr
  mandatory : List Advanced.Expr
  count : Nat
  deriving Inhabited

def productShape (gs : List GroupShape) : GroupShape :=
  ⟨gs.flatMap (·.keys),gs.flatMap (·.mandatory),gs.foldl (fun n g => min 4097 (n*g.count)) 1⟩

def groupShape : Nat → Advanced.Expr → Option GroupShape
  | 0,_ => none
  | fuel+1,.pgScalar (.grouping kind arity) xs => do
    guard (xs.length == arity && (kind == .empty || !xs.isEmpty))
    let gs ← xs.mapM (groupShape fuel)
    let allKeys := gs.flatMap (·.keys)
    match kind with
    | .empty => guard xs.isEmpty; return ⟨[],[],1⟩
    | .tuple | .all | .distinct => return productShape gs
    | .cube => guard (xs.length ≤ 12); return ⟨allKeys,[],2^xs.length⟩
    | .rollup => return ⟨allKeys,[],xs.length+1⟩
    | .sets =>
      let common := (gs.head?.map (·.mandatory)).getD []
      return ⟨allKeys,common.filter (fun e => gs.all (fun g => g.mandatory.contains e)),(gs.map (·.count)).sum⟩
  | _,expr => some ⟨[expr],[expr],1⟩

def groupingShape (gs : List Advanced.Expr) : Option GroupShape := do
  let shape := productShape (← gs.mapM (groupShape 128))
  guard (shape.count ≤ 4096)
  return shape

def groupedOutputs (shape : GroupShape) (items : List Advanced.SelectItem) (out : List OutputColumn) :=
  (items.zip out).map fun (item,col) => match item with
    | .expression (.column q n ns) _ =>
      if shape.mandatory.contains (.column q n ns) then col else {col with type := {col.type with nullable := true}}
    | _ => col

def comparable (distinct : Bool) (arg result : ScalarType) (derivation : CollationDerivation) : Bool :=
  (!distinct || arg.orderable) &&
  (!(result.collatable || (distinct && arg.collatable)) ||
    (derivation.determinate && derivation.identity.isSome))

structure Invocation where
  name : Name
  args : List Advanced.Expr
  sort : List Advanced.Expr := []
  ordering : List WindowSortClause := []
  withinGroup : Bool := false
  distinct : Bool := false
  json : Option JsonConstructor := none

def ordinaryCall (ns : List Name) (args : List Advanced.Expr) : Option Invocation := do
  let n ← builtinName ns
  guard (["count","sum","avg","min","max","array_agg","string_agg","mode","rank","dense_rank","percent_rank",
    "cume_dist","percentile_disc","percentile_cont"].contains n)
  return {name := n,args}

def invocation : Advanced.Expr → Option Invocation
  | .pgScalar (.withinGroup os) (head::sorts) => do
    let (ns,args) ← match head with
      | .call ns xs => pure (ns,xs)
      | .pgScalar (.quantifiedCall .all ns labels []) xs => do guard (labels.all Option.isNone); pure (ns,xs)
      | _ => none
    let base ← ordinaryCall ns args
    return {base with sort := sorts,ordering := os,withinGroup := true}
  | .pgScalar (.quantifiedCall style ns labels os) es => do
    guard (labels.all Option.isNone && (style == .distinct || style == .all))
    let base ← ordinaryCall ns (es.take labels.length)
    return {base with distinct := style == .distinct,sort := es.drop labels.length,ordering := os}
  | .pgScalar (.orderedCall ns labels os) es => do
    guard (labels.all Option.isNone)
    let base ← ordinaryCall ns (es.take labels.length)
    return {base with sort := es.drop labels.length,ordering := os}
  | .pgScalar (.jsonAggregate (.array fmt os n ret)) (value::orders) =>
    some {name := "json_arrayagg",args := [value],ordering := os,sort := orders,json := some (.array [fmt] n ret)}
  | .pgScalar (.jsonAggregate (.object sep fmt n keys ret)) [key,v] =>
    some {name := "json_objectagg",args := [key,v],json := some (.object [(sep,fmt)] n keys ret)}
  | .call ns args => do
    let base ← ordinaryCall ns args
    guard (["array_agg","string_agg","count"].contains base.name)
    return base
  | _ => none

def decoratedResult (call : Invocation) (types : List ExprType) (ds : List CollationDerivation) :
    Except PgFormError OutputColumn := do
  let n := call.args.length
  let args := scalarInputs call.args (types.take n)
  let sortTypes := (types.drop n).map (fun t => (projectedType t).base)
  unless types.length == n + call.sort.length && ds.length == types.length &&
    call.ordering.length == call.sort.length && call.ordering.all (·.direction.stock) do throw .unsupported
  unless (sortTypes.zip (ds.drop n)).all (fun (t,c) => comparable true t t c) do throw .unsupported
  let calcColl := fun (targets : List ScalarType) (result : ScalarType) => do
    let cs ← coercedCollations call.args (types.take n) (ds.take n) targets
    let c ← CollationDerivation.mergeList cs
    return (result.collationResult c).identity
  let mk := fun (ty : ScalarType) (nullable : Bool) (coll : Option CollationId) => OutputColumn.mk call.name ⟨ty,nullable⟩ coll
  if let some form := call.json then
    let x ← pgFormSelection (.jsonConstruct form) args (call.args.map pgStringLiteral)
    let some coll := calcColl x.inputs x.result.base | throw .unsupported
    return mk x.result.base true coll
  if call.withinGroup then
    if call.name == "mode" || call.name == "percentile_cont" || call.name == "percentile_disc" then
      let [key] := sortTypes | throw .unsupported
      let some sortColl := (ds.drop n).head? | throw .unsupported
      let mut vector := false
      if call.name == "mode" then
        unless args.isEmpty do throw .unsupported
      else
        let [a] := args | throw .unsupported
        if a.base.any (·.isArray) then
          unless a.base.any (fun t => implicitCast t.arrayElement .doublePrecision) do throw .unsupported
          vector := true
        else unless a.base.any (implicitCast · .doublePrecision) do throw .unsupported
      let result ← if call.name == "percentile_cont" then
        if implicitCast key .doublePrecision then pure ScalarType.doublePrecision
        else if key.unmodified == .interval [] then pure (.interval [])
        else throw .unsupported
        else pure key.unmodified
      let ty := if vector then result.asArray else result
      return mk ty true (ty.collationResult sortColl).identity
    unless ["rank","dense_rank","percent_rank","cume_dist"].contains call.name &&
      n == sortTypes.length && !sortTypes.isEmpty do throw .unsupported
    unless (args.zip sortTypes).all (fun (a,t) => a.base.any (fun v => v.unmodified == t.unmodified)) do throw .unsupported
    let result := if ["rank","dense_rank"].contains call.name then ScalarType.int64 else .doublePrecision
    return mk result false none
  if call.name == "count" then
    if n == 0 then throw .wrongObject
    if n > 1 then throw .undefined
  if call.distinct then
    unless call.sort.all call.args.contains && (args.zip ds).all (fun (a,c) =>
      let t := a.base.getD .text
      comparable true t t (t.collationResult c)) do throw .unsupported
  if call.name == "string_agg" then
    unless n == 2 do throw .unsupported
    let ty ← if args.all (acceptsInput · .text) then pure ScalarType.text
      else if args.all (fun a => a.base == some .bytea) then pure .bytea else throw .unsupported
    let some coll := calcColl [ty,ty] ty | throw .unsupported
    return mk ty true coll
  let [a] := args | throw .unsupported
  let some ty := a.base | throw .unsupported
  let some c := ds.head? | throw .unsupported
  if call.name == "array_agg" then
    let out := ty.unmodified.asArray
    return mk out true (out.collationResult c).identity
  let some fn := ([AggregateFn.count,.avg,.sum,.min,.max] : List AggregateFn).find? (fun fn => name fn == call.name) | throw .unsupported
  let some result := signature fn ty | throw .unsupported
  unless comparable call.distinct ty result c do throw .unsupported
  return mk result (fn != .count) (result.collationResult c).identity

def directExpr : Advanced.Expr → Bool
  | .countAll | .aggregate .. | .filteredAggregate .. => true
  | .binary op l r => arithmetic op && (directExpr l || directExpr r)
  | e => (invocation e).isSome

def direct : Advanced.SelectItem → Bool
  | .expression e _ => directExpr e
  | _ => false

def decoratedQuery (q : Advanced.Query) : Bool :=
  let decorated : Advanced.Expr → Bool := fun e => match e with
    | .filteredAggregate a _ => (invocation a).isSome
    | _ => (invocation e).isSome
  match q.body with
  | .select s => s.groupBy.any (fun e => e matches .pgScalar (.grouping ..) _) ||
      s.items.any (fun i => match i with | .expression e _ => decorated e | _ => false)
  | _ => false

def groupedItem : Advanced.SelectItem → Bool
  | .expression (.column ..) _ => true
  | item => direct item

def handles (q : Advanced.Query) : Bool :=
  match q.body with
  | .select s =>
      (if s.groupBy.isEmpty then s.items.any direct && s.items.all direct
       else !s.items.isEmpty && s.items.all groupedItem)
  | _ => false

def resultType (fn : AggregateFn) (base : ScalarType) (c : CollationDerivation) : OutputColumn :=
  ⟨name fn, ⟨base, fn != .count⟩, if base.collatable then c.identity else none⟩

def countColumn : OutputColumn := ⟨"count", ⟨.int64, false⟩, none⟩

/-- Direct arguments of an ordered-set aggregate may depend on grouping columns.
The expression checker still resolves each variable in the complete source scope. -/
def groupedArgument (keys : List WindowColumn) : Nat → Advanced.Expr → Bool
  | 0, _ => false
  | _, .column q n s => keys.contains ⟨n,q,s⟩
  | _, .literal _ | _, .parameter _ | _, .decimal _ | _, .null => true
  | fuel+1, .cast e _ | fuel+1, .unary _ e | fuel+1, .collate e _ => groupedArgument keys fuel e
  | fuel+1, .binary _ a b => groupedArgument keys fuel a && groupedArgument keys fuel b
  | fuel+1, .call _ es => es.all (groupedArgument keys fuel)
  | _, _ => false

def argumentScope (scope : Scope) (keys : List WindowColumn) (call : Invocation) : Scope :=
  if !call.withinGroup || call.args.all (groupedArgument keys 256) then scope else .empty

inductive BareValid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) (keys : List WindowColumn) : Advanced.Expr → OutputColumn → List Parameter → Prop where
  | decorated (written : invocation e = some call)
      (direct : ExprListValidCore (QueryValid profile catalog params) params []
        (argumentScope scope keys call) call.args types us)
      (directCollations : ExprCollationListValidCore (QueryValid profile catalog params) profile params []
        (argumentScope scope keys call) call.args types ds)
      (sorting : ExprListValidCore (QueryValid profile catalog params) params [] scope call.sort st vs)
      (sortCollations : ExprCollationListValidCore (QueryValid profile catalog params) profile params [] scope call.sort st cs)
      (resolution : decoratedResult call (types ++ st) (ds ++ cs) = .ok col) :
      BareValid profile catalog params scope keys e col (us ++ vs)
  | star : BareValid profile catalog params scope keys .countAll countColumn []
  | arg (typed : ExprValidCore (QueryValid profile catalog params) params [] scope arg t uses)
      (collation : ExprCollationValidCore (QueryValid profile catalog params) profile params [] scope arg t c)
      (chosen : signature fn (projectedType t).base = some result)
      (comparison : comparable distinct (projectedType t).base result c = true) :
      BareValid profile catalog params scope keys (.aggregate fn arg distinct) (resultType fn result c) uses

inductive ValueValid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) (keys : List WindowColumn) : Advanced.Expr → OutputColumn → List Parameter → Prop where
  | bare (arg : BareValid profile catalog params scope keys e c uses) : ValueValid profile catalog params scope keys e c uses
  | filtered (arg : BareValid profile catalog params scope keys e c uses)
      (filter : PredicateValidCore (QueryValid profile catalog params) profile params [] scope (some f) filterUses) :
      ValueValid profile catalog params scope keys (.filteredAggregate e f) c (uses ++ filterUses)

  | constant (leaf : scalarLeaf e = true)
      (typing : ExprValidCore NoSubqueries params [] .empty e (some t) uses)
      (numeric : t.base.numericRank.isSome = true) :
      ValueValid profile catalog params scope keys e ⟨(outputLabel e).2,t,none⟩ uses
  | arithmeticExpr (operation : arithmetic op = true)
      (left : ValueValid profile catalog params scope keys l a us)
      (right : ValueValid profile catalog params scope keys r b vs)
      (numeric : a.type.base.numericRank.isSome && b.type.base.numericRank.isSome)
      (result : binarySignature op (some a.type) (some b.type) = some (some t)) :
      ValueValid profile catalog params scope keys (.binary op l r) ⟨"?column?",t,none⟩ (us ++ vs)

/-- An input column wins over a conflicting SELECT label in GROUP BY. Exact
column spellings suffice for this rule; aliases and positional keys require
separate analysis when input name lookup fails. -/
inductive GroupKeys (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) : List Advanced.Expr → List WindowColumn → Prop where
  | nil : GroupKeys profile catalog params scope [] []
  | cons (typed : ExprValidCore (QueryValid profile catalog params) params [] scope
        (.column qualifier n schema) (some t) [])
      (collation : ExprCollationValidCore (QueryValid profile catalog params) profile params [] scope
        (.column qualifier n schema) (some t) c)
      (comparison : comparable true t.base t.base c = true)
      (tail : GroupKeys profile catalog params scope rest keys) :
      GroupKeys profile catalog params scope (.column qualifier n schema :: rest) (⟨n,qualifier,schema⟩ :: keys)

inductive ItemsValid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) (keys : List WindowColumn) :
    List Advanced.SelectItem → List OutputColumn → List Parameter → Prop where
  | nil : ItemsValid profile catalog params scope keys [] [] []
  | cons (head : ValueValid profile catalog params scope keys e c uses)
      (label : ∀ n ∈ alias, n ≠ "" ∧ n.utf8ByteSize < 64)
      (tail : ItemsValid profile catalog params scope keys remaining rest restUses) :
      ItemsValid profile catalog params scope keys (.expression e alias :: remaining)
        ({c with name := alias.getD c.name} :: rest) (uses ++ restUses)
  | column (member : (⟨n, qualifier, schema⟩ : WindowColumn) ∈ keys)
      (item : ItemsValidCore (QueryValid profile catalog params) profile params [] scope
        [.expression (.column qualifier n schema) alias] cols uses)
      (tail : ItemsValid profile catalog params scope keys remaining rest restUses) :
      ItemsValid profile catalog params scope keys (.expression (.column qualifier n schema) alias :: remaining)
        (cols ++ rest) (uses ++ restUses)

/-- SQL92 bare output labels and one-based integer positions sort by an existing
target. A duplicate label is omitted here because equivalent transformed
target lists require additional identity evidence. -/
def sortTarget (out : List OutputColumn) (e : Advanced.Expr) : Option OutputColumn :=
  match sortSyntax e with
  | .integer p => if p > 0 then out[p.toNat - 1]? else none
  | .expression =>
    match e with
    | .column none n none => match out.filter (fun c => c.name == n) with | [c] => some c | _ => none
    | _ => none
  | _ => none

def sortable (c : OutputColumn) : Bool :=
  c.type.base.orderable && (!c.type.base.collatable || c.collation.isSome)

inductive OrdersValid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) (keys : List WindowColumn) (out : List OutputColumn) :
    List Advanced.OrderBy → List Parameter → Prop where
  | nil : OrdersValid profile catalog params scope keys out [] []
  | target (direction : SortDirection.stock desc = true) (resolved : sortTarget out e = some c) (orderable : sortable c = true)
      (tail : OrdersValid profile catalog params scope keys out rest other) :
      OrdersValid profile catalog params scope keys out (⟨e,desc,nulls⟩ :: rest) other
  | group (direction : SortDirection.stock desc = true) (member : (⟨n,q,s⟩ : WindowColumn) ∈ keys)
      (input : q.isSome || out.all (fun c => c.name != n))
      (tail : OrdersValid profile catalog params scope keys out rest other) :
      OrdersValid profile catalog params scope keys out (⟨.column q n s,desc,nulls⟩ :: rest) other
  | aggregate (direction : SortDirection.stock desc = true) (value : ValueValid profile catalog params scope keys e c uses) (orderable : sortable c = true)
      (tail : OrdersValid profile catalog params scope keys out rest other) :
      OrdersValid profile catalog params scope keys out (⟨e,desc,nulls⟩ :: rest) (uses ++ other)

/-- Numeric HAVING comparisons allow aggregate results, explicit grouped
columns and independently checked scalar expressions without outer inputs. -/
inductive NumericOperand (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) (keys : List WindowColumn) : Advanced.Expr → List Parameter → Prop where
  | aggregate (typed : ValueValid profile catalog params scope keys e c uses) (numeric : c.type.base.numericRank.isSome) :
      NumericOperand profile catalog params scope keys e uses
  | column (member : (⟨n,q,s⟩ : WindowColumn) ∈ keys)
      (typed : ExprValidCore (QueryValid profile catalog params) params [] scope (.column q n s) (some t) uses)
      (numeric : t.base.numericRank.isSome) : NumericOperand profile catalog params scope keys (.column q n s) uses
  | closed (typed : ExprValidCore (QueryValid profile catalog params) params [] .empty e (some t) uses)
      (collation : ExprCollationValidCore (QueryValid profile catalog params) profile params [] .empty e (some t) c)
      (numeric : t.base.numericRank.isSome) : NumericOperand profile catalog params scope keys e uses

def numericComparison (op : BinOp) : Bool := [.eq,.ne,.lt,.le,.gt,.ge].contains op

inductive Having (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) (keys : List WindowColumn) : Option Advanced.Expr → List Parameter → Prop where
  | absent : Having profile catalog params scope keys none []
  | comparison (opSupported : numericComparison op)
      (l : NumericOperand profile catalog params scope keys left us)
      (r : NumericOperand profile catalog params scope keys right vs) :
      Having profile catalog params scope keys (some (.binary op left right)) (us ++ vs)
  | logic (opSupported : op = .and ∨ op = .or)
      (l : Having profile catalog params scope keys (some left) us)
      (r : Having profile catalog params scope keys (some right) vs) :
      Having profile catalog params scope keys (some (.binary op left right)) (us ++ vs)

mutual
  inductive Derivation (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) :
      Advanced.Query → List OutputColumn → List Parameter → Prop where
    | plain (wellFormed : WellFormedEnvironment catalog params) (collations : CollationEnvironment profile catalog)
        (supported : SupportedEnvironment catalog params) (hasGrouping : items.any direct = true ∨ groups ≠ [])
        (source : Input profile catalog params src scope sourceUses)
        (expanded : groupingShape groups = some shape)
        (grouping : GroupKeys profile catalog params scope shape.keys keys)
        (columns : ItemsValid profile catalog params scope keys items out itemUses)
        (predicate : CorrelatedContract.Condition profile catalog params [scope] whereClause condUses)
        (condition : Having profile catalog params scope keys hav havUses)
        (ordering : OrdersValid profile catalog params scope keys out orders orderUses)
        (lim : PaginationValidCore (QueryValid profile catalog params) profile params [] limit limUses)
        (off : PaginationValidCore (QueryValid profile catalog params) profile params [] offset offUses)
        :
        Derivation profile catalog params ⟨.select ⟨items, src, whereClause, groups, hav, false, []⟩,
          [], false, orders, limit, offset, [], offsetFirst⟩ (groupedOutputs shape items out)
          (itemUses ++ sourceUses ++ condUses ++ havUses ++ orderUses ++
            (if offsetFirst then offUses ++ limUses else limUses ++ offUses))
  
  inductive Input (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) :
      Option Advanced.From → SelectContract.Scope → List Parameter → Prop where
    | base (source : SourceValid profile catalog params [] src scope uses) :
        Input profile catalog params src scope uses
    | derived (child : Derivation profile catalog params q out uses) (name : alias ≠ "")
        (aliases : ColumnAliasesValid columns out) :
        Input profile catalog params (some (.derived q alias columns false))
          (SelectContract.Scope.ofOutput alias (renameOutput columns out)) uses
    | anonymous (child : Derivation profile catalog params q out uses) :
        Input profile catalog params (some (.derivedAnonymous q false)) (SelectContract.Scope.ofAnonymousOutput out) uses
end

def Valid (p : Profile) (c : Catalog) (params : SelectContract.ParameterEnv) (q : Advanced.Query) (out : List OutputColumn) :=
  ∃ uses, Derivation p c params q out uses ∧ ParameterOrder uses

structure Certificate (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) where
  output : List OutputColumn
  valid : Valid profile catalog params q output

end SQLean.AggregateContract
