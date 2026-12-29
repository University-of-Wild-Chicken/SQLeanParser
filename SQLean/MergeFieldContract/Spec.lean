import SQLean.MutationContract.Spec

/-! PostgreSQL composite INSERT paths in MERGE and one direct VALUES row.
The destination namespace selects each base column. Only the source
namespace contributes reads to the nonmatched condition, bounds and RHS. -/
namespace SQLean.MergeFieldContract
open Advanced SelectContract MutationContract

structure Request where
  table : Name
  schema : Option Name
  alias : Option Name
  source : Option From
  join : Advanced.Expr
  condition : Option Advanced.Expr
  targets : List MutationColumnTarget
  values : List Advanced.Expr

private def relation : List Name → Option (Name × Option Name)
  | [n] => some (n,none)
  | [s,n] => some (n,some s)
  | _ => none

def request? : Advanced.Statement → Option Request
  | .merge m => do
    let [⟨condition,.insertFields ts es _⟩] := m.clauses | none
    return ⟨m.table,m.schema,m.alias,some m.source,m.on,condition,ts,es⟩
  | .mutationTree (.merge t src onExpr [⟨condition,.insertFields ts es _⟩]) => do
    let (table,schema) ← relation t.path
    return ⟨table,schema,t.alias,some src,onExpr,condition,ts,es⟩
  | .mutationTree (.insert cmd) => do
    guard (cmd.intoTarget.isNone && cmd.conflict.isNone && cmd.returning.isEmpty)
    guard (cmd.columns.any fun t => t.steps.any fun x => x matches .field _)
    let (table,schema) ← relation cmd.target.path
    let vs ← match cmd.source with
      | .values [vs] => some vs
      | .valuesWithDefaults [vs] => some (vs.map (·.getD .setToDefault))
      | _ => none
    return ⟨table,schema,cmd.target.alias,none,.literal (.bool true),none,cmd.columns,vs⟩
  | _ => none

def resolve (rows : Catalog) (name : Name) (schema : Option Name) : Option CatalogTable :=
  match rows.filter (·.matchesReference name schema) with
  | [row] => some row
  | _ => none

def fieldType (row : CatalogTable) (n : Name) : Except Failure Advanced.DataType := do
  let some col := row.columns.find? (·.name == n)
    | throw (.invalid ⟨"postgresql.42703","The target row does not contain this attribute"⟩)
  return col.type

def needsRow := Failure.unsupported ⟨"merge_field_descriptor","A named row needs an exposed composite descriptor"⟩

private def notComposite := Failure.invalid ⟨"postgresql.42804","The target type cannot receive this field assignment"⟩

/-- Lookup descends through the actual declared types. One run of
brackets subscripts one array, even for a multidimensional declaration.
A slice retains the array identity and cannot expose a row field. -/
def descend (rows : Catalog) (t : DataType) : List RoutineNameStep → Except Failure ScalarType
  | [] => do
    let some leaf := concreteType t | throw needsRow
    return leaf
  | .star :: _ => .error (.invalid ⟨"postgresql.0A000","A target cannot expand a row"⟩)
  | .field field :: rest => do
    if t.name.isArray then throw notComposite
    let .named ns n := t.name.inStockCatalog | throw notComposite
    let some row := resolve rows n ns | throw needsRow
    unless t.modifiers.isEmpty do throw needsRow
    descend rows (← fieldType row field) rest
  | .subscripts xs :: rest => do
    unless t.name.isArray do
      if let .named ns n := t.name.inStockCatalog then
        if (resolve rows n ns).isSome then throw notComposite
      throw (.unsupported ⟨"write_subscript_type","The target requires its subscripting handler"⟩)
    if xs.isEmpty || xs.length > 6 then
      throw (.invalid ⟨"write_dimensions","Array writes require one to six dimensions"⟩)
    let next := if xs.any Subscript.isSlice then t else {t with name := t.name.scalarBase}
    descend rows next rest

def groups (ts : List MutationColumnTarget) : List (List Subscript) :=
  ts.flatMap fun t => t.steps.filterMap fun step => match step with
    | .subscripts xs => some xs
    | _ => none

/-- Multiple partial assignments may share a base column. A whole-column
assignment requires an exclusive occurrence of its column name. -/
def leaves (rows : Catalog) (target : CatalogTable) (r : Request) : Except Failure (List OutputColumn) := do
  unless r.targets.all (fun t => !t.steps.isEmpty || (r.targets.filter (·.name == t.name)).length == 1) do
    throw (.invalid ⟨"postgresql.42701","A whole target column is assigned more than once"⟩)
  unless r.targets.length == r.values.length do
    throw (.invalid ⟨"postgresql.42601","The INSERT target list and value list disagree in width"⟩)
  if (r.targets.zip r.values).any (fun (t,e) => !t.steps.isEmpty && (e matches .setToDefault)) then
    throw (.invalid ⟨"postgresql.0A000","A partial column assignment cannot receive DEFAULT"⟩)
  r.targets.mapM fun t => do
    let leaf ← descend rows (← fieldType target t.name) t.steps
    return {name := t.name, type := ⟨leaf,true⟩}

/-- Only concrete scalar columns participate in ordinary expression
analysis. Guard every target read so this projection cannot change the
binding of an unqualified name. Nested queries need separate scopes. -/
def scalars (tables : Catalog) : Catalog :=
  tables.map fun t => {t with columns := t.columns.filter fun c => (concreteType c.type).isSome}

def localExpr (hidden : List Name) : Nat → Advanced.Expr → Bool
  | 0,_ => false
  | _+1,.literal _ | _+1,.null | _+1,.decimal _ | _+1,.parameter _ | _+1,.setToDefault => true
  | _+1,.column _ n _ => !hidden.contains n
  | fuel+1,.binary _ a b => localExpr hidden fuel a && localExpr hidden fuel b
  | fuel+1,.unary _ a | fuel+1,.cast a _ | fuel+1,.isNull a _ | fuel+1,.collate a _ => localExpr hidden fuel a
  | fuel+1,.array xs => xs.all (localExpr hidden fuel)
  | _+1,_ => false

def isolated (fuel : Nat) (tables : Catalog) (t : CatalogTable) (r : Request) : Bool :=
  let hidden := (t.columns.filter fun c => (concreteType c.type).isNone).map (·.name)
  let source := match r.source with
    | none => true
    | some (.table n alias _ ns) =>
      alias.getD n != r.alias.getD r.table && (resolve tables n ns).any fun s =>
        s.columns.all fun col => (concreteType col.type).isSome
    | some (.derived ⟨.values rows,[],false,[],none,none,[],false⟩ alias _ false) =>
      alias != r.alias.getD r.table && rows.all fun row => row.all (localExpr [] fuel)
    | _ => false
  source && localExpr hidden fuel r.join && r.condition.all (localExpr [] fuel) &&
    r.values.all (localExpr [] fuel) &&
    (groups r.targets).all (fun xs => (xs.flatMap Subscript.expressions).all (localExpr [] fuel))

inductive Bounds (p : Profile) (c : Catalog) (ps : SelectContract.ParameterEnv) (src : SelectContract.Scope) :
    List (List Subscript) → List Parameter → Prop where
  | nil : Bounds p c ps src [] []
  | cons (checked : SubscriptsValidCore (QueryValid p c ps) ps [] src xs xsUses)
      (collations : ExprCollationListValidCore (QueryValid p c ps) p ps [] src
        (xs.flatMap Subscript.expressions) types derivations)
      (tail : Bounds p c ps src rest uses) :
      Bounds p c ps src (xs :: rest) (xsUses ++ uses)

structure Certificate (p : Profile) (tables rows : Catalog) (ps : SelectContract.ParameterEnv)
    (stmt : Advanced.Statement) where
  request : Request
  extracted : request? stmt = some request
  table : CatalogTable
  found : resolve tables request.table request.schema = some table
  layout : CatalogWellFormed (tables ++ rows)
  supported : SupportedEnvironment (scalars tables) ps
  wellFormed : WellFormedEnvironment (scalars tables) ps
  collations : CollationEnvironment p (scalars tables)
  localReads : ∃ fuel, isolated fuel tables table request = true
  target : SelectContract.Scope
  source : SelectContract.Scope
  targetUses : List Parameter
  sourceUses : List Parameter
  joinUses : List Parameter
  conditionUses : List Parameter
  boundUses : List Parameter
  valueUses : List Parameter
  columns : List OutputColumn
  targetValid : SourceValid p (scalars tables) ps []
    (some (.table request.table request.alias [] request.schema)) target targetUses
  sourceValid : SourceValid p (scalars tables) ps [] request.source source sourceUses
  joined : MergeJoinValid p (scalars tables) ps [] (target ++ source) request.join joinUses
  condition : PredicateValidCore (QueryValid p (scalars tables) ps) p ps [] source request.condition conditionUses
  paths : leaves (tables ++ rows) table request = .ok columns
  bounds : Bounds p (scalars tables) ps source (groups request.targets) boundUses
  writes : WriteRow p (scalars tables) ps [] source request.values columns valueUses
  ordered : ParameterOrder (targetUses ++ sourceUses ++ joinUses ++ conditionUses ++ boundUses ++ valueUses)

theorem Certificate.width (c : Certificate p tables rows ps stmt) :
    c.request.values.length = c.columns.length := by
  simpa using WriteInputs.width c.writes

theorem blocked (input : request? stmt = some r) (found : resolve tables r.table r.schema = some table)
    (bad : leaves (tables ++ rows) table r = .error issue) :
    ¬ Nonempty (Certificate p tables rows ps stmt) := by
  rintro ⟨c⟩
  have eq := Option.some.inj (input.symm.trans c.extracted)
  subst r
  rw [Option.some.inj (found.symm.trans c.found),c.paths] at bad
  contradiction

end SQLean.MergeFieldContract
