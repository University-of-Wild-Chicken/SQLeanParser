import SQLean.CopyContract.Spec
import SQLean.MergeFieldContract.Spec

/-! A descriptor-aware COPY TO rule. Keep the skeleton that checks the
INSERT source and conflict arbiter separate from the simultaneous
assignments. Neither bounds nor right-hand sides may read another range. -/
namespace SQLean.CopyContract.Field
open Advanced SelectContract MergeFieldContract

structure Plan where
  target : MutationRelation
  writes : List MutationSet
  returning : List Advanced.SelectItem
  input : Option MutationTree

private def plain (xs : List Advanced.Assignment) : List MutationSet :=
  xs.map fun a => .single ⟨a.column,[]⟩ a.value

/-- Recover an equivalent written tree for compact statements that
already parsed but need a descriptor to type their whole-row writes. -/
def written? : CopySubject → Option MutationTree
  | .mutation tree => some tree
  | .statement (.update u) => do
    guard (u.fromSource.isNone && u.whereClause.isNone)
    let target : MutationRelation := ⟨u.schema.toList ++ [u.table],.descendants,u.alias⟩
    return .update target (plain u.assignments) none none u.returning
  | .statement (.insert i) => do
    let some ⟨some (.columns ns),.update xs none,none⟩ := i.onConflict | none
    let keys := ns.map fun n => WrittenIndexKey.mk (.column n) none none [] none none
    let t : MutationRelation := ⟨i.schema.toList ++ [i.table],.descendants,i.alias⟩
    let conflict := (some (WrittenConflictTarget.index keys none), WrittenConflictAction.update (plain xs) none)
    return .insert ⟨t,i.columns.map (⟨·,[]⟩),i.overriding,i.source,none,some conflict,i.returning⟩
  | _ => none

private def scalar : Advanced.Expr → Bool
  | .literal _ | .null | .decimal _ => true
  | _ => false

private def literalRows : MutationTree → Bool
  | .selectQuery ⟨.values vs,[],false,[],none,none,[],false⟩ none => vs.all (·.all scalar)
  | _ => false

/-- Preserve every input column and the original arbiter. SELECT reads
only a preceding VALUES binding. No dropped field can affect its scope. -/
private def inputOK (names : List Name) : InsertSource → Bool
  | .query ⟨.select ⟨items,some (.table n _ _ none),w,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    names.contains n && w.all scalar && items.all (fun
      | .expression (.column ..) _ => true
      | .expression e _ => scalar e
      | _ => false)
  | src => (MutationTreeContract.oneInput src).any (·.all scalar)

private def insertPlan (bs : List (MutationCTE × MutationTree)) (cmd : WrittenInsert) : Option Plan := do
  guard (cmd.intoTarget.isNone && cmd.overriding.isNone)
  let some (some (.index keys none),.update sets none) := cmd.conflict | none
  guard (!keys.isEmpty && keys.all fun k => k.term matches .column _)
  guard (!cmd.columns.isEmpty && cmd.columns.all (·.steps.isEmpty))
  guard (bs.all fun (h,q) => h.search.isNone && h.cycle.isNone && literalRows q)
  guard (inputOK (bs.map (·.1.name)) cmd.source)
  let input := MutationTree.insert {cmd with returning := [], conflict := some (some (.index keys none),.nothing)}
  return ⟨cmd.target,sets,cmd.returning,some (if bs.isEmpty then input else .common false bs input)⟩

def plan : MutationTree → Option Plan
  | .update t sets none none ret => some ⟨t,sets,ret,none⟩
  | .insert cmd => do
    if cmd.conflict.isSome then return ← insertPlan [] cmd
    guard (cmd.overriding.isNone && cmd.intoTarget.isNone && !cmd.columns.isEmpty)
    let vs ← MutationTreeContract.oneInput cmd.source
    guard (cmd.columns.length == vs.length)
    let writes := (cmd.columns.zip vs).map fun (t,v) => MutationSet.single t v
    return ⟨cmd.target,writes,cmd.returning,none⟩
  | .common false bs (.insert cmd) => insertPlan bs cmd
  | _ => none

def outside := Failure.unsupported ⟨"copy.field_scope","The COPY mutation needs further composite assignment or expression rules"⟩

private def expand : MutationSet → Except Failure (List (MutationColumnTarget × Advanced.Expr))
  | .single t e => pure [(t,e)]
  | .multiple ts rhs => do
    let some vs := MutationTreeContract.assignmentValues rhs | throw outside
    if ts.length != vs.length then
      throw (.invalid ⟨"postgresql.42601","The assignment row and target list have different widths"⟩)
    return ts.zip vs

private def simpleIndex : Subscript → Bool
  | .index (.literal (.int n)) => n ≤ 2147483647
  | _ => false

private def simplePath (t : MutationColumnTarget) : Bool :=
  t.steps.all fun
    | .field _ => true
    | .subscripts xs => xs.all simpleIndex
    | _ => false

private def rowType (rows : Catalog) (t : DataType) : Option CatalogTable := do
  let .named ns n := t.name.scalarBase.inStockCatalog | none
  guard t.modifiers.isEmpty
  MergeFieldContract.resolve rows n ns

/-- For a whole anonymous row assignment and arrays of explicitly
cast rows, derive precisely the scalar writes in descriptor order.
The synthetic indices enumerate ARRAY elements and introduce no reads. -/
private def fields (t : MutationColumnTarget) (row : CatalogTable) (vs : List Advanced.Expr) :
    Except Failure (List (MutationColumnTarget × Advanced.Expr)) := do
  unless !vs.isEmpty && vs.length == row.columns.length && vs.all scalar do throw outside
  return (row.columns.zip vs).map fun (f,e) => (⟨t.name,t.steps ++ [.field f.name]⟩,e)

private def project (rows : Catalog) (table : CatalogTable) (t : MutationColumnTarget) (e : Advanced.Expr) :
    Except Failure (List (MutationColumnTarget × Advanced.Expr)) := do
  unless simplePath t do throw outside
  if scalar e then return [(t,e)]
  unless t.steps.isEmpty do throw outside
  let ty ← fieldType table t.name
  let some row := rowType rows ty | throw needsRow
  match e with
  | .row vs =>
    if ty.name.isArray then throw outside
    fields t row vs
  | .array vs =>
    unless ty.name.isArray && !vs.isEmpty do throw outside
    let parts ← vs.zipIdx.mapM fun (v,i) => do
      let .cast (.row es) cast := v | throw outside
      unless !cast.name.isArray && rowType rows cast == some row do throw outside
      fields ⟨t.name,[.subscripts [.index (.literal (.int (i+1)))]]⟩ row es
    return parts.flatten
  | _ => throw outside

def assignments (rows : Catalog) (table : CatalogTable) (p : Plan) : Except Failure Request := do
  let pairs := (← p.writes.mapM expand).flatten
  unless !pairs.isEmpty && pairs.all (fun (t,_) =>
      !t.steps.isEmpty || (pairs.filter (·.1.name == t.name)).length == 1) do throw outside
  let xs := (← pairs.mapM fun (t,e) => project rows table t e).flatten
  return ⟨table.name,table.schema,p.target.alias,none,.literal (.bool true),none,xs.map Prod.fst,xs.map Prod.snd⟩

private def readPath : Advanced.Expr → Option MutationColumnTarget
  | .column none n none => some ⟨n,[]⟩
  | .subscript base xs => do
    let t ← readPath base
    guard (xs.all simpleIndex)
    return ⟨t.name,t.steps ++ [.subscripts xs]⟩
  | .fieldSelect base n => do
    let t ← readPath base
    return ⟨t.name,t.steps ++ [.field n]⟩
  | _ => none

def result (rows : Catalog) (table : CatalogTable) : Advanced.SelectItem → Except Failure OutputColumn
  | .expression e alias => do
    let some t := readPath e | throw outside
    -- A missing base name may instead denote the whole row or a system column.
    unless table.columns.any (·.name == t.name) do throw outside
    -- Array subscripts preserve the last column or field name. For
    -- example, (payload).items[1] exposes "items" without an AS label.
    let name := t.steps.foldl (fun label step => match step with
      | .field attr => attr
      | _ => label) t.name
    let ty ← descend rows (← fieldType table t.name) t.steps
    let nullable := !t.steps.isEmpty || table.columns.any (fun c =>
      c.name == t.name && c.nullable.getD true && !c.primaryKey && !table.primaryKey.contains c.name)
    return {name := alias.getD name, type := ⟨ty,nullable⟩}
  | _ => throw outside

/-- No untyped reference can be hidden by projecting away non-scalar
columns during the INSERT check. In particular keep all key columns. -/
def safeProjection (ts : Catalog) (p : Plan) (table : CatalogTable) : Bool :=
  let available := fun (t : CatalogTable) =>
    (t.columns.filter (fun c => (concreteType c.type).isSome)).map Column.name
  ts.all (fun t => t.columnCollations.isEmpty && t.keys.all (·.all (available t).contains)) &&
  (p.input.isNone || p.target.alias.getD table.name != "excluded") &&
  (match p.input with
    | some (.insert cmd) | some (.common _ _ (.insert cmd)) =>
      cmd.columns.all (fun t => (available table).contains t.name) &&
      match cmd.conflict with
      | some (some (.index keys _),_) => keys.all fun k => match k.term with
        | .column n => (available table).contains n
        | _ => false
      | _ => false
    | none => true
    | _ => false)

def Input (p : Profile) (ts : Catalog) : Option MutationTree → Prop
  | none => True
  | some tree => ∃ out, MutationTreeContract.Valid p (scalars ts) [] tree out

structure Certificate (p : Profile) (ts rows : Catalog) (s : State) (cmd : CopyCommand) where
  tree : MutationTree
  subject : written? cmd.subject = some tree
  eligible : subjectOK cmd.subject cmd.fromInput cmd.predicate = true
  direction : cmd.fromInput = false ∧ cmd.predicate = none
  returns : producesRows tree = true
  bound : writeBound ts tree = true
  catalog : wellFormed ts s = true
  access : writeAccess ts s = true
  channel : endpoint s cmd.fromInput cmd.endpoint = .ok ()
  preparation : prepare ts s cmd = .ok ()
  format : Options
  settings : options cmd.fromInput cmd.options = .ok format
  layout : CatalogWellFormed (ts ++ rows)
  environment : WellFormedEnvironment (scalars ts) [] ∧ SupportedEnvironment (scalars ts) [] ∧ CollationEnvironment p (scalars ts)
  action : Plan
  extracted : plan tree = some action
  table : CatalogTable
  found : (MutationTreeContract.relationName action.target.path).bind
    (fun (n,ns) => MergeFieldContract.resolve ts n ns) = some table
  safe : safeProjection ts action table = true
  source : Input p ts action.input
  request : Request
  expanded : assignments (ts ++ rows) table action = .ok request
  leaves : List OutputColumn
  paths : MergeFieldContract.leaves (ts ++ rows) table request = .ok leaves
  bounds : Bounds p (scalars ts) [] .empty (groups request.targets) []
  writes : MutationContract.WriteRow p (scalars ts) [] [] .empty request.values leaves []
  columns : List OutputColumn
  returning : action.returning.mapM (result (ts ++ rows) table) = .ok columns
  forced : forceColumns format (columns.map OutputColumn.name) (columns.map OutputColumn.name) = .ok ()

theorem Certificate.width (c : Certificate p ts rows s cmd) :
    c.request.values.length = c.leaves.length := by
  simpa using MutationContract.WriteInputs.width c.writes

theorem Certificate.feasible (c : Certificate p ts rows s cmd) : CopyContract.feasible cmd = true := by
  have ho : validOptions cmd = true := by simp [validOptions,c.settings]
  simp [CopyContract.feasible, ho, destination_ok c.channel,
    c.eligible]

theorem Certificate.requires (c : Certificate p ts rows s cmd)
    (path : writeName c.tree = some (n,ns)) : Required.Binds n ns ts := by
  have h := c.bound
  unfold writeBound at h
  rw [path] at h
  exact List.any_eq_true.mp h

end SQLean.CopyContract.Field
