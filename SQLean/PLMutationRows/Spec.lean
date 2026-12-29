import SQLean.CopyContract.FieldSpec

/-! A PL/pgSQL body judgment for a single RETURNING mutation or an
immediate projection of that mutation through a named CTE. Shared field
assignment rules concern the SQL tree. No COPY channels, fictitious
privileges, installation state or successful invocation are assumed. -/
namespace SQLean.PLMutationRows
open Advanced SelectContract MergeFieldContract

inductive Route where
  | returnQuery
  | recordLoop (recordName : Name)
  | iteration (variables : List Name)
  | returnNext (strict : Bool)
  | store (strict : Bool) (table : Name) (schema : Option Name)
  deriving Repr, BEq

/-- The CTE binds the RETURNING columns positionally. The outer
SELECT retains each input alias and its possibly different label. -/
structure Projection where
  name : Name
  aliases : List Name
  items : List (Name × Name)

structure Site where
  locals : List (Name × DataType)
  route : Route
  tree : MutationTree
  cte : Option Projection

private def local? : PLDeclaration → Option (Name × DataType)
  | .scalar ⟨n,t,false,false,none⟩ => some (n,t)
  | _ => none

private def identifier? : Name × Option Name → Option Name
  | (n,none) => some n
  | _ => none

private def first? : PLProgram → Option (MutationTree × PLDestination × PLProgram)
  | .mutationRows tree dest next => some (tree,dest,next)
  | .writeTree tree (some (strict,targets)) next => do
    return (tree,.into strict (← targets.mapM identifier?),next)
  | .mutation cmd (some (strict,targets)) next => do
    return (← CopyContract.Field.written? (.statement cmd),.into strict targets,next)
  | _ => none

private def route? (inline : Bool) (names : List Name) :
    PLDestination → PLProgram → Option Route
  | .returnRows,.done => if inline then none else some .returnQuery
  | .into strict targets,.returnNextOutputs .done =>
    if !inline && targets == names then some (.returnNext strict) else none
  | .into strict targets,.mutation (.insert i) none .done => do
    guard (inline && targets == names && i.columns.isEmpty && i.alias.isNone &&
      i.onConflict.isNone && i.overriding.isNone && i.returning.isEmpty)
    let .values [values] := i.source | none
    guard (values == names.map (fun n => Advanced.Expr.column none n none))
    return .store strict i.table i.schema
  | _,_ => none

private def projected? (names : List Name) : Advanced.SelectItem → Option (Name × Name)
  | .expression (.column none n none) alias =>
    if names.contains n then some (n,alias.getD n) else none
  | _ => none

/-- A complete alias list and a simple projection from the sole
nonrecursive binding. No other range or expression contributes a field. -/
def unpack? (tree : MutationTree) : Option (MutationTree × Option Projection) := do
  match tree with
  | .common false [(h,write)] (.selectQuery q none) =>
    guard (h.materialized.isNone && h.search.isNone && h.cycle.isNone &&
      !h.columns.isEmpty && decide h.columns.Nodup)
    let .select sel := q.body | none
    guard (!sel.items.isEmpty && q == {body := .select {items := sel.items,source := some (.table h.name)}})
    let items ← sel.items.mapM (projected? h.columns)
    return (write,some ⟨h.name,h.columns,items⟩)
  | _ => return (tree,none)

private def block? (inline : Bool) (locals : List (Name × DataType)) (b : PLProgram) : Option Site := do
  let names := locals.map Prod.fst
  guard (!names.isEmpty && decide names.Nodup && !names.contains "found")
  let (tree,dest,next) ← first? b
  let route ← route? inline names dest next
  let (write,cte) ← unpack? tree
  guard (cte.all fun c => c.items.map Prod.fst == c.aliases &&
    c.aliases.all fun n => !names.contains n && n != "found")
  guard (locals.all fun (_,ty) => ty.modifiers.isEmpty &&
    (ty.name == .int || (route == .returnQuery && (ty.name == .bigInt || ty.name == .text))))
  return ⟨locals,route,write,cte⟩

def site? : Advanced.Statement → Option Site
  | .routine r => do
    guard (r.arguments.isEmpty && r.defaults.isEmpty && r.properties.isEmpty &&
      r.writtenTypes.isEmpty && r.typeColumns.isEmpty)
    let .table cols := r.result | none
    let .plpgsql body := r.body | none
    block? false cols body
  | .doBlock (.declared decls body .done) => do
    block? true (← decls.mapM local?) body
  | _ => none

structure Request where
  site : Site
  action : CopyContract.Field.Plan
  relation : Name
  schema : Option Name

def plan? (site : Site) : Option Request := do
  match site.tree with
  | .update .. => pure ()
  | .insert i => guard i.conflict.isSome
  | _ => none
  let action ← CopyContract.Field.plan site.tree
  let (name,schema) ← MutationTreeContract.relationName action.target.path
  guard (action.target.alias.isNone && !action.returning.isEmpty &&
    site.cte.all (fun c => c.name != name && c.aliases.length == action.returning.length))
  return ⟨site,action,name,schema⟩

def request? (stmt : Advanced.Statement) : Option Request :=
  (site? stmt).bind plan?

def bound (ts : Catalog) (r : Request) :=
  ts.any (·.matchesReference r.relation r.schema)

/-- PL variables cannot be confused with a table column. INSERT has no
range in its values list and the sink accepts the local variables in
declaration order, without defaults or conversions. -/
def destinations (ts : Catalog) (r : Request) (t : CatalogTable) : Bool := Id.run do
  let locals := r.site.locals.map Prod.fst
  let variables := match r.site.route with
    | .recordLoop variableName => variableName :: locals
    | .iteration names => names ++ locals
    | _ => locals
  unless t.columns.all (fun c => !variables.contains c.name && c.name != "found") do return false
  if let .store _ n s := r.site.route then
    let some sink := resolve ts n s | return false
    return sink.columns.length == locals.length &&
      sink.columns.all (fun c => concreteType c.type == some .int32)
  return true

def described (rows : Catalog) (t : CatalogTable) : Bool :=
  t.columns.all fun c => match c.type.name.scalarBase.inStockCatalog with
    | .named ns n => (resolve rows n ns).isSome
    | _ => true

def matchesRow (r : Request) (cols : List OutputColumn) : Bool :=
  decide (r.site.locals.map (fun x => concreteType x.2) = cols.map (fun c => some c.type.base))

/-- The projection's output names include explicit SELECT aliases. The
PL assignment and SETOF result descriptors are both positional. -/
def resultNames (r : Request) (cols : List OutputColumn) :=
  r.site.cte.map (fun c => c.items.map Prod.snd) |>.getD (cols.map OutputColumn.name)

structure Body (p : Profile) (ts rows : Catalog) (r : Request) where
  resolves : bound ts r = true
  layout : CatalogWellFormed (ts ++ rows)
  environment : WellFormedEnvironment (scalars ts) [] ∧ SupportedEnvironment (scalars ts) [] ∧
    CollationEnvironment p (scalars ts)
  table : CatalogTable
  lookup : resolve ts r.relation r.schema = some table
  descriptors : described rows table = true ∧ rows.all (described rows) = true
  destination : destinations ts r table = true
  projection : CopyContract.Field.safeProjection ts r.action table = true
  input : CopyContract.Field.Input p ts r.action.input
  assignment : MergeFieldContract.Request
  expanded : CopyContract.Field.assignments (ts ++ rows) table r.action = .ok assignment
  leaves : List OutputColumn
  paths : MergeFieldContract.leaves (ts ++ rows) table assignment = .ok leaves
  indices : Bounds p (scalars ts) [] .empty (groups assignment.targets) []
  writes : MutationContract.WriteRow p (scalars ts) [] [] .empty assignment.values leaves []
  columns : List OutputColumn
  returns : r.action.returning.mapM (CopyContract.Field.result (ts ++ rows) table) = .ok columns
  integer : columns.all (·.type.base == .int32) = true

structure Certificate (p : Profile) (ts rows : Catalog) (stmt : Advanced.Statement) where
  request : Request
  extracted : request? stmt = some request
  body : Body p ts rows request
  signature : matchesRow request body.columns = true

theorem Body.assignment_width (b : Body p ts rows r) :
    b.assignment.values.length = b.leaves.length := by
  simpa using MutationContract.WriteInputs.width b.writes

theorem Body.unique (a b : Body p ts rows r) : a.columns = b.columns := by
  have t := Option.some.inj (a.lookup.symm.trans b.lookup)
  have cols := a.returns
  rw [t,b.returns] at cols
  exact (Except.ok.inj cols).symm

theorem Certificate.width (c : Certificate p ts rows stmt) :
    c.request.site.locals.length = c.body.columns.length := by
  have eq := c.signature
  unfold matchesRow at eq
  simpa using congrArg List.length (of_decide_eq_true eq)

inductive Refutation (p : Profile) (ts rows : Catalog) (stmt : Advanced.Statement) where
  | missing (r : Request) (extracted : request? stmt = some r) (absent : bound ts r = false)
  | mismatch (r : Request) (extracted : request? stmt = some r) (b : Body p ts rows r)
      (query : r.site.route = .returnQuery) (wrong : matchesRow r b.columns = false)

theorem Refutation.excludes (bad : Refutation p ts rows stmt) :
    ¬ Nonempty (Certificate p ts rows stmt) := by
  rintro ⟨⟨q,shaped,proof,fit⟩⟩
  cases bad with
  | missing r found absent =>
    obtain rfl := Option.some.inj (found.symm.trans shaped)
    rw [proof.resolves] at absent
    contradiction
  | mismatch r found b _ wrong =>
    obtain rfl := Option.some.inj (found.symm.trans shaped)
    rw [b.unique proof,fit] at wrong
    contradiction

end SQLean.PLMutationRows
