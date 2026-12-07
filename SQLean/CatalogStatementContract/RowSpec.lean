import SQLean.CatalogStatementContract.Spec

/-! Direct projections from a registered base table with nominal columns. Field
order and type identities come from the complete table declaration. Scalar
predicates over built-ins use the single relation's built-in fields. A separate
rule resolves an enum comparison against the same registered enum. -/
namespace SQLean.CatalogStatementContract.Rows
open Advanced SelectContract
abbrev Snapshot := NominalContract.Snapshot

inductive Field where
  | ordinary (column : OutputColumn)
  | named (column : NominalContract.Column)
  | void (label : Name) (nullable : Bool)
  deriving Repr, BEq

def Field.name : Field → Name
  | .ordinary c => c.name | .named c => c.name | .void n _ => n

def Field.rename (n : Name) : Field → Field
  | .ordinary c => .ordinary {c with name := n} | .named c => .named {c with name := n}
  | .void _ nullable => .void n nullable

def Field.collation : Field → Option CollationId
  | .ordinary c => c.collation | .named _ | .void .. => none

def Field.comparable : Field → Bool
  | .ordinary c => c.type.base.orderable && (!c.type.base.collatable || c.collation.isSome)
  | .named c => !c.type.array && (c.type.base matches .enumeration _)
  | .void .. => false

def field (s : Snapshot) (t : CatalogTable) (c : Advanced.Column) : Option Field :=
  match concreteType c.type with
  | some b => some (.ordinary ⟨c.name, ⟨b, columnNullable t c⟩, tableColumnCollation t c b⟩)
  | none => (NominalContract.resolve s c.type).map fun b => .named ⟨c.name, b, columnNullable t c⟩

structure RowScope where
  table : CatalogTable
  alias : Option Name
  fields : List Field

def RowScope.scalar (s : RowScope) : Scope :=
  .ofTable s.table.identity s.alias (s.fields.filterMap (fun c => match c with | .ordinary v => some v | _ => none))

def RowScope.visible (s : RowScope) (qualifier schema : Option Name) : Bool :=
  match qualifier, schema with
  | none, none => true
  | some n, schema => (s.scalar.matchingRelations n schema).length == 1
  | none, some _ => false

private def unique? (cols : List Field) (n : Name) : Option Field :=
  match cols.filter (·.name == n) with | [c] => some c | _ => none

def RowScope.lookup (s : RowScope) (q : Option Name) (n : Name) (ns : Option Name) : Option Field :=
  if s.visible q ns then unique? s.fields n else none

def project (s : RowScope) : Advanced.SelectItem → Option (List Field)
  | .all qualifier ns => if s.visible qualifier ns then some s.fields else none
  | .expression (.column qualifier n ns) alias => do
    guard (alias.all NominalContract.nameOK)
    let c ← s.lookup qualifier n ns
    return [c.rename (alias.getD n)]
  | .expression .countAll alias => do
    guard (alias.all NominalContract.nameOK)
    return [.ordinary ⟨alias.getD "count", ⟨.int64,false⟩, none⟩]
  | _ => none

def sortField (s : RowScope) (out : List Field) (term : Advanced.OrderBy) : Option Field := do
  let .column qualifier n ns := term.expr | none
  if qualifier.isNone && ns.isNone && out.any (·.name == n) then unique? out n
  else s.lookup qualifier n ns

def namedColumn (s : RowScope) : Advanced.Expr → Option NominalContract.Target
  | .column q n ns => do
    let .named c ← s.lookup q n ns | none
    return c.type
  | _ => none

private def enumOperand (s : Snapshot) (params : SelectContract.ParameterEnv) (scope : RowScope)
    (target : NominalContract.Target) : Advanced.Expr → Option (List Parameter)
  | .literal (.text label) => if NominalContract.literalOK s target.base label then some [] else none
  | .null => some []
  | .parameter (.numbered n) => do
    let b ← params.find? (·.index == n)
    guard (0 < n && NominalContract.resolve s b.type == some target)
    return [.numbered n]
  | e => if namedColumn scope e == some target then some [] else none

def enumComparison (s : Snapshot) (params : SelectContract.ParameterEnv) (scope : RowScope)
    (op : BinOp) (left right : Advanced.Expr) : Option (List Parameter) := do
  guard ([BinOp.eq, .ne, .lt, .le, .gt, .ge].contains op)
  let t ← (namedColumn scope left).orElse fun _ => namedColumn scope right
  guard (!t.array && (t.base matches .enumeration _))
  return (← enumOperand s params scope t left) ++ (← enumOperand s params scope t right)

inductive Predicate (p : Profile) (s : Snapshot) (params : SelectContract.ParameterEnv) (scope : RowScope) :
    Option Advanced.Expr → List Parameter → Prop where
  | scalar (valid : PredicateValidCore NoSubqueries p params [] scope.scalar expr uses) : Predicate p s params scope expr uses
  | nullTest (bound : namedColumn scope e = some target) : Predicate p s params scope (some (.isNull e neg)) []
  | compare (bound : enumComparison s params scope op l r = some uses) : Predicate p s params scope (some (.binary op l r)) uses
  | connect (boolean : op = .and ∨ op = .or) (left : Predicate p s params scope (some l) lu)
      (right : Predicate p s params scope (some r) ru) : Predicate p s params scope (some (.binary op l r)) (lu ++ ru)
  | negate (inner : Predicate p s params scope (some e) uses) : Predicate p s params scope (some (.unary .not e)) uses

structure Form where
  name : Name
  schema : Option Name
  alias : Option Name
  items : List Advanced.SelectItem
  predicate : Option Advanced.Expr
  groups : List Advanced.Expr
  distinct : Bool
  distinctOn : List Advanced.Expr

def form? : Advanced.Query → Option Form
  | ⟨.select ⟨items, some (.table n a [] ns), cond, groups, none, distinct, keys⟩, [], false, _, _, _, [], _⟩ =>
    if !items.isEmpty && items.all (fun i => match i with | .all .. | .expression (.column ..) _ | .expression .countAll _ => true | _ => false)
      then some ⟨n,ns,a,items,cond,groups,distinct,keys⟩ else none
  | _ => none

private def input (scope : RowScope) : Advanced.Expr → Option Field
  | .column q n ns => scope.lookup q n ns
  | _ => none

private def unaliased : Advanced.SelectItem → Bool
  | .all .. => true
  | .expression (.column _ n _) alias => alias.all (· == n)
  | _ => false

private def outputKey (out : List Field) : Advanced.Expr → Bool
  | .column none n none => (unique? out n).isSome
  | _ => false

/-- With one input relation, its attributes are identified by column name.
GROUP BY resolves its input before output aliases. DISTINCT ON admits bare
input attributes when the projection preserves attribute names. -/
def clausesOK (scope : RowScope) (f : Form) (out : List Field) (sort : List Advanced.OrderBy) : Bool := Id.run do
  if !f.groups.isEmpty || f.items.any (fun i => i matches .expression .countAll _) then
    let some grouped := f.groups.mapM (input scope) | return false
    unless grouped.all Field.comparable && f.items.all (fun i => match i with
      | .expression .countAll _ => true
      | .expression e _ => (input scope e).any (fun c => grouped.any (·.name == c.name))
      | _ => false) && sort.all (fun term => outputKey out term.expr) do return false
  if f.distinct then
    unless f.distinctOn.isEmpty && out.all Field.comparable &&
      sort.all (fun term => outputKey out term.expr) do return false
  if !f.distinctOn.isEmpty then
    unless f.items.all unaliased && !f.distinct do return false
    let some keys := f.distinctOn.mapM (input scope) | return false
    unless keys.all Field.comparable do return false
    if !sort.isEmpty then
      let some ordered := (sort.take keys.length).mapM (fun term => input scope term.expr) | return false
      unless ordered.map Field.name == keys.map Field.name do return false
  return true

def handles (catalog : Catalog) (q : Advanced.Query) : Bool :=
  (form? q).any fun f => catalog.any fun t => t.matchesReference f.name f.schema && t.columns.any (fun c => (concreteType c.type).isNone)

structure Valid (p : Profile) (s : Snapshot) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (out : List Field) : Prop where
  environment : WellFormedEnvironment cat params
  declared : Declared s cat params
  collations : CollationEnvironment p cat
  derivation : ∃ f t fields parts pu lu ou,
    form? q = some f ∧ cat.filter (fun t => t.matchesReference f.name f.schema) = [t] ∧
    t.columns.mapM (field s t) = some fields ∧
    f.items.mapM (project ⟨t, f.alias, fields⟩) = some parts ∧ out = parts.flatten ∧
    clausesOK ⟨t, f.alias, fields⟩ f out q.orderBy = true ∧
    Predicate p s params ⟨t, f.alias, fields⟩ f.predicate pu ∧
    q.orderBy.all (fun term => (sortField ⟨t, f.alias, fields⟩ out term).any Field.comparable) = true ∧
    PaginationBoundsValid p params q lu ou ∧ ParameterOrder (pu ++ if q.offsetFirst then ou ++ lu else lu ++ ou)

structure Certificate (p : Profile) (s : Snapshot) (cat : Catalog) (params : SelectContract.ParameterEnv) (q : Advanced.Query) where
  output : List Field
  valid : Valid p s cat params q output

end SQLean.CatalogStatementContract.Rows
