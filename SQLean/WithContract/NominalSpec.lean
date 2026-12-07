import SQLean.WithContract.Spec
import SQLean.ZippedProjection.Spec
import SQLean.CatalogStatementContract.WriteSpec

/-! Nonrecursive writable WITH over tables with registered nominal columns.
CTE tuples preserve complete field descriptors and nominal identities. A
base-table projection or DELETE RETURNING may read a previously bound CTE
through a one-column integer IN subquery. -/
namespace SQLean.WithContract.Nominal
open Advanced SelectContract CatalogStatementContract.Rows
open CatalogStatementContract.Writes (JointPredicate)

abbrev Env := List (Name × List Field)

def fieldsAt (env : Env) (name : Name) : Option (List Field) :=
  (env.find? (·.1 == name)).map Prod.snd

def baseScope (s : Snapshot) (cat : Catalog) (name : Name) (schema alias : Option Name) : Option RowScope := do
  guard (alias.all NominalContract.nameOK)
  let [table] := cat.filter (·.matchesReference name schema) | none
  return ⟨table, alias, ← table.columns.mapM (field s table)⟩

def projections (scope : RowScope) (items : List Advanced.SelectItem) : Option (List Field) := do
  guard (items.all fun i => match i with | .all .. | .expression (.column ..) _ => true | _ => false)
  return (← items.mapM (project scope)).flatten

private def integerField : Field → Option ScalarType
  | .ordinary c => if [.smallInt,.int32,.int64].contains c.type.base then some c.type.base else none
  | _ => none

/-- The subquery has its own FROM binding and exactly one projected attribute.
Missing or nonunique attributes do not acquire a correlated binding here. -/
def integerMembership (scope : RowScope) (env : Env) (left : Advanced.Expr) (q : Advanced.Query) : Bool := Id.run do
  let .column lq ln ls := left | return false
  let some lhs := (scope.lookup lq ln ls).bind integerField | return false
  let ⟨.select ⟨[.expression (.column rq rn none) label], some (.table source alias [] none),
        none,[],none,false,[]⟩, [],false,[],none,none,[],_⟩ := q | return false
  unless alias.all NominalContract.nameOK && label.all NominalContract.nameOK &&
      rq.all (· == alias.getD source) do return false
  let some columns := fieldsAt env source | return false
  let [col] := columns.filter (·.name == rn) | return false
  return integerField col == some lhs

inductive WhereValid (p : Profile) (s : Snapshot) (params : SelectContract.ParameterEnv)
    (scope : RowScope) (env : Env) : Option Advanced.Expr → List Parameter → Prop where
  | ordinary (typed : Predicate p s params scope e uses) : WhereValid p s params scope env e uses
  | membership (typed : integerMembership scope env lhs inner = true) :
      WhereValid p s params scope env (some (.inQuery lhs inner)) []

  | logical (opOK : op = .and ∨ op = .or)
      (left : WhereValid p s params scope env (some l) lu)
      (right : WhereValid p s params scope env (some r) ru) :
      WhereValid p s params scope env (some (.binary op l r)) (lu ++ ru)
  | negate (sub : WhereValid p s params scope env (some e) u) :
      WhereValid p s params scope env (some (.unary .not e)) u

structure Projection where
  source : Name
  schema : Option Name
  alias : Option Name
  items : List Advanced.SelectItem
  condition : Option Advanced.Expr

def projection? : Advanced.Query → Option Projection
  | ⟨.select ⟨items,some (.table n a [] ns),w,[],none,false,[]⟩,[],false,_,_,_,_,_⟩ =>
    if items.isEmpty then none else some ⟨n,ns,a,items,w⟩
  | _ => none

structure Input where
  visible : SelectContract.Scope
  columns : List OutputColumn

/-- A scalar CTE can join an UPDATE target provided removing named fields
from the scalar value scope cannot expose a formerly ambiguous CTE column. -/
def updateInput (target : RowScope) (env : Env) : Option From → Option Input
  | some (.table n a [] none) => do
    let fields ← fieldsAt env n
    let cols ← fields.mapM fun f => match f with | .ordinary c => some c | _ => none
    guard (!cols.isEmpty && a.all NominalContract.nameOK && a.getD n != target.alias.getD target.table.name)
    guard (target.fields.all fun f => match f with
      | .ordinary _ => true
      | .named c => !(cols.any (·.name == c.name))
      | .void n _ => !(cols.any (·.name == n)))
    return ⟨target.scalar ++ .ofCTE n a cols, cols⟩
  | none => some ⟨target.scalar, []⟩
  | _ => none

def targetReturning (target : RowScope) (source : Input) (items : List Advanced.SelectItem) : Option (List Field) := do
  guard (items.all fun item => match item with
    | .expression (.column none n none) _ => !(source.columns.any (·.name == n))
    | .all none none => source.columns.isEmpty
    | _ => true)
  return ← projections target items

inductive Assignments (p : Profile) (params : SelectContract.ParameterEnv) (scope : SelectContract.Scope) :
    List Advanced.Expr → List OutputColumn → List Parameter → Prop where
  | nil : Assignments p params scope [] [] []
  | cons (typed : ExprValidCore NoSubqueries params [] scope e t uses)
      (collated : ExprCollationValidCore NoSubqueries p params [] scope e t coll)
      (cast : MutationContract.assignable e t c.type.base = true)
      (tail : Assignments p params scope es cols rest) :
      Assignments p params scope (e::es) (c::cols) (uses ++ rest)

/-- Project a previous CTE by its visible alias and field names. This uses
its stored descriptor directly, including registered enum and array identities. -/
def cteProjection (env : Env) : Advanced.Query → Option (List Field)
  | ⟨.select ⟨items,some (.table n a [] none),none,[],none,false,[]⟩,[],false,[],none,none,[],_⟩ => do
    let fields ← fieldsAt env n
    guard (!fields.isEmpty && !items.isEmpty && a.all NominalContract.nameOK)
    let parts ← items.mapM fun item => match item with
      | .all q none => do guard (q.all (· == a.getD n)); return fields
      | .expression (.column q name none) label => do
        guard (q.all (· == a.getD n) && label.all NominalContract.nameOK)
        let [column] := fields.filter (·.name == name) | none
        return [column.rename (label.getD name)]
      | _ => none
    return parts.flatten
  | _ => none

/-- Output visibility for a named subquery/CTE. A synthetic relation identity
with no schema only exposes the written alias and cannot bind a schema-qualified reference. -/
def queryScope (n : Name) (fields : List Field) : RowScope :=
  ⟨{name := n, columns := []}, none, fields⟩

structure Joint where
  scalar : SelectContract.Scope
  source : Option RowScope

def Joint.named (t : RowScope) (j : Joint) : Advanced.Expr → Option NominalContract.Target
  | .column q n ns =>
    match t.lookup q n ns, j.source.bind (fun r => r.lookup q n ns) with
    | some (.named c), none | none, some (.named c) => some c.type
    | _, _ => none
  | _ => none

def mixedJoint (t : RowScope) (env : Env) : Option From → Option Joint
  | none => some ⟨t.scalar,none⟩
  | some (.table n alias [] none) => do
    let fs ← fieldsAt env n
    guard (!fs.isEmpty && alias.all NominalContract.nameOK && alias.getD n != t.alias.getD t.table.name)
    -- Reject cross-kind collisions before removing nominal fields from a scalar scope.
    -- A duplicate in a derived row must also stay ambiguous.
    guard ((fs.map Field.name).Nodup && t.fields.all fun a => fs.all fun b =>
      a.name != b.name || (match a,b with | .ordinary _, .ordinary _ | .named _, .named _ => true | _,_ => false))
    let src := queryScope (alias.getD n) fs
    return ⟨t.scalar ++ src.scalar,some src⟩
  | _ => none

def jointReturning (t : RowScope) (j : Joint) (items : List Advanced.SelectItem) : Option (List Field) := do
  guard (items.all fun item => match item with
    | .expression (.column none n none) _ => !j.source.any (fun src => src.fields.any (·.name == n))
    | _ => true)
  projections t items

def sameSetFields (unionAll : Bool) (left right : List Field) : Bool :=
  !left.isEmpty && left.length == right.length && (left.zip right).all fun (l,r) =>
    l == r.rename l.name && (unionAll || l.comparable)

def integerResult (scope : RowScope) (left : Advanced.Expr) (out : List Field) : Bool := Id.run do
  let .column q n ns := left | return false
  let some t := (scope.lookup q n ns).bind integerField | return false
  let [f] := out | return false
  return integerField f == some t

def setOrdering (out : List Field) (terms : List Advanced.OrderBy) : Bool :=
  terms.all fun term => match term.expr with
    | .column none n none => match out.filter (·.name == n) with | [f] => f.comparable | _ => false
    | _ => false

/-- Both operands of the inner equality must be qualified, and its local
namespace must differ from the outer qualifier. Only a local integer CTE
attribute and a visible outer base attribute participate in this rule. -/
def antiMembership (outer : RowScope) (env : Env) : Advanced.Expr → Bool
  | .unary .not (.exists
      ⟨.select ⟨[.expression (.literal (.int 1)) none],some (.table n a [] none),
        some (.binary .eq (.column (some lq) ln none) (.column (some rq) rn rs)),[],none,false,[]⟩,
        [],false,[],none,none,[],_⟩) => Id.run do
    let some fs := fieldsAt env n | return false
    unless !fs.isEmpty && a.all NominalContract.nameOK && a.getD n == lq && lq != rq do return false
    let [lhs] := fs.filter (·.name == ln) | return false
    let some l := integerField lhs | return false
    return (outer.lookup (some rq) rn rs).bind integerField == some l
  | _ => false

inductive JoinFilter (p : Profile) (s : Snapshot) (ps : SelectContract.ParameterEnv)
    (scope : RowScope) (joint : Joint) (env : Env) : Option Advanced.Expr → List Parameter → Prop where
  | ordinary (typed : JointPredicate p s ps ⟨joint.scalar, Joint.named scope joint⟩ filterExpr uses) :
      JoinFilter p s ps scope joint env filterExpr uses
  | anti (proof : antiMembership scope env e = true) : JoinFilter p s ps scope joint env (some e) []

structure InsertProjection where
  source : RowScope
  values : List Advanced.Expr

/-- In a simple INSERT SELECT, target expressions consume the CTE descriptor
in its original order. Names and duplicate bindings are checked before the
ordinary/registered expression rules select their input fields. -/
def cteInsertProjection (env : Env) : InsertSource → Option InsertProjection
  | .query ⟨.select ⟨items,some (.table name alias [] none),none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ => do
    let fs ← fieldsAt env name
    guard (!fs.isEmpty && (fs.map Field.name).Nodup && alias.all NominalContract.nameOK)
    let es ← items.mapM fun item => match item with
      | .expression e label => do guard (label.all NominalContract.nameOK); return e
      | _ => none
    return ⟨queryScope (alias.getD name) fs, es⟩
  | _ => none

/-- Restrict reuse of the ordinary SRF checker to positional array parameters
with no FROM or predicates, so no scalar child can introduce an unbound CTE. -/
def parameterUnnest (q : Advanced.Query) : Bool :=
  match q with
  | ⟨.select ⟨items,none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    !items.isEmpty && items.all fun item => match item with
      | .expression (.call fn [.cast (.parameter (.numbered _)) _]) _ => SetReturningContract.builtin fn
      | _ => false
  | _ => false

/-- PostgreSQL returns void from pg_notify. A searched CASE with an omitted ELSE
therefore has nullable void type. Its arguments undergo the normal coercion and
collation checks for pg_notify(text,text). -/
inductive EffectItems (p : Profile) (s : Snapshot) (ps : SelectContract.ParameterEnv) (scope : RowScope) :
    List Advanced.SelectItem → List Field → List Parameter → Prop where
  | nil : EffectItems p s ps scope [] [] []
  | project (typed : projections scope [item] = some fields)
      (tail : EffectItems p s ps scope rest out uses) : EffectItems p s ps scope (item::rest) (fields++out) uses
  | notify (fn : builtinName ids = some "pg_notify") (label : alias.all NominalContract.nameOK = true)
      (test : JointPredicate p s ps ⟨scope.scalar,namedColumn scope⟩ (some guardExpr) cu)
      (typed : ExprListValidCore NoSubqueries ps [] scope.scalar args types au)
      (collated : ExprCollationListValidCore NoSubqueries p ps [] scope.scalar args types derivations)
      (signature : KnownOrTextInputs (scalarInputs args types) [.text,.text])
      (context : contextualCollations args types derivations (concreteCollationTargets [.text,.text]) = some inputs)
      (compatible : (CollationDerivation.mergeList inputs).isSome)
      (tail : EffectItems p s ps scope rest out uses) :
      EffectItems p s ps scope (.expression (.caseExpr none [(guardExpr,.call ids args)] none) alias :: rest)
        (.void (alias.getD "case") true :: out) (cu ++ au ++ uses)

inductive Body (p : Profile) (s : Snapshot) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (env : Env) : WithBody → List Field → List Parameter → Prop where
  | set (left : Body p s cat params env (.query l) lout lu) (right : Body p s cat params env (.query r) rout ru)
      (unlocked : l.locking = [] ∧ r.locking = [])
      (types : sameSetFields (op == .union && all) lout rout = true) (sort : setOrdering lout terms = true) :
      Body p s cat params env (.query ⟨.set op all l r,[],false,terms,none,none,[],false⟩) lout (lu ++ ru)
  | derived (sub : Body p s cat params env (.query q) fields su)
      (name : NominalContract.nameOK alias = true)
      (items : projections (queryScope alias fields) targets = some out)
      (pred : WhereValid p s params (queryScope alias fields) env condition pu) :
      Body p s cat params env (.query ⟨.select ⟨targets, some (.derived q alias [] false), condition,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩) out (su ++ pu)
  | deleteIn (base : baseScope s cat d.table d.schema d.alias = some scope)
      (simple : d.usingSource = none) (filter : d.whereClause = some (.inQuery l q))
      (sub : Body p s cat params env (.query q) fields uses) (types : integerResult scope l fields = true)
      (items : projections scope d.returning = some output) : Body p s cat params env (.delete d) output uses
  | deleteUsing (base : baseScope s cat d.table d.schema d.alias = some scope)
      (input : mixedJoint scope env d.usingSource = some source)
      (pred : JointPredicate p s params ⟨source.scalar, Joint.named scope source⟩ d.whereClause uses)
      (items : jointReturning scope source d.returning = some output) : Body p s cat params env (.delete d) output uses
  | joinCTE (baseVisible : schema.isSome || (fieldsAt env n).isNone)
      (base : baseScope s cat n schema alias = some scope)
      (source : mixedJoint scope env (some (.table cte ca [] none)) = some joint)
      (onClause : JointPredicate p s params ⟨joint.scalar, Joint.named scope joint⟩ (some onExpr) ou)
      (filter : JoinFilter p s params scope joint env filterExpr wu)
      (simple : items.all (fun i => !(i matches .all none _)) = true)
      (result : jointReturning scope joint items = some out) :
      Body p s cat params env (.query ⟨.select ⟨items, some (.join .inner (.table n alias [] schema)
        (.table cte ca [] none) (.on onExpr)),filterExpr,[],none,false,[]⟩,[],false,[],none,none,[],false⟩) out (ou++wu)
  | effects (binding : fieldsAt env src = some fields)
      (usable : !fields.isEmpty && (fields.map Field.name).Nodup && alias.all NominalContract.nameOK)
      (present : items ≠ [])
      (project : EffectItems p s params (queryScope (alias.getD src) fields) items out pu)
      (predicate : JointPredicate p s params
        ⟨(queryScope (alias.getD src) fields).scalar,namedColumn (queryScope (alias.getD src) fields)⟩ filterExpr wu) :
      Body p s cat params env (.query ⟨.select ⟨items,some (.table src alias [] none),filterExpr,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩) out (pu++wu)
  | zipped (typed : ZippedProjection.Valid p s params q fields uses) :
      Body p s cat params env (.query q) fields uses
  | updateDerived (base : baseScope s cat u.table u.schema u.alias = some scope)
      (input : u.fromSource = some (.derived q alias [] false)) (name : NominalContract.nameOK alias = true)
      (query : Body p s cat params env (.query q) fields su)
      (bound : mixedJoint scope [(alias,fields)] (some (.table alias)) = some source)
      (targets : CatalogStatementContract.Writes.targets scope.fields (u.assignments.map (·.column)) u.assignments.length = some cols)
      (writes : CatalogStatementContract.Writes.Values p s params ⟨source.scalar, Joint.named scope source⟩
        cols (u.assignments.map (·.value)) au)
      (pred : JointPredicate p s params ⟨source.scalar, Joint.named scope source⟩ u.whereClause wu)
      (items : jointReturning scope source u.returning = some output) :
      Body p s cat params env (.update u) output (au ++ su ++ wu)
  | sourceUnnest (closed : parameterUnnest q = true)
      (typed : SetReturningContract.Valid p cat params [] q fields uses) :
      Body p s cat params env (.query q) (fields.map Field.ordinary) uses
  | insertSelect (simple : i.onConflict = none)
      (base : baseScope s cat i.table i.schema i.alias = some scope)
      (projected : cteInsertProjection env i.source = some src)
      (targets : CatalogStatementContract.Writes.targets scope.fields i.columns src.values.length = some written)
      (writes : CatalogStatementContract.Writes.Values p s params ⟨src.source.scalar, namedColumn src.source⟩ written src.values uses)
      (items : projections scope i.returning = some output) : Body p s cat params env (.insert i) output uses
  | fromCTE (selection : cteProjection env q = some output) :
      Body p s cat params env (.query q) output []
  | query (form : projection? q = some f)
      (baseVisible : f.schema.isSome || (fieldsAt env f.source).isNone)
      (base : baseScope s cat f.source f.schema f.alias = some scope)
      (items : projections scope f.items = some output)
      (pred : WhereValid p s params scope env f.condition wu)
      (sort : q.orderBy.all (fun term => (sortField scope output term).any Field.comparable) = true)
      (locks : LockingValid scope.scalar false q.locking)
      (bounds : PaginationBoundsValid p params q lu ou) :
      Body p s cat params env (.query q) output (wu ++ if q.offsetFirst then ou ++ lu else lu ++ ou)
  | delete (simple : d.usingSource = none)
      (base : baseScope s cat d.table d.schema d.alias = some scope)
      (items : projections scope d.returning = some output)
      (pred : WhereValid p s params scope env d.whereClause uses) :
      Body p s cat params env (.delete d) output uses

  | insertValues (simple : i.onConflict = none)
      (base : baseScope s cat i.table i.schema i.alias = some scope)
      (input : i.source = .values (first :: rest))
      (targets : CatalogStatementContract.Writes.targets scope.fields i.columns first.length = some written)
      (writes : CatalogStatementContract.Writes.Tuples p s params .empty written (first::rest) uses)
      (items : projections scope i.returning = some output) :
      Body p s cat params env (.insert i) output uses
  | updateMixed (base : baseScope s cat u.table u.schema u.alias = some scope)
      (input : mixedJoint scope env u.fromSource = some source)
      (targets : CatalogStatementContract.Writes.targets scope.fields (u.assignments.map (·.column))
        u.assignments.length = some written)
      (writes : CatalogStatementContract.Writes.Values p s params ⟨source.scalar, Joint.named scope source⟩
        written (u.assignments.map (·.value)) au)
      (pred : JointPredicate p s params ⟨source.scalar, Joint.named scope source⟩ u.whereClause wu)
      (items : jointReturning scope source u.returning = some output) :
      Body p s cat params env (.update u) output (au ++ wu)
  | update (base : baseScope s cat u.table u.schema u.alias = some scope)
      (input : updateInput scope env u.fromSource = some source)
      (nonempty : u.assignments ≠ [])
      (targets : MutationContract.namedTargets scope.scalar.output (u.assignments.map (·.column)) = some cols)
      (writes : Assignments p params source.visible (u.assignments.map (·.value)) cols au)
      (pred : PredicateValidCore NoSubqueries p params [] source.visible u.whereClause wu)
      (items : targetReturning scope source u.returning = some output) :
      Body p s cat params env (.update u) output (au ++ wu)

def aliases (names : List Name) (fields : List Field) : Option (List Field) := do
  guard (names.length ≤ fields.length && names.all NominalContract.nameOK)
  return List.zipWith Field.rename names (fields.take names.length) ++ fields.drop names.length

inductive Bindings (p : Profile) (s : Snapshot) (cat : Catalog) (params : SelectContract.ParameterEnv) :
    Env → List WithBinding → Env → List Parameter → Prop where
  | nil : Bindings p s cat params env [] env []
  | cons (body : Body p s cat params env head.body out uses)
      (names : aliases head.columns out = some fields)
      (rest : Bindings p s cat params ((head.name, fields)::env) tail after tailUses) :
      Bindings p s cat params env (head::tail) after (uses ++ tailUses)

structure Valid (p : Profile) (s : Snapshot) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (cmd : WithStatement) (output : List Field) (uses : List Parameter) : Prop where
  environment : WellFormedEnvironment cat params
  declarations : CatalogStatementContract.Declared s cat params
  collations : CollationEnvironment p cat
  names : cmd.recursive = false ∧ cmd.bindings ≠ [] ∧ (cmd.bindings.map (·.name)).Nodup ∧
    cmd.bindings.all (fun b => NominalContract.nameOK b.name) = true
  analysis : ∃ env cu bu, Bindings p s cat params [] cmd.bindings env cu ∧ Body p s cat params env cmd.body output bu ∧
    uses = cu ++ bu ∧ ParameterOrder uses

structure Certificate (p : Profile) (s : Snapshot) (cat : Catalog) (params : SelectContract.ParameterEnv) (cmd : WithStatement) where
  output : List Field
  uses : List Parameter
  valid : Valid p s cat params cmd output uses

def standalone? : Advanced.Statement → Option WithBody
  | .insert i => some (.insert i)
  | .update u => some (.update u)
  | .delete d => some (.delete d)
  | _ => none

def handlesStandalone (cat : Catalog) (cmd : Advanced.Statement) : Bool :=
  let target := match cmd with
    | .insert i => some (i.table,i.schema) | .update u => some (u.table,u.schema)
    | .delete d => some (d.table,d.schema) | _ => none
  target.any fun (n,ns) => cat.any fun t =>
    t.matchesReference n ns && t.columns.any (fun c => (concreteType c.type).isNone)

structure Standalone (p : Profile) (s : Snapshot) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (stmt : Advanced.Statement) where
  output : List Field
  uses : List Parameter
  environment : WellFormedEnvironment cat params
  declarations : CatalogStatementContract.Declared s cat params
  collations : CollationEnvironment p cat
  analysis : ∃ body, standalone? stmt = some body ∧ Body p s cat params [] body output uses
  order : ParameterOrder uses

end SQLean.WithContract.Nominal
