import SQLean.WithContract.Spec
import SQLean.ZippedProjection.Spec
import SQLean.CatalogStatementContract.WriteSpec

/-! Nonrecursive writable WITH over tables with registered nominal columns.
CTE tuples preserve complete field descriptors and nominal identities. A
base-table projection or DELETE RETURNING may read a previously bound CTE
through a one-column integer or registered enum IN subquery. -/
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

/-- Equality of integers is independent of width. Two nominal attributes
must denote the same scalar enum. Coincident labels alone are insufficient. -/
def membershipPair (l r : Field) : Bool :=
  match l,r with
  | .named a,.named b => !a.type.array && (a.type.base matches .enumeration _) && decide (a.type = b.type)
  | _, _ => (integerField l).isSome && (integerField r).isSome

theorem membershipPair_enum_identity (a b : NominalContract.Column)
    (h : membershipPair (.named a) (.named b) = true) : a.type = b.type := by
  simp only [membershipPair, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- Project one attribute from a previously bound CTE. A matching local
alias blocks outer qualified lookup. A missing unqualified column may
resolve to the outer row, but a duplicate local match is always ambiguous. -/
def membership (scope : RowScope) (env : Env) (left : Advanced.Expr) (q : Advanced.Query) : Bool := Id.run do
  let .column lq ln ls := left | return false
  let some lhs := scope.lookup lq ln ls | return false
  let ⟨.select ⟨[.expression (.column rq rn none) label],some (.table source alias [] none),
        none,[],none,false,[]⟩,[],false,[],none,none,[],_⟩ := q | return false
  unless alias.all NominalContract.nameOK && label.all NominalContract.nameOK do return false
  let some columns := fieldsAt env source | return false
  if columns.isEmpty then return false
  let relation := alias.getD source
  if rq.all (· == relation) then
    match columns.filter (·.name == rn) with
    | [f] => return membershipPair lhs f
    | [] => if rq.isSome || rn == relation then return false
    | _ => return false
  let some rhs := scope.lookup rq rn none | return false
  return membershipPair lhs rhs

inductive WhereValid (p : Profile) (s : Snapshot) (params : SelectContract.ParameterEnv)
    (scope : RowScope) (env : Env) : Option Advanced.Expr → List Parameter → Prop where
  | ordinary (typed : Predicate p s params scope e uses) : WhereValid p s params scope env e uses
  | registered (proof : JointPredicate p s params ⟨scope.scalar,namedColumn scope⟩ e uses) :
      WhereValid p s params scope env e uses
  | membership (typed : membership scope env lhs inner = true) :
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

private def qualifiedAtom : Advanced.Expr → Bool
  | .column (some _) .. | .literal _ | .null | .cast (.literal _) _ => true
  | _ => false

/-- A cross-kind name collision cannot change the binding of a qualified
column. Allow these simple assignments and comparisons without discarding
the ambiguity in the full namespace used by RETURNING. -/
def writeJoint (t : RowScope) (env : Env) (src : Option From)
    (pred : Option Advanced.Expr) (values : List Advanced.Expr) : Option Joint :=
  (mixedJoint t env src).orElse fun _ => do
    guard (values.all qualifiedAtom && pred.all (fun e => match e with
      | .binary _ l r => qualifiedAtom l && qualifiedAtom r
      | _ => qualifiedAtom e))
    let some (.table n alias [] none) := src | none
    let fs ← fieldsAt env n
    guard (!fs.isEmpty && (fs.map Field.name).Nodup && alias.all NominalContract.nameOK &&
      alias.getD n != t.alias.getD t.table.name)
    let row := queryScope (alias.getD n) fs
    return ⟨t.scalar ++ row.scalar,some row⟩

def systemName (n : Name) : Bool :=
  ["ctid","tableoid","xmin","xmax","cmin","cmax"].contains n

/-- Resolve implicit physical attributes on the base relation alone. A
CTE only supplies its explicitly projected fields, even when its row comes
from an UPDATE or DELETE. A star never expands physical attributes. -/
private def baseItem (t : RowScope) (item : Advanced.SelectItem) : Option (List Field) := do
  match item with
  | .all .. | .expression (.column ..) _ =>
    if let some out := project t item then return out
    let some (.ok col) := MutationContract.physicalResult t.scalar item | none
    return [.ordinary col]
  | _ => none

def baseReturning (t : RowScope) (items : List Advanced.SelectItem) : Option (List Field) := do
  return (← items.mapM (baseItem t)).flatten

/-- UPDATE FROM and DELETE USING expose both relations to RETURNING. Bind
the field before separating scalar and nominal columns, so a same-name pair
remains ambiguous. Preserve each source's position in star expansion. -/
def jointReturning (t : RowScope) (j : Joint) (items : List Advanced.SelectItem) : Option (List Field) := do
  let some src := j.source | baseReturning t items
  let parts ← items.mapM fun item => do
    match item with
    | .all none none => return t.fields ++ src.fields
    | .all .. | .expression (.column ..) _ =>
      let [fields] := [baseItem t item,project src item].filterMap id | none
      return fields
    | _ => none
  return parts.flatten

theorem jointReturning_star (target source : RowScope) (scalar : SelectContract.Scope) :
    jointReturning target ⟨scalar,some source⟩ [.all none none] = some (target.fields ++ source.fields) := by
  simp [jointReturning]

def sameSetFields (unionAll : Bool) (left right : List Field) : Bool :=
  !left.isEmpty && left.length == right.length && (left.zip right).all fun (l,r) =>
    l == r.rename l.name && (unionAll || l.comparable)

def membershipResult (scope : RowScope) (left : Advanced.Expr) (out : List Field) : Bool := Id.run do
  let .column q n ns := left | return false
  let some t := scope.lookup q n ns | return false
  let [f] := out | return false
  return membershipPair t f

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

/-- Unlike the special VARCHAR grammar, unqualified TEXT is resolved
through the effective search path. Table row types participate as well. -/
def textShadow (s : Snapshot) : Option NominalContract.Identity :=
  let names := (s.enums.map (·.id)) ++ s.otherTypes ++ s.relations
  (s.searchPath.takeWhile (· != "pg_catalog")).findSome? (fun ns =>
    names.find? (fun id => id.schema == ns && id.name == "text"))

/-- INSERT SELECT retains top-level unknown constants for target coercion.
No FROM, grouping or set operation can resolve them to text first. -/
def literalProjection : InsertSource → Option (List Advanced.Expr)
  | .query ⟨.select ⟨items,none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ => do
    guard (!items.isEmpty)
    items.mapM fun item => do
      let .expression e label := item | none
      guard (label.all NominalContract.nameOK)
      match e with
      | .literal _ | .null | .cast (.literal _) _ | .cast .null _ => return e
      | _ => none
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
      (sub : Body p s cat params env (.query q) fields uses) (types : membershipResult scope l fields = true)
      (items : baseReturning scope d.returning = some output) : Body p s cat params env (.delete d) output uses
  | deleteUsing (base : baseScope s cat d.table d.schema d.alias = some scope)
      (input : writeJoint scope env d.usingSource d.whereClause [] = some source)
      (pred : JointPredicate p s params ⟨source.scalar, Joint.named scope source⟩ d.whereClause uses)
      (items : jointReturning scope source d.returning = some output) : Body p s cat params env (.delete d) output uses
  | joinCTE (baseVisible : schema.isSome || (fieldsAt env n).isNone)
      (base : baseScope s cat n schema alias = some scope)
      (source : mixedJoint scope env (some (.table cte ca [] none)) = some joint)
      (onClause : JointPredicate p s params ⟨joint.scalar, Joint.named scope joint⟩ (some onExpr) ou)
      (filter : JoinFilter p s params scope joint env filterExpr wu)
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
  | literals (simple : i.onConflict = none ∧ i.overriding = none ∧ textShadow s = none)
      (base : baseScope s cat i.table i.schema i.alias = some scope)
      (projected : literalProjection i.source = some es)
      (targets : CatalogStatementContract.Writes.targets scope.fields i.columns es.length = some written)
      (writes : CatalogStatementContract.Writes.Values p s params .empty written es uses)
      (items : baseReturning scope i.returning = some output) : Body p s cat params env (.insert i) output uses
  | insertSelect (simple : i.onConflict = none)
      (base : baseScope s cat i.table i.schema i.alias = some scope)
      (projected : cteInsertProjection env i.source = some src)
      (targets : CatalogStatementContract.Writes.targets scope.fields i.columns src.values.length = some written)
      (writes : CatalogStatementContract.Writes.Values p s params ⟨src.source.scalar, namedColumn src.source⟩ written src.values uses)
      (items : baseReturning scope i.returning = some output) : Body p s cat params env (.insert i) output uses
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
      (items : baseReturning scope d.returning = some output)
      (pred : WhereValid p s params scope env d.whereClause uses) :
      Body p s cat params env (.delete d) output uses

  | insertValues (simple : i.onConflict = none)
      (base : baseScope s cat i.table i.schema i.alias = some scope)
      (input : i.source = .values (first :: rest))
      (targets : CatalogStatementContract.Writes.targets scope.fields i.columns first.length = some written)
      (writes : CatalogStatementContract.Writes.Tuples p s params .empty written (first::rest) uses)
      (items : baseReturning scope i.returning = some output) :
      Body p s cat params env (.insert i) output uses
  | updateMixed (base : baseScope s cat u.table u.schema u.alias = some scope)
      (input : writeJoint scope env u.fromSource u.whereClause (u.assignments.map (·.value)) = some source)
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

/-- A query-only WITH has the same lexical binding order. Lower it only
when the first CTE projects a supplied nominal table. RECURSIVE, SEARCH and
CYCLE are excluded because these can add fields or change visibility. -/
def readOnly? (cat : Catalog) (q : Advanced.Query) : Option WithStatement := do
  guard (!q.recursive && q.ctes.all (fun c => !c.options.traversal))
  let first::_ := q.ctes | none
  let f ← projection? first.query
  guard (cat.any fun t => t.matchesReference f.source f.schema &&
    t.columns.any (fun c => (concreteType c.type).isNone))
  let bindings := q.ctes.map fun c => (⟨c.name,c.columns,c.options.materialized,.query c.query⟩ : WithBinding)
  return ⟨false,bindings,.query {q with ctes := []}⟩

/-! First-error rules for supplied, fully declared nominal relations. These
rules model parse analysis, with stock casts, functions and operators. They
do not infer a rejection from failure of a positive checker. -/
namespace Refusal

inductive Issue where
  | outside | label | assignment | comparison | aggregate | ambiguous | duplicate
  | missing | relation | unreadable | setLock
  deriving Repr, BEq, DecidableEq

def Issue.state : Issue → Option String
  | .outside => none
  | .label => some "22P02"
  | .assignment => some "42804"
  | .comparison => some "42883"
  | .aggregate => some "42803"
  | .ambiguous => some "42702"
  | .duplicate => some "42712"
  | .missing => some "42703"
  | .relation => some "42P01"
  | .unreadable | .setLock => some "0A000"

/-- These are the input distinctions needed for the covered overloads.
An unknown literal keeps its spelling until a particular enum consumes it. -/
inductive InputType where
  | integer | truth | text | effect | null | unknown (value : String)
  | enumeration (definition : NominalContract.EnumType)
  deriving Repr, BEq

private def fieldType : Field → Except Issue InputType
  | .ordinary c => match c.type.base with
    | .smallInt | .int32 | .int64 => .ok .integer
    | .text | .varchar _ => .ok .text
    | .bool => .ok .truth
    | _ => .error .outside
  | .named ⟨_,⟨.enumeration e,false⟩,_⟩ => .ok (.enumeration e)
  | .void .. => .ok .effect
  | _ => .error .outside

private def requireSome {α} : Option α → Except Issue α
  | some a => .ok a
  | none => .error .outside

private def source (s : Snapshot) (cat : Catalog) (env : Env) (n : Name)
    (schema alias : Option Name) : Except Issue RowScope := do
  unless alias.all NominalContract.nameOK do throw .outside
  if schema.isNone then
    if let some fields := fieldsAt env n then
      if fields.isEmpty then throw .unreadable
      return queryScope (alias.getD n) fields
  requireSome (baseScope s cat n schema alias)

/-- Include the entire target row and the earlier CTE in one namespace.
PostgreSQL rejects a duplicate relation alias before transforming WHERE. -/
private def joint (t : RowScope) (env : Env) : Option From → Except Issue (List RowScope)
  | none => .ok [t]
  | some (.table n alias [] none) => do
    let fields ← requireSome (fieldsAt env n)
    unless alias.all NominalContract.nameOK do throw .outside
    if fields.isEmpty then throw .unreadable
    if alias.getD n == t.alias.getD t.table.name then throw .duplicate
    return [t,queryScope (alias.getD n) fields]
  | _ => .error .outside

/-- Local relation aliases hide outer aliases even if the requested column
is absent. An unqualified missing field can continue into the outer scope.
System attributes, a possible whole row, and a possible functional projection
do not supply negative evidence. -/
private def column (functions : List Name) (rows outer : List RowScope) (q : Option Name) (n : Name) :
    Except Issue InputType := do
  unless q.all NominalContract.nameOK && NominalContract.nameOK n && !systemName n do throw .outside
  let localRows := rows.filter (·.visible q none)
  let here := localRows.flatMap (fun r => r.fields.filter (·.name == n))
  let candidates := if localRows.isEmpty || (q.isNone && here.isEmpty) then
      outer.filter (·.visible q none) else localRows
  if candidates.isEmpty && q.isSome && !rows.isEmpty then throw .relation
  match candidates.flatMap (fun r => r.fields.filter (·.name == n)) with
  | [f] => fieldType f
  | _::_::_ => throw .ambiguous
  | [] =>
    if rows.isEmpty || (q.isNone && (rows ++ outer).any (·.visible (some n) none)) ||
        (q.isSome && functions.contains n) then throw .outside
    throw .missing

private def label (defn : NominalContract.EnumType) (v : String) : Except Issue Unit := do
  unless defn.labels.contains v do throw .label

private def atom (functions : List Name) (s : Snapshot) (rows : List RowScope) : Advanced.Expr → Except Issue InputType
  | .column q n none => column functions rows [] q n
  | .literal (.text v) => .ok (.unknown v)
  | .literal (.int k) => if k ≤ 2147483647 then .ok .integer else .error .outside
  | .literal (.bool _) => .ok .truth
  | .null => .ok .null
  | .cast (.literal (.text v)) decl => do
    if decl.modifiers.isEmpty && (decl.name == .text || decl.name == .named none "text") then
      if let some id := textShadow s then
        let some defn := s.enums.find? (·.id == id) | throw .outside
        label defn v
        return .enumeration defn
      return .text
    if decl.modifiers.isEmpty && (decl.name == .named (some "pg_catalog") "text" ||
        decl.name == .named (some "pg_catalog") "varchar" || concreteType decl == some (.varchar [])) then
      return .text
    let some ⟨.enumeration e,false⟩ := NominalContract.resolve s decl | throw .outside
    label e v
    return .enumeration e
  | _ => .error .outside

private def compareEnum (e : NominalContract.EnumType) : InputType → Except Issue Unit
  | .unknown v => label e v
  | .null => .ok ()
  | .enumeration other => if other.id == e.id then .ok () else .error .comparison
  | .integer | .text | .truth => .error .comparison
  | .effect => .error .outside

private def compareTypes : InputType → InputType → Except Issue Unit
  | .integer, .integer => .ok ()
  | .enumeration e, b | b, .enumeration e => compareEnum e b
  | _, _ => .error .outside

private def condition (functions : List Name) (s : Snapshot) (cat : Catalog) (env : Env) (rows : List RowScope) :
    Option Advanced.Expr → Except Issue Unit
  | none | some (.literal (.bool _)) => .ok ()
  | some (.column q n none) => do
    unless (← column functions rows [] q n) == .truth do throw .outside
  | some (.isNull (.column q n none) _) => do
    if systemName n then
      let [t] := rows | throw .outside
      if t.table.columns.isEmpty then throw .outside
      let some (.ok _) := MutationContract.physicalResult t.scalar (.expression (.column q n none) none)
        | throw .outside
      return ()
    let _ ← column functions rows [] q n
  | some (.binary op l r) => do
    unless [BinOp.eq,.ne,.lt,.le,.gt,.ge].contains op do throw .outside
    compareTypes (← atom functions s rows l) (← atom functions s rows r)
  | some (.inList l args) => do
    let .enumeration e ← atom functions s rows l | throw .outside
    -- Transform every literal (including any explicit input casts) first,
    -- then compare in order. A Var would change scalar-array grouping.
    unless !args.isEmpty && args.all (fun v => match v with
      | .literal _ | .cast (.literal _) _ | .null => true
      | _ => false) do throw .outside
    let types ← args.mapM (atom functions s rows)
    for t in types do compareEnum e t
  | some (.inQuery l ⟨.select ⟨[.expression (.column q n none) a],some (.table rel alias [] ns),
      none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩) => do
    unless a.all NominalContract.nameOK do throw .outside
    let inner ← source s cat env rel ns alias
    let rhs ← column functions [inner] rows q n
    compareTypes (← atom functions s rows l) rhs
  | _ => .error .outside

/-- A searched CASE with only unknown string arms resolves to text before
assignment. Comparing the condition is still mandatory. -/
private def value (functions : List Name) (s : Snapshot) (cat : Catalog) (env : Env) (rows : List RowScope) :
    Advanced.Expr → Except Issue InputType
  | .caseExpr none branches (some (.literal (.text _))) => do
    if branches.isEmpty then throw .outside
    for (test,arm) in branches do
      condition functions s cat env rows (some test)
      unless arm matches .literal (.text _) do throw .outside
    return .text
  | .binary .add (.column q n none) (.literal (.int k)) => do
    unless (← column functions rows [] q n) == .integer && k ≤ 2147483647 do throw .outside
    return .integer
  | other => atom functions s rows other

private def assign (target : Field) (v : InputType) : Except Issue Unit := do
  match ← fieldType target, v with
  | _, .null | .integer, .integer => pure ()
  | .enumeration e, .unknown text => label e text
  | .enumeration e, .enumeration b => unless e.id == b.id do throw .assignment
  | .enumeration _, _ | .integer, .enumeration _ => throw .assignment
  | _, _ => throw .outside

private def projectItems (functions : List Name) (rows : List RowScope) (returning : Bool)
    (items : List Advanced.SelectItem) : Except Issue Unit := do
  for item in items do
    match item with
    | .all q none =>
      unless q.all NominalContract.nameOK && rows.any (·.visible q none) do throw .outside
    | .expression e a =>
      unless a.all NominalContract.nameOK do throw .outside
      match e with
      | .column q n none => let _ ← column functions rows [] q n
      | .countAll => throw (if returning then .aggregate else .outside)
      | .aggregate fn (.column q n none) false =>
        let v ← column functions rows [] q n
        unless returning && (fn == .count || v == .integer) do throw .outside
        throw .aggregate
      | _ => throw .outside
    | _ => throw .outside

private def insertion (functions : List Name) (s : Snapshot) (cat : Catalog) (env : Env) (i : Insert) : Except Issue Unit := do
  unless i.onConflict.isNone && i.overriding.isNone && i.headerAllowed do throw .outside
  let t ← requireSome (baseScope s cat i.table i.schema i.alias)
  let rows ← match i.source with
    | .values rows => pure rows
    | _ => pure [← requireSome (literalProjection i.source)]
  let first::_ := rows | throw .outside
  let fields ← requireSome (CatalogStatementContract.Writes.targets t.fields i.columns first.length)
  for es in rows do
    unless es.length == first.length do throw .outside
    let vs ← es.mapM (value functions s cat env [])
    for (f,v) in fields.zip vs do assign f v
  projectItems functions [t] true i.returning

/-- The UPDATE target list is transformed after WHERE and RETURNING. Right
hand sides are transformed together before assignment casts are selected. -/
def transform (functions : List Name) (s : Snapshot) (cat : Catalog) (env : Env) : WithBody → Except Issue Unit
  | .insert i => insertion functions s cat env i
  | .update u => do
    let t ← requireSome (baseScope s cat u.table u.schema u.alias)
    let rows ← joint t env u.fromSource
    condition functions s cat env rows u.whereClause
    projectItems functions rows true u.returning
    let vs ← u.assignments.mapM (fun a => value functions s cat env rows a.value)
    let fs ← requireSome (CatalogStatementContract.Writes.targets t.fields (u.assignments.map (·.column)) vs.length)
    for (f,v) in fs.zip vs do assign f v
  | .delete d => do
    let t ← requireSome (baseScope s cat d.table d.schema d.alias)
    let rows ← joint t env d.usingSource
    condition functions s cat env rows d.whereClause
    projectItems functions rows true d.returning
  | .query ⟨.select ⟨items,some (.join .inner (.table n a [] ns) (.table c ca [] none) (.on test)),
       filterExpr,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ => do
    let t ← source s cat env n ns a
    let rows ← joint t env (some (.table c ca [] none))
    condition functions s cat env rows (some test)
    projectItems functions rows false items
    condition functions s cat env rows filterExpr
  | .query q => do
    let f ← requireSome (projection? q)
    let t ← source s cat env f.source f.schema f.alias
    projectItems functions [t] false f.items
    condition functions s cat env [t] f.condition
    -- A missing OF alias is reported only after sorting and pagination.
    if !q.locking.isEmpty then
      unless f.schema.isSome || (fieldsAt env f.source).isNone do throw .outside
      let out ← requireSome (projections t f.items)
      unless q.orderBy.all (fun term => (sortField t out term).any Field.comparable) &&
        q.limit.all (fun e => e matches .literal (.int _)) && q.offset.isNone do throw .outside
      for lock in q.locking do
        for n in lock.targets do
          unless NominalContract.nameOK n do throw .outside
          unless t.visible (some n) none do throw .relation

/-- Each prior CTE must have a complete positive body derivation and alias
mapping. Empty output denotes a non-readable write only, never a zero-column
SELECT. A locking/set conflict requires both input derivations. -/
inductive Failed (functions : List Name) (p : Profile) (s : Snapshot) (cat : Catalog) (env : Env) : WithBody → Issue → Prop where
  | step (failure : transform functions s cat env body = .error issue) : Failed functions p s cat env body issue
  | locked (left : Body p s cat [] env (.query l) lo lu) (right : Body p s cat [] env (.query r) ro ru)
      (present : l.locking ≠ [] ∨ r.locking ≠ []) (shape : sameSetFields (op == .union && all) lo ro = true) :
      Failed functions p s cat env (.query ⟨.set op all l r,[],false,[],none,none,[],false⟩) .setLock

inductive First (functions : List Name) (p : Profile) (s : Snapshot) (cat : Catalog) :
    Env → List WithBinding → WithBody → Issue → Prop where
  | final (failure : Failed functions p s cat env body issue) : First functions p s cat env [] body issue
  | head {h : WithBinding} (failure : Failed functions p s cat env h.body issue) : First functions p s cat env (h::t) body issue
  | next {h : WithBinding} (positive : Body p s cat [] env h.body fields uses)
      (aliasesOK : aliases h.columns fields = some out) (readability : readable h.body = (!out.isEmpty))
      (tail : First functions p s cat ((h.name,out)::env) t body issue) :
      First functions p s cat env (h::t) body issue

/-- The first failing transformation is preceded only by fully certified
bindings. No negative judgment can skip over an unchecked WITH body. -/
theorem First.certifiedPrefix (proof : First functions p s cat env bs body issue) :
    ∃ (pre rest : List WithBinding) (visible : Env) (uses : List Parameter),
      bs = pre ++ rest ∧ Bindings p s cat [] env pre visible uses ∧
        Failed functions p s cat visible ((rest.head?.map (·.body)).getD body) issue := by
  induction proof with
  | final reason => exact ⟨[],[],_,[],rfl,.nil,reason⟩
  | head reason => exact ⟨[],_,_,[],rfl,.nil,reason⟩
  | next positive mapping _ _ ih =>
    obtain ⟨pre,rest,visible,uses,rfl,certified,reason⟩ := ih
    exact ⟨_::pre,rest,visible,_,rfl,.cons positive mapping certified,reason⟩

inductive Invalid (functions : List Name) (p : Profile) (s : Snapshot) (cat : Catalog) : Advanced.Statement → Issue → Prop where
  | simple (form : standalone? stmt = some body) (failure : Failed functions p s cat [] body issue) :
      Invalid functions p s cat stmt issue
  | ctes {cmd : WithStatement} (names : cmd.recursive = false ∧ cmd.bindings ≠ [] ∧ (cmd.bindings.map (·.name)).Nodup ∧
      cmd.bindings.all (fun b => NominalContract.nameOK b.name) = true)
      (failure : First functions p s cat [] cmd.bindings cmd.body issue) :
      Invalid functions p s cat (.withStatement cmd) issue

structure Rejected (functions : List Name) (p : Profile) (s : Snapshot) (cat : Catalog)
    (stmt : Advanced.Statement) (state : String) : Prop where
  environment : WellFormedEnvironment cat []
  declarations : CatalogStatementContract.Declared s cat []
  collations : CollationEnvironment p cat
  first : ∃ issue, Invalid functions p s cat stmt issue ∧ issue.state = some state

theorem outside_no_state (state : String) : Issue.outside.state ≠ some state := by simp [Issue.state]

end Refusal

inductive ReadOnlyDecision (functions : List Name) (p : Profile) (s : Snapshot) (cat : Catalog)
    (q : Advanced.Query) where
  | accepted (form : readOnly? cat q = some cmd) (cert : Certificate p s cat [] cmd)
  | refused (form : readOnly? cat q = some cmd) (state : String)
      (cert : Refusal.Rejected functions p s cat (.withStatement cmd) state)

end SQLean.WithContract.Nominal
