import SQLean.SelectContract.Spec

namespace SQLean.CorrelatedContract
open Advanced SelectContract

def profileName := "sqlean-pg16-correlated-select-v0.1"

/-- A nearer alias can hide an outer basename without hiding an explicitly
schema-qualified base table. An empty visible spelling is unreachable through
SQL identifiers and retains only the base identity for qualified lookup. -/
private def outerNamespace (inner : SelectContract.Scope) (r : RelationNamespace) : Option RelationNamespace :=
  if !r.visible then none
  else if !r.name.isEmpty && (inner.matchingRelations r.name).isEmpty then some r
  else if !r.aliased then do
    let id ← r.origin.base?
    let schema ← id.schema
    guard ((inner.matchingRelations id.name (some schema)).isEmpty)
    return {r with name := ""}
  else none

/-- Qualified and unqualified resolution shadow independently. Equal names at the
same level survive, so they can still be reported as ambiguous. -/
def overlay : List SelectContract.Scope → SelectContract.Scope
  | [] => .empty
  | s :: rest =>
    let o := overlay rest
    ⟨s.relations ++ o.relations.filterMap (outerNamespace s),
     s.output ++ o.output.filter (fun c => !s.output.any (fun x => x.name == c.name)), some (s.starOutput.getD s.output)⟩

private def nearest {α : Type} (get : SelectContract.Scope → List α) : List SelectContract.Scope → List α
  | [] => []
  | s :: rest => if (get s).isEmpty then nearest get rest else get s

/-- Before typing a scalar against the overlay, require exact agreement with the
nearest lexical binding. For a qualified reference the namespace takes priority,
including when it lacks the requested attribute. Explicit schema qualification
can bypass an aliased inner source. A physical system column is outside this rule. -/
def agrees (scopes : List SelectContract.Scope) (q : Option Name) (n : Name) (schema : Option Name) : Bool :=
  !["ctid","tableoid","xmin","xmax","cmin","cmax"].contains n &&
  match q with
  | none =>
    let candidates := fun (s : SelectContract.Scope) => s.output.filter (fun c => c.name == n)
    schema.isNone && candidates (overlay scopes) == nearest candidates scopes
  | some name =>
    let matchesName := fun (s : SelectContract.Scope) => s.matchingRelations name schema
    let identity := fun (r : RelationNamespace) => if schema.isSome then {r with name := name} else r
    ((matchesName (overlay scopes)).map identity) == ((nearest matchesName scopes).map identity)

/-- Only closed leaves, positively bound column references and transparent
scalar operations are delegated. SubLinks introduce another lexical level. -/
def scopedScalar (scopes : List SelectContract.Scope) : Advanced.Expr → Bool
  | .column q n s => agrees scopes q n s
  | .literal _ | .decimal _ | .parameter _ | .null | .contextValue _ => true
  | .call _ [] => true
  | .coalesce [a,b] => scopedScalar scopes a && scopedScalar scopes b
  | .binary _ a b | .pattern a b _ | .distinctFrom a b _ => scopedScalar scopes a && scopedScalar scopes b
  | .cast a _ | .unary _ a | .isNull a _ | .collate a _ => scopedScalar scopes a
  | .between a b c _ => scopedScalar scopes a && scopedScalar scopes b && scopedScalar scopes c
  | _ => false

def containsExists : Advanced.Expr → Bool
  | .exists _ => true
  | .unary .not a => containsExists a
  | .binary .and a b | .binary .or a b => containsExists a || containsExists b
  | _ => false

/-- Inner target lists are checked against their own source. The supported
projection fragment excludes nested queries, outer reference targets, aggregate
ownership shifts and wildcard fallback to an enclosing row. -/
def localTargets (scope : SelectContract.Scope) : List Advanced.SelectItem → Bool
  | [] => true
  | .all q schema :: rest => !(scope.starColumns q schema).isEmpty && localTargets scope rest
  | .expression e _ :: rest => localExpr e && localTargets scope rest
where
  localExpr : Advanced.Expr → Bool
    | .column q n schema => (scope.columns q schema).any (fun c => c.name == n)
    | .literal _ | .decimal _ | .parameter _ | .null => true
    | .cast arg _ | .unary _ arg | .isNull arg _ => localExpr arg
    | .binary _ a b => localExpr a && localExpr b
    | _ => false

def localFrom : Option Advanced.From → Bool
  | none | some (.table ..) => true
  | some (.join .cross a b .none)
  | some (.join .cross a b .comma) | some (.join .inner a b (.on _)) => tableTree a && tableTree b
  | _ => false
where
  tableTree : Advanced.From → Bool
    | .table .. => true
    | .join .cross a b .none
    | .join .cross a b .comma | .join .inner a b (.on _) => tableTree a && tableTree b
    | _ => false

/-- In an EXISTS target, ordinary columns can refer to an enclosing
level. An unqualified star still expands only the local input. Keep
qualified stars local as well until they have an outer-row judgment. -/
def projected (s : SelectContract.Scope) (outer : List SelectContract.Scope) :
    List Advanced.SelectItem → Bool :=
  fun items => items.all fun
    | .all q ns => !(s.starColumns q ns).isEmpty
    | .expression e _ => scopedScalar (s :: outer) e

/-- LIMIT and OFFSET reject a Var of this query level. A column of an
enclosing query is constant for this invocation of the subquery. Require
a positive lexical binding before classifying a reference as outer. -/
def localBound? (s : SelectContract.Scope) (outer : List SelectContract.Scope) :
    Advanced.Expr → Option Bool
  | .column q n ns => do
    guard (agrees (s :: outer) q n ns)
    let [_] := ((overlay (s :: outer)).columns q ns).filter (·.name == n) | none
    return (s.columns q ns).any (·.name == n)
  | .literal (.bool _) => some false
  | _ => none

def independentBound : Advanced.Expr → Bool
  | .null | .literal (.int _) | .decimal _ | .parameter _ => true
  | .unary _ e | .cast e _ => independentBound e
  | _ => false

inductive Bound (p : Profile) (params : SelectContract.ParameterEnv)
    (s : SelectContract.Scope) (outer : List SelectContract.Scope) :
    Option Advanced.Expr → List Parameter → Prop where
  | closed {e : Option Advanced.Expr} (form : e.all independentBound = true)
      (checked : PaginationValidCore NoSubqueries p params [] e uses) :
      Bound p params s outer e uses
  | enclosing (binding : localBound? s outer e = some false)
      (typed : ExprValidCore NoSubqueries params [] (overlay (s :: outer)) e t uses)
      (collation : ExprCollationValidCore NoSubqueries p params [] (overlay (s :: outer)) e t c)
      (cast : RowCountCoercion t) : Bound p params s outer (some e) uses

def noCountCast (t : ExactType) : Bool :=
  t.base.isString || (t.base matches .bool | .date | .uuid | .time _ | .timeTZ _ |
    .timestamp _ | .timestampTZ _ | .interval _ | .intervalRange ..)

inductive BoundRefuted (params : SelectContract.ParameterEnv)
    (s : SelectContract.Scope) (outer : List SelectContract.Scope) (e : Advanced.Expr) : String → Prop where
  | datatype (binding : localBound? s outer e = some level)
      (typed : ExprValidCore NoSubqueries params [] (overlay (s :: outer)) e (some t) uses)
      (absent : noCountCast t = true) : BoundRefuted params s outer e "42804"
  | variable (binding : localBound? s outer e = some true)
      (typed : ExprValidCore NoSubqueries params [] (overlay (s :: outer)) e t uses)
      (cast : RowCountCoercion t) : BoundRefuted params s outer e "42P10"

mutual
  inductive Condition (p : Profile) (tables : Catalog) (params : SelectContract.ParameterEnv) :
      List SelectContract.Scope → Option Advanced.Expr → List Parameter → Prop where
    | ordinary (proof : PredicateValidCore (QueryValid p tables params) p params [] s e uses) :
        Condition p tables params [s] e uses
    | absent : Condition p tables params scopes none []
    | scalar (safe : scopedScalar scopes e = true)
        (typed : PredicateValidCore NoSubqueries p params [] (overlay scopes) (some e) uses) :
        Condition p tables params scopes (some e) uses
    | neg (arg : Condition p tables params scopes (some e) uses) :
        Condition p tables params scopes (some (.unary .not e)) uses
    | logic (opOK : op = .and ∨ op = .or) (lhs : Condition p tables params scopes (some a) us)
        (rhs : Condition p tables params scopes (some b) vs) :
        Condition p tables params scopes (some (.binary op a b)) (us ++ vs)
    | existsQuery (query : ExistsBody p tables params scopes q uses) :
        Condition p tables params scopes (some (.exists q)) uses

  inductive ExistsBody (p : Profile) (tables : Catalog) (params : SelectContract.ParameterEnv) :
      List SelectContract.Scope → Advanced.Query → List Parameter → Prop where
    | select (localSource : localFrom src = true) (source : SourceValid p tables params [] src s fromUses)
        (nonempty : items ≠ []) (targetScope : localTargets s items = true)
        (targets : ItemsValidCore (QueryValid p tables params) p params [] s items out itemUses)
        (predicate : Condition p tables params (s :: outer) whereClause whereUses) :
        ExistsBody p tables params outer
          ⟨.select ⟨items,src,whereClause,[],none,false,[]⟩,[],false,[],none,none,[],offsetFirst⟩
          (itemUses ++ fromUses ++ whereUses)
    | correlated (localSource : localFrom src = true) (source : SourceValid p tables params [] src s fromUses)
        (nonempty : items ≠ []) (targetScope : projected s outer items = true)
        (targets : ItemsValidCore (QueryValid p tables params) p params [] (overlay (s :: outer)) items out itemUses)
        (predicate : Condition p tables params (s :: outer) whereClause whereUses)
        (off : Bound p params s outer offset offsetUses) (lim : Bound p params s outer limit limitUses) :
        ExistsBody p tables params outer
          ⟨.select ⟨items,src,whereClause,[],none,false,[]⟩,[],false,[],limit,offset,[],first⟩
          (itemUses ++ fromUses ++ whereUses ++ if first then offsetUses ++ limitUses else limitUses ++ offsetUses)
end

/-- EXISTS and its direct negation always produce a non-null, noncollatable Boolean. -/
def sublinkLabel : Advanced.Expr → Option Name
  | .exists _ => some "exists"
  | .unary .not (.exists _) => some "?column?"
  | _ => none

inductive Targets (p : Profile) (tables : Catalog) (params : SelectContract.ParameterEnv) (s : SelectContract.Scope) :
    List Advanced.SelectItem → List OutputColumn → List Parameter → Prop where
  | nil : Targets p tables params s [] [] []
  | ordinary (head : ItemsValidCore (QueryValid p tables params) p params [] s [item] cols uses)
      (tail : Targets p tables params s rest out us) : Targets p tables params s (item :: rest) (cols ++ out) (uses ++ us)
  | sublink (shape : sublinkLabel e = some label) (aliasValid : ∀ n ∈ alias, n ≠ "")
      (test : Condition p tables params [s] (some e) uses) (tail : Targets p tables params s rest out us) :
      Targets p tables params s (.expression e alias :: rest) (⟨alias.getD label,⟨.bool,false⟩,none⟩ :: out) (uses ++ us)

/-- Plain SELECT may use the same correlated condition as a grouped statement.
CTEs, locking, DISTINCT and sorting retain their own query rules. -/
inductive Derivation (p : Profile) (tables : Catalog) (params : SelectContract.ParameterEnv) :
    Advanced.Query → List OutputColumn → List Parameter → Prop where
  | select (wf : WellFormedEnvironment tables params) (supported : SupportedEnvironment tables params)
      (collations : CollationEnvironment p tables) (source : SourceValid p tables params [] src s fromUses)
      (nonempty : items ≠ []) (targets : Targets p tables params s items out itemUses)
      (predicate : Condition p tables params [s] whereClause whereUses) :
      Derivation p tables params
        ⟨.select ⟨items,src,whereClause,[],none,false,[]⟩,[],false,[],none,none,[],offsetFirst⟩ out
        (itemUses ++ fromUses ++ whereUses)

structure Certificate (p : Profile) (tables : Catalog) (params : SelectContract.ParameterEnv) (q : Advanced.Query) where
  output : List OutputColumn
  uses : List Parameter
  valid : Derivation p tables params q output uses
  notationOK : ParameterOrder uses

def handles (q : Advanced.Query) : Bool :=
  match q.body with
  | .select s =>
    let testedItem := s.items.any fun item => match item with
      | .expression (.exists q) _ | .expression (.unary .not (.exists q)) _ =>
          match q.body with
          | .select body => body.whereClause.isSome || (s.source.isSome && body.items.any (fun
              | .expression (.column ..) _ => true
              | _ => false))
          | _ => false
      | _ => false
    (testedItem || s.whereClause.any containsExists) && s.groupBy.isEmpty && s.having.isNone &&
      !s.distinct && s.distinctOn.isEmpty && q.orderBy.isEmpty && q.limit.isNone && q.offset.isNone &&
      q.ctes.isEmpty && !q.recursive && q.locking.isEmpty
  | _ => false

end SQLean.CorrelatedContract
