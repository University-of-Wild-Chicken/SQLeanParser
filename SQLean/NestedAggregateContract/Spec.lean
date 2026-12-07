import SQLean.AggregateContract.Spec

namespace SQLean.NestedAggregateContract
open Advanced SelectContract

def profileName := "sqlean-pg16-nested-aggregates-v0.1"

/- Verify nearest-scope bindings at this expression level. Each SubLink is
checked at a fresh lexical level by the recursive query judgment. -/
mutual
  def references (scopes : List SelectContract.Scope) (links : Bool) : Advanced.Expr → Bool
    | .column q n ns => CorrelatedContract.agrees scopes q n ns
    | .literal _ | .parameter _ | .decimal _ | .null => true
    | .binary _ a b | .distinctFrom a b _ | .pattern a b _ => references scopes links a && references scopes links b
    | .unary _ a | .cast a _ | .isNull a _ => references scopes links a
    | .between a b c _ => references scopes links a && references scopes links b && references scopes links c
    | .inList a vs => references scopes links a && referenceList scopes links vs
    | .pgScalar _ args | .substring _ args => referenceList scopes links args
    | .scalarQuery _ | .exists _ => links
    | .inQuery a _ => links && references scopes links a
    | _ => false
  def referenceList (scopes : List SelectContract.Scope) (links : Bool) : List Advanced.Expr → Bool
    | [] => true
    | a :: rest => references scopes links a && referenceList scopes links rest
end

/-- Restrict aggregate arguments to local scalar inputs. When every variable of
an inner aggregate is from an outer query, PostgreSQL can assign the aggregate
to that outer level. Such arguments cannot obtain this local typing proof. -/
def aggregateLocal (s : SelectContract.Scope) : Advanced.Expr → Bool
  | .countAll => true
  | .aggregate _ a _ => references [s] false a
  | .filteredAggregate a f => aggregateLocal s a && references [s] false f
  | .binary _ a b => aggregateLocal s a && aggregateLocal s b
  | .column .. | .literal _ | .parameter _ | .decimal _ => true
  | _ => false

def localItems (s : SelectContract.Scope) (agg : Bool) (items : List Advanced.SelectItem) := items.all fun item =>
  match item with
  | .all q ns => !agg && !(s.starColumns q ns).isEmpty
  | .expression e _ => if agg then aggregateLocal s e else references [s] false e

inductive Projection (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) (s : SelectContract.Scope) :
    List Advanced.SelectItem → List Advanced.Expr → List WindowColumn → List OutputColumn → List Parameter → Prop where
  | ordinary (nonempty : items ≠ []) (safe : localItems s false items = true)
      (typed : ItemsValidCore (QueryValid p t ps) p ps [] s items out uses) :
      Projection p t ps s items [] [] out uses
  | aggregate (grouped : items.any AggregateContract.direct = true ∨ groups ≠ [])
      (safe : localItems s true items = true) (keysValid : AggregateContract.GroupKeys p t ps s groups keys)
      (typed : AggregateContract.ItemsValid p t ps s keys items out uses) :
      Projection p t ps s items groups keys out uses

mutual
  inductive Derivation (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) :
      List SelectContract.Scope → CTEEnv → Advanced.Query → List OutputColumn → List Parameter → Prop where
    | select {cond : Option Advanced.Expr} {subqueries : SubqueryJudgment} (source : Input p t ps src s us)
        (projection : Projection p t ps s items groups keys out vs)
        (ordinary : (groups.isEmpty && !items.any AggregateContract.direct) = true →
          hav = none ∧ orders.all (fun order => (AggregateContract.sortTarget out order.expr).isSome) = true)
        (bindings : cond.all (references (s :: outer) true) = true)
        (children : ∀ child cols refs, subqueries [] child cols refs → Derivation p t ps (s :: outer) [] child cols refs)
        (condition : PredicateValidCore subqueries p ps [] (CorrelatedContract.overlay (s :: outer)) cond ws)
        (having : Having p t ps s keys hav hs)
        (ordering : AggregateContract.OrdersValid p t ps s keys out orders os)
        (limit : PaginationValidCore NoSubqueries p ps [] lim ls)
        (offset : PaginationValidCore NoSubqueries p ps [] off fs) :
        Derivation p t ps outer [] ⟨.select ⟨items,src,cond,groups,hav,false,[]⟩,[],false,orders,lim,off,[],first⟩ out
          (vs ++ us ++ ws ++ hs ++ os ++ (if first then fs ++ ls else ls ++ fs))

  inductive Input (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) :
      Option Advanced.From → SelectContract.Scope → List Parameter → Prop where
    | base (localOnly : CorrelatedContract.localFrom src = true) (typed : SourceValid p t ps [] src s uses) : Input p t ps src s uses
    | derived (child : Derivation p t ps [] [] q out uses) (validName : a ≠ "") (aliases : ColumnAliasesValid names out) :
        Input p t ps (some (.derived q a names false)) (SelectContract.Scope.ofOutput a (renameOutput names out)) uses

  inductive Having (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) :
      SelectContract.Scope → List WindowColumn → Option Advanced.Expr → List Parameter → Prop where
    | ordinary (typed : AggregateContract.Having p t ps s keys e uses) : Having p t ps s keys e uses
    | scalar (cmp : AggregateContract.numericComparison op) (localArg : aggregateLocal s a)
        (left : AggregateContract.ValueValid p t ps s [] a lhs us) (child : Derivation p t ps [] [] q [rhs] vs)
        (numbers : lhs.type.base.numericRank.isSome && rhs.type.base.numericRank.isSome) :
        Having p t ps s keys (some (.binary op a (.scalarQuery q))) (us ++ vs)
end

structure Certificate (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) (q : Advanced.Query) where
  output : List OutputColumn
  uses : List Parameter
  environment : WellFormedEnvironment t ps
  supported : SupportedEnvironment t ps
  collations : CollationEnvironment p t
  valid : Derivation p t ps [] [] q output uses
  ordered : ParameterOrder uses
end SQLean.NestedAggregateContract
