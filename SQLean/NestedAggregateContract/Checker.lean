import SQLean.NestedAggregateContract.Spec
import SQLean.AggregateContract.Checker

namespace SQLean.NestedAggregateContract
open Advanced SelectContract

private def gap := unsupported "nested_aggregate" "The nested query requires additional aggregate, source or lexical-scope rules"
private def need (p : Prop) [Decidable p] : Except Failure (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error gap

private structure Projected (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) (s : SelectContract.Scope)
    (items : List Advanced.SelectItem) (groups : List Advanced.Expr) where
  keys : List WindowColumn
  output : List OutputColumn
  uses : List Parameter
  proof : Projection p t ps s items groups keys output uses

private def projection (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) (s : SelectContract.Scope)
    (items : List Advanced.SelectItem) (groups : List Advanced.Expr) (n : Nat) : Except Failure (Projected p t ps s items groups) := do
  if grouped : items.any AggregateContract.direct = true ∨ groups ≠ [] then
    let ⟨safe⟩ ← need (localItems s true items = true)
    let keys ← AggregateContract.checkGroups p t ps s n groups
    let ⟨out,uses,typed⟩ ← AggregateContract.checkItems p t ps s keys.val n items
    return ⟨keys.val,out,uses,.aggregate grouped safe keys.property typed⟩
  let ⟨empty⟩ ← need (groups = [])
  let ⟨present⟩ ← need (items ≠ [])
  let ⟨safe⟩ ← need (localItems s false items = true)
  let result ← checkReturningIn n p t ps [] s items
  return ⟨[],result.output,result.uses,empty ▸ Projection.ordinary present safe result.valid⟩

private structure Source (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) (src : Option Advanced.From) where
  scope : SelectContract.Scope
  uses : List Parameter
  proof : Input p t ps src scope uses

private def source (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv)
    (child : SubqueryChecker (Derivation p t ps []) []) (n : Nat) (src : Option Advanced.From) : Except Failure (Source p t ps src) := do
  match eq : src with
  | some (.derived q a names false) =>
    let c ← child q
    let ⟨name⟩ ← need (a ≠ "")
    let ⟨aliases⟩ ← need (ColumnAliasesValid names c.output)
    return ⟨_,c.uses,eq.symm ▸ Input.derived c.valid name aliases⟩
  | _ =>
    let ⟨ordinary⟩ ← need (CorrelatedContract.localFrom src = true)
    let c ← checkSource n p t ps [] src
    return ⟨c.scope,c.uses,.base ordinary c.valid⟩

private def having (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) (s : SelectContract.Scope) (keys : List WindowColumn)
    (child : SubqueryChecker (Derivation p t ps []) []) (n : Nat) (h : Option Advanced.Expr) : Except Failure {us // Having p t ps s keys h us} := do
  match eq : h with
  | some (.binary op a (.scalarQuery q)) =>
    let ⟨cmp⟩ ← need (AggregateContract.numericComparison op = true)
    let ⟨localArg⟩ ← need (aggregateLocal s a = true)
    let ⟨lhs,_,value⟩ ← AggregateContract.checkValue p t ps s [] n a
    let c ← child q
    match width : c.output with
    | [rhs] =>
      let ⟨num⟩ ← need ((lhs.type.base.numericRank.isSome && rhs.type.base.numericRank.isSome) = true)
      return ⟨_,eq.symm ▸ Having.scalar cmp localArg value (width ▸ c.valid) num⟩
    | _ => throw gap
  | _ =>
    let c ← AggregateContract.checkHaving p t ps s keys n h
    return ⟨c.val,.ordinary c.property⟩

private def derive (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) :
    (fuel : Nat) → (outer : List SelectContract.Scope) → SubqueryChecker (Derivation p t ps outer) []
  | 0, _, _ => throw exhausted
  | n+1, outer, q => do
    match eq : q with
    | ⟨.select ⟨items,src,whereClause,groups,hav,false,[]⟩,[],false,orders,lim,off,[],_⟩ =>
      let child := derive p t ps n
      let st ← source p t ps (child []) (n+1) src
      let cols ← projection p t ps st.scope items groups (n+1)
      let ⟨ordinary⟩ ← need ((groups.isEmpty && !items.any AggregateContract.direct) = true →
        hav = none ∧ orders.all (fun order => (AggregateContract.sortTarget cols.output order.expr).isSome) = true)
      let scopes := st.scope :: outer
      let ⟨bindings⟩ ← need (whereClause.all (references scopes true) = true)
      let pred ← checkPredicateCore (Derivation p t ps scopes) [] (child scopes) (n+1) p ps (CorrelatedContract.overlay scopes) whereClause
      let h ← having p t ps st.scope cols.keys (child []) (n+1) hav
      let ordering ← AggregateContract.checkOrders p t ps st.scope cols.keys cols.output (n+1) orders
      let paginate := checkPaginationCore NoSubqueries [] noSubqueryChecker (n+1) p ps
      let l ← paginate lim
      let f ← paginate off
      let children := fun child cols refs (proof : Derivation p t ps scopes [] child cols refs) => proof
      return ⟨cols.output,_,eq.symm ▸ Derivation.select st.proof cols.proof ordinary bindings children pred.property h.property ordering.property l.property f.property⟩
    | _ => throw gap

def check (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) (q : Advanced.Query) (n : Nat) :
    Except Failure (Certificate p t ps q) := do
  if n == 0 then throw exhausted
  let _ ← (RenderContract.inspectQuery q).mapError (fun _ => gap)
  let ⟨env⟩ ← checkEnvironment p t ps
  let c ← derive p t ps n [] q
  if order : ParameterOrder c.uses then return ⟨c.output,c.uses,env.wellFormed,env.supported,env.collations,c.valid,order⟩
  throw gap

end SQLean.NestedAggregateContract
