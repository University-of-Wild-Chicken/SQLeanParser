import SQLean.CTERowsContract.Spec
import SQLean.CatalogStatementContract.Rows
import SQLean.SetReturningContract.Checker
import SQLean.CorrelatedContract.Checker
import SQLean.AggregateContract.Checker

namespace SQLean.CTERowsContract
open Advanced SelectContract CatalogStatementContract

private def gap := unsupported "cte_row_sources" "Additional lexical binding, target or catalog rules are required for this WITH query"
private def need (p : Prop) [Decidable p] : Except Failure (PLift p) := if h : p then .ok ⟨h⟩ else .error gap
private def requireSome {α} (v : Option α) : Except Failure {a // v = some a} :=
  match v with | some a => .ok ⟨a,rfl⟩ | none => .error gap

private structure Result (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) (s : Option NominalContract.Snapshot)
    (env : CTEEnv) (q : Advanced.Query) where
  cols : List OutputColumn
  uses : List Parameter
  proof : Body p t ps s env q cols uses

private def analyze (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) (s : Option NominalContract.Snapshot)
    (env : CTEEnv) (q : Advanced.Query) (fuel : Nat) : Except Failure (Result p t ps s env q) := do
  if let .ok c := checkQueryIn fuel p t ps env q then return ⟨c.output,c.uses,.basic c.valid⟩
  if initial : env = [] then
    if AggregateContract.handles q then
      let grouped ← AggregateContract.analyze p t ps fuel q
      return ⟨grouped.output,grouped.uses,.grouped initial grouped.proof⟩
  if SetReturningContract.handles q then
    let c ← SetReturningContract.analyze fuel p t ps env q
    return ⟨c.output,c.uses,.setRows c.valid⟩
  match eq : q with
  | ⟨.select ⟨[.expression (.cast (.call ids [arg]) target) (some n)],none,none,[],none,distinct,[]⟩,[],false,[],none,none,[],_⟩ =>
    let ⟨label⟩ ← need (NominalContract.nameOK n = true)
    let ⟨fn⟩ ← need (SetReturningContract.builtin ids = true)
    let c ← checkCompleteExprCore NoSubqueries [] noSubqueryChecker fuel p ps .empty arg
    match ty : c.type with
    | some ⟨.array elem,_⟩ =>
      let ⟨identity⟩ ← need (concreteType target = some elem.unmodified ∧ elem = elem.unmodified)
      let ⟨cmp⟩ ← need ((!distinct || (elem.orderable && (!elem.collatable || (c.derivation.determinate && c.derivation.identity.isSome)))) = true)
      return ⟨_,_,eq.symm ▸ Body.castSet label fn (ty ▸ c.valid) (ty ▸ c.collationValid) identity cmp⟩
    | _ => throw gap
  | ⟨.select ⟨items,src,none,[],none,false,[]⟩,[],false,[],none,none,[],_⟩ =>
    let ⟨clear⟩ ← need (env.all (fun binding => !t.any (fun tab => tab.matchesReference binding.name none)) = true)
    let ⟨present⟩ ← need (items ≠ [])
    let source ← checkSource fuel p t ps env src
    let ⟨out,_uses,cols⟩ ← CorrelatedContract.checkTargets p t ps source.scope fuel items
    return ⟨out,_,eq.symm ▸ Body.correlated clear source.valid present cols⟩
  | _ => pure ()
  let ⟨types,registered⟩ ← requireSome s
  let ⟨form,found⟩ ← requireSome (Rows.form? q)
  let ⟨visible⟩ ← need (unshadowed env form = true)
  match resolved : t.filter (fun tab => tab.matchesReference form.name form.schema) with
  | [tab] =>
    let ⟨cs,fields⟩ ← requireSome (tab.columns.mapM (Rows.field types tab))
    let scope := Rows.RowScope.mk tab form.alias cs
    let ⟨parts,projections⟩ ← requireSome (form.items.mapM (Rows.project scope))
    let ⟨out,output⟩ ← requireSome (parts.flatten.mapM ordinary)
    let ⟨clauses⟩ ← need (Rows.clausesOK scope form parts.flatten [] = true)
    let ⟨simple⟩ ← need (q.orderBy = [] ∧ q.limit = none ∧ q.offset = none)
    let pred ← Rows.checkPredicate p types ps scope fuel form.predicate
    return ⟨out,pred.val,.nominal registered found visible resolved fields projections output clauses simple pred.property⟩
  | _ => throw gap

private structure Definitions (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) (s : Option NominalContract.Snapshot)
    (env : CTEEnv) (ctes : List Advanced.CTE) where
  result : CTEEnv
  uses : List Parameter
  proof : Bindings p t ps s env ctes result uses

private def definitions (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) (s : Option NominalContract.Snapshot)
    (env : CTEEnv) (fuel : Nat) : (ctes : List Advanced.CTE) → Except Failure (Definitions p t ps s env ctes)
  | [] => .ok ⟨env,[],.nil⟩
  | ⟨n,q,aliases,opts⟩ :: tail => do
    let ⟨ordinary⟩ ← need (opts.traversal = false)
    let ⟨fresh⟩ ← need ((NominalContract.nameOK n && !env.any (·.name == n)) = true)
    let checked ← analyze p t ps s env q fuel
    let ⟨valid⟩ ← need (ColumnAliasesValid aliases checked.cols)
    let rest ← definitions p t ps s (⟨n,renameOutput aliases checked.cols,.ordinary⟩ :: env) fuel tail
    return ⟨_,_,.cons ordinary fresh checked.proof valid rest.proof⟩

def check (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) (s : Option NominalContract.Snapshot)
    (q : Advanced.Query) (fuel : Nat) : Except Failure (Certificate p t ps s q) := do
  if fuel == 0 then throw exhausted
  let _ ← (RenderContract.inspectQuery q).mapError (fun _ => gap)
  let ⟨plain⟩ ← need (q.recursive = false)
  let ⟨present⟩ ← need (q.ctes ≠ [])
  let ⟨wf⟩ ← need (WellFormedEnvironment t ps)
  let ⟨decl⟩ ← need (allowed s t ps)
  let ⟨coll⟩ ← need (CollationEnvironment p t)
  let defs ← definitions p t ps s [] fuel q.ctes
  let body ← analyze p t ps s defs.result (withoutWith q) fuel
  let ⟨ordered⟩ ← need (ParameterOrder (defs.uses ++ body.uses))
  return ⟨body.cols,defs.result,defs.uses,body.uses,wf,decl,coll,plain,present,defs.proof,body.proof,ordered⟩
end SQLean.CTERowsContract
