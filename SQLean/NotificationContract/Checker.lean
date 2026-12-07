import SQLean.NotificationContract.Spec
import SQLean.SelectContract.Checker
import SQLean.RenderContract.Admissibility

namespace SQLean.NotificationContract
open Advanced SelectContract

private def gap := unsupported "notification_cte" "Expected a conditional pg_notify row consumed by DELETE USING"
private def need (p : Prop) [Decidable p] : Except Failure (PLift p) := if h : p then .ok ⟨h⟩ else .error gap

private def payload (p : Profile) (ps : SelectContract.ParameterEnv) (scope : SelectContract.Scope) (fuel : Nat) :
    (msg : Advanced.Expr) → Except Failure {u // Payload p ps scope msg u}
  | .cast (.call ids args) target => do
    let ⟨json⟩ ← need (builtinName ids = some "json_build_object" ∨ builtinName ids = some "jsonb_build_object")
    let ⟨textType⟩ ← need (target = (⟨.text,[]⟩ : DataType))
    let ⟨pairs⟩ ← need (args.length % 2 = 0 ∧ args.length ≤ 100)
    let ts ← checkExprListCore NoSubqueries [] noSubqueryChecker fuel ps scope args
    let cs ← checkCollationListCore NoSubqueries [] noSubqueryChecker fuel p ps scope args
    let ⟨same⟩ ← need (ts.types = cs.types)
    let ⟨merge⟩ ← need ((CollationDerivation.mergeList cs.derivations).isSome = true)
    return ⟨_,.jsonObject json textType pairs ts.valid (same.symm ▸ cs.valid) merge⟩
  | _ => throw gap

private def effect (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) (env : CTEEnv) (fuel : Nat) :
    (q : Advanced.Query) → Except Failure {u // Effect p t ps env q u}
  | ⟨.select ⟨[.expression (.caseExpr none [(cond,.call ids [ch,msg])] none) none],src,none,[],none,false,[]⟩,
       [],false,[],none,none,[],_⟩ => do
    let input ← checkSource fuel p t ps env src
    let pred ← checkPredicateCore NoSubqueries [] noSubqueryChecker fuel p ps input.scope (some cond)
    let ⟨fn⟩ ← need (builtinName ids = some "pg_notify")
    let channel ← checkCompleteExprCore NoSubqueries [] noSubqueryChecker fuel p ps input.scope ch
    match ty : channel.type with
    | some ⟨.text,_⟩ =>
      let data ← payload p ps input.scope fuel msg
      return ⟨_,.conditional input.valid pred.property fn (ty ▸ channel.valid) (ty ▸ channel.collationValid) data.property⟩
    | _ => throw gap
  | _ => throw gap

def check (p : Profile) (t : Catalog) (ps : SelectContract.ParameterEnv) (snap : Option NominalContract.Snapshot) (fuel : Nat) :
    (w : WithStatement) → Except Failure (PLift (Valid p t ps snap w))
  | ⟨false,[⟨input,cols,_,.query q⟩,⟨effectName,[],_,.query e⟩],
      .delete ⟨n,alias,none,[],schema,some (.table ref none [] none)⟩⟩ => do
    if fuel == 0 then throw exhausted
    let _ ← (RenderContract.inspectQuery q).mapError (fun _ => gap)
    let _ ← (RenderContract.inspectQuery e).mapError (fun _ => gap)
    let ⟨same⟩ ← need (ref = effectName)
    let ⟨fresh⟩ ← need ((NominalContract.nameOK input && NominalContract.nameOK effectName && input != effectName) = true)
    let source ← checkQueryIn fuel p t ps [] q
    let ⟨aliases⟩ ← need (ColumnAliasesValid cols source.output)
    let notification ← effect p t ps [⟨input,renameOutput cols source.output,.ordinary⟩] fuel e
    let target ← checkTargetScope fuel p t ps n alias schema
    let ⟨other⟩ ← need (effectName ≠ alias.getD n)
    let ⟨order⟩ ← need (ParameterOrder (source.uses ++ notification.val ++ target.uses))
    let ⟨wf⟩ ← need (WellFormedEnvironment t ps)
    let ⟨decl⟩ ← need (CTERowsContract.allowed snap t ps)
    let ⟨coll⟩ ← need (CollationEnvironment p t)
    have proof := Valid.discard (m1 := _) (m2 := _) fresh source.valid aliases notification.property target.valid other order wf decl coll
    return ⟨by simpa only [same] using proof⟩
  | _ => throw gap
end SQLean.NotificationContract
