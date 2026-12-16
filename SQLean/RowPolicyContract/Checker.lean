import SQLean.StoredPredicate
import SQLean.RowPolicyContract.Spec
import SQLean.CompositeContract.Checker

namespace SQLean.RowPolicyContract
open Advanced SelectContract

private def failure : Error → Failure
  | .duplicate => invalid "postgresql.42710" "Policy already exists for this table"
  | .absent => invalid "postgresql.42704" "Policy does not exist for this table"
  | .badRole => invalid "postgresql.42704" "Unknown policy role"
  | .options => invalid "postgresql.42601" "Policy command and predicate clauses are incompatible"
  | .owner | .lookup => unsupported "policy.target" "Policy target needs a registered ordinary table with direct ownership"

private def require (p : Prop) [Decidable p] (e : Failure) : Except Failure (PLift p) :=
  if h : p then pure ⟨h⟩ else throw e

private def selfRoles (cmd : PolicyDDL) : Bool :=
  cmd.roles.all fun ns => ns.all fun r => !(r matches .named _)

private def predicateFailure (e : Option Advanced.Expr) : Failure → Failure
  | .invalid d =>
    if d.code == "predicate_type" && (e matches some (.decimal _)) then
      invalid "postgresql.42804" d.message
    else if d.code == "column_binding" &&
        (e matches some (.unary _ (.column none _ none))) then
      invalid "postgresql.42703" d.message
    else .invalid d
  | other => other

def check (p : Profile) (tables : Catalog) (state : Option PrivilegeContract.State)
    (policies : Option Registry) (cmd : PolicyDDL) (fuel : Nat) (composites : Option CompositeContract.Registry := none)
    (namespaceState : Option TableNamespace.State := none) :
    Except Failure (Certificate p tables state policies cmd composites) := do
  if fuel == 0 then throw exhausted
  unless compatibleOptions cmd do throw (failure .options)
  if let some s := state then
    unless PrivilegeContract.wellFormed s do
      throw (invalid "policy.catalog" "Inconsistent ownership metadata")
    if let .error reason := requestedRoles s cmd then throw (failure reason)
  if let some ns := namespaceState then
    unless TableNamespace.wellFormed ns && TableNamespace.compatible ns tables do
      throw (invalid "policy.catalog" "Inconsistent relation namespace")
    if StoredPredicate.absent ns cmd.schema cmd.table && (state.isSome || selfRoles cmd) then
      if state.any fun s => s.searchPath != ns.searchPath ||
          s.objects.any fun o => o.id.name == cmd.table &&
            (o.id.kind == .table || o.id.kind == .sequence) && o.id.schema.any ns.searchPath.contains then
        throw (invalid "policy.catalog" "Privilege metadata disagrees with the relation namespace")
      throw (invalid "postgresql.42P01" "Policy target relation is absent")
  match hs : state with
  | none =>
    if cmd.usingExpr.any (fun e => (StoredPredicate.refute e).isSome) ||
        cmd.checkExpr.any (fun e => (StoredPredicate.refute e).isSome) then
      throw (invalid "policy.default" "DEFAULT cannot occur in this policy predicate. The first SQLSTATE depends on target and role resolution")
    throw (unsupported "policy.catalog" "Supply effective roles and target ownership")
  | some s =>
    match hp : prepare s cmd with
    | .error reason => throw (failure reason)
    | .ok (id,roles) =>
      let ⟨env⟩ ← checkEnvironment p tables []
      let ⟨identity⟩ ← require ((tables.filter (fun t => t.matchesReference cmd.table cmd.schema)).map
        (fun t => (t.schema.getD "public",t.name)) = [(id.schema.getD "public",id.name)])
        (unsupported "policy.identity" "Table visibility and ownership inventories must resolve the same target")
      let src ← checkSource fuel p tables [] [] (some (.table cmd.table none [] cmd.schema))
      let ⟨noUses⟩ ← require (src.uses = []) (unsupported "policy.source" "Expected an ordinary base-table source")
      let ⟨usingOk⟩ ← (CompositeContract.checkPredicate p tables src.scope composites cmd.usingExpr fuel).mapError
        (predicateFailure cmd.usingExpr)
      let ⟨checkOk⟩ ← (CompositeContract.checkPredicate p tables src.scope composites cmd.checkExpr fuel).mapError
        (predicateFailure cmd.checkExpr)
      match hr : policies with
      | none => throw (unsupported "policy.catalog" "Supply the existing row policies")
      | some rs =>
        let ⟨wf⟩ ← require (wellFormed s rs = true) (invalid "policy.catalog" "Inconsistent policy or ownership metadata")
        match ht : finish rs cmd id roles with
        | .error reason => throw (failure reason)
        | .ok after =>
          let ⟨out⟩ ← require (wellFormed s after = true) (invalid "policy.output" "Inconsistent resulting policy metadata")
          return ⟨s,rs,after,id,src.scope,⟨hs,hr⟩,⟨env.wellFormed,env.supported,env.collations⟩,wf,edit_prepared hp ht,
            identity,noUses ▸ src.valid,usingOk,checkOk,out⟩

end SQLean.RowPolicyContract
