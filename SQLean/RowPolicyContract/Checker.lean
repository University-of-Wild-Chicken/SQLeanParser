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

def check (p : Profile) (tables : Catalog) (state : Option PrivilegeContract.State)
    (policies : Option Registry) (cmd : PolicyDDL) (fuel : Nat) (composites : Option CompositeContract.Registry := none) :
    Except Failure (Certificate p tables state policies cmd composites) := do
  if fuel == 0 then throw exhausted
  match hs : state, hr : policies with
  | some s, some rs =>
    let ⟨wf⟩ ← require (wellFormed s rs = true) (invalid "policy.catalog" "Inconsistent policy or ownership metadata")
    let ⟨env⟩ ← checkEnvironment p tables []
    match ht : edit s rs cmd with
    | .error reason => throw (failure reason)
    | .ok (id,after) =>
      let ⟨identity⟩ ← require ((tables.filter (fun t => t.matchesReference cmd.table cmd.schema)).map
        (fun t => (t.schema.getD "public",t.name)) = [(id.schema.getD "public",id.name)])
        (unsupported "policy.identity" "Table visibility and ownership inventories must resolve the same target")
      let src ← checkSource fuel p tables [] [] (some (.table cmd.table none [] cmd.schema))
      let ⟨noUses⟩ ← require (src.uses = []) (unsupported "policy.source" "Expected an ordinary base-table source")
      let ⟨usingOk⟩ ← CompositeContract.checkPredicate p tables src.scope composites cmd.usingExpr fuel
      let ⟨checkOk⟩ ← CompositeContract.checkPredicate p tables src.scope composites cmd.checkExpr fuel
      let ⟨out⟩ ← require (wellFormed s after = true) (invalid "policy.output" "Inconsistent resulting policy metadata")
      return ⟨s,rs,after,id,src.scope,⟨hs,hr⟩,⟨env.wellFormed,env.supported,env.collations⟩,wf,ht,
        identity,noUses ▸ src.valid,usingOk,checkOk,out⟩
  | _, _ => throw (unsupported "policy.catalog" "Supply the policy inventory and effective target ownership")

end SQLean.RowPolicyContract
