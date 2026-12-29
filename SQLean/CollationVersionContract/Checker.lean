import SQLean.CollationVersionContract.Spec
import SQLean.SelectContract.Checker

namespace SQLean.CollationVersionContract
open Advanced SelectContract

private def need (p : Prop) [Decidable p] (err : Failure) : Except Failure (PLift p) :=
  if h : p then pure ⟨h⟩ else throw err

def check (state : Option State) (ref : ConstraintRef) (fuel : Nat) : Except Failure (Certificate state ref) := do
  if fuel == 0 then throw exhausted
  match env : state with
  | none => throw (unsupported "collation_version.state" "Supply a collation version and provider inventory")
  | some s =>
    let ⟨wf⟩ ← need (legal s = true) (invalid "collation_version.state" "Inconsistent collation inventory")
    let ⟨db⟩ ← need (ref.database.all (· == s.database) = true) (invalid "postgresql.0A000" "Cross-database collation lookup is unavailable")
    -- A superuser sees every namespace. An ordinary role may have a partial visible inventory.
    if s.superuser && !ref.schema.all s.schemas.contains then
      throw (invalid "postgresql.3F000" "No such collation namespace")
    let ⟨usage⟩ ← need (ref.schema.all (fun ns => s.superuser || s.usable.contains ns) = true)
      (unsupported "collation_version.namespace" "Unknown or inaccessible collation namespace")
    match h : resolve s ref with
    | none => throw (invalid "postgresql.42704" "No such collation for the database encoding")
    | some r =>
      let ⟨ordinary⟩ ← need (r.oid ≠ 100) (invalid "postgresql.XX000" "The database default collation requires ALTER DATABASE")
      let ⟨owner⟩ ← need (s.superuser = true ∨ r.owner ∈ s.ownedRoles) (invalid "postgresql.42501" "Collation ownership is required")
      let ⟨known⟩ ← need (r.observed = true) (unsupported "collation_version.provider" "Supply an actual version observation from the provider")
      let ⟨same⟩ ← need (r.stored.isSome = r.actual.isSome) (invalid "postgresql.XX000" "Cannot switch between versioned and unversioned collations")
      let ⟨out⟩ ← need (legal (updated s r) = true) (invalid "collation_version.output" "Inconsistent version successor")
      return ⟨s,env,wf,db,usage,r,h,ordinary,owner,known,same,_,rfl,out⟩

end SQLean.CollationVersionContract
