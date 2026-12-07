import SQLean.TransactionControl.Spec
import SQLean.SelectContract.Checker

namespace SQLean.TransactionControlContract
open Advanced SelectContract

private def require (p : Prop) [Decidable p] (error : Failure) : Except Failure (PLift p) :=
  if h : p then pure ⟨h⟩ else throw error

private def bad (state message : String) := invalid ("postgresql." ++ state) message

private def refChecks (s : State) (database schema : Option Name) :
    Except Failure (PLift (database.all (· == s.database) = true ∧ schema.all s.schemas.contains = true ∧ schema.any s.unusableSchemas.contains = false)) := do
  let ⟨db⟩ ← require (database.all (· == s.database) = true) (bad "0A000" "Cross-database references are not implemented")
  let ⟨ns⟩ ← require (schema.all s.schemas.contains = true) (bad "3F000" "Schema does not exist")
  let ⟨usage⟩ ← require (schema.any s.unusableSchemas.contains = false) (bad "42501" "Missing USAGE privilege for explicitly named schema")
  return ⟨db, ns, usage⟩

private def locks (s : State) (mode : TableLockMode) (nowait : Bool) :
    (ts : List TruncateTarget) → Except Failure {ids // LockBindings s mode ts ids}
  | [] => pure ⟨[], .nil⟩
  | t :: ts => do
    let ⟨db, ns, usage⟩ ← refChecks s t.database t.schema
    match h : resolveTable s t with
    | none =>
      if let some o := (relationId s t).bind (fun id => s.otherRelations.find? (fun o => o.id == id)) then
        if [.view, .partitionedTable].contains o.kind then
          throw (unsupported "lock_expansion" "View or partition lock acquisition requires dependent locks and privileges")
        throw (bad "42809" "PostgreSQL cannot lock this relation kind with LOCK TABLE")
      throw (bad "42P01" "Relation does not exist")
    | some o =>
      let ⟨acl⟩ ← require (allowed o mode = true) (bad "42501" "Insufficient privilege for requested table lock mode")
      let conflict := if nowait then bad "55P03" "Conflicting relation lock is held in another session" else
        unsupported "lock_wait" "Command must wait for another transaction"
      let ⟨free⟩ ← require (o.others.any (conflicts mode) = false) conflict
      let tail ← locks s mode nowait ts
      return ⟨o.id :: tail.val, .cons db ns usage h acl free tail.property⟩

private def bindings (s : State) (defer : Bool) :
    (rs : List ConstraintRef) → Except Failure {xs // ConstraintBindings s defer rs xs}
  | [] => pure ⟨[], .nil⟩
  | r :: rs => do
    let ⟨db, ns, usage⟩ ← refChecks s r.database r.schema
    let xs := resolveConstraints s r
    let ⟨found⟩ ← require (xs ≠ []) (bad "42704" "Constraint does not exist")
    let ⟨eligible⟩ ← require (defer = false ∨ xs.all (·.deferrable) = true)
      (bad "42809" "A named constraint is not deferrable")
    let tail ← bindings s defer rs
    return ⟨xs ++ tail.val, .cons db ns usage rfl found eligible tail.property⟩

private def choose (s : State) (defer : Bool) : (names : Option (ConstraintRef × List ConstraintRef)) →
    Except Failure {xs // Chosen s defer names xs}
  | none => pure ⟨_, .all⟩
  | some (a, rest) => do
    let r ← bindings s defer (a :: rest)
    return ⟨r.val, .named r.property⟩

private def execute (s : State) : (cmd : Advanced.TransactionControl) → Except Failure {after // Transition s cmd after []}
  | .lockTable a ts m nw => do
    let ⟨_live⟩ ← require (s.transaction ≠ .failed) (bad "25P02" "Current transaction is aborted")
    let ⟨active⟩ ← require (s.transaction = .active) (bad "25P01" "LOCK TABLE requires a transaction block")
    let xs ← locks s m nw (a :: ts)
    return ⟨_, .lock active xs.property⟩
  | .setConstraints names defer => do
    let ⟨_live⟩ ← require (s.transaction ≠ .failed) (bad "25P02" "Current transaction is aborted")
    let ⟨covered⟩ ← require (ordinaryConstraints s = true) (unsupported "constraint_catalog" "Foreign and partitioned table constraint inventories are outside this profile")
    let focus ← choose s defer names
    let ⟨safe⟩ ← require (defer = true ∨ focus.val.all (!·.pending) = true)
      (unsupported "pending_constraint_events" "Immediate checking requires evaluating pending row or trigger events")
    return ⟨_, .set _live covered focus.property safe⟩

def check (catalog : Catalog) (state : Option State) (cmd : Advanced.TransactionControl) (fuel : Nat := 1024) :
    Except Failure (Certificate catalog state cmd) := do
  if fuel == 0 then throw exhausted
  match h : state with
  | none => throw (unsupported "transaction_control_environment" "Supply the transactionControl catalog and session snapshot")
  | some s =>
    let ⟨before⟩ ← require (consistent catalog s = true)
      (unsupported "transaction_control_snapshot" "Supply complete, schema-qualified ordinary tables, effective ACLs, lock grants and coherent constraint timing")
    let result ← execute s cmd
    let ⟨after⟩ ← require (consistent catalog result.val = true)
      (unsupported "transaction_control_successor" "The resulting transaction state requires new evidence")
    return ⟨s,h,before,result.val,result.property,after⟩

end SQLean.TransactionControlContract
