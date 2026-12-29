import SQLean.CopyContract.FieldSpec
import SQLean.CopyContract.Checker
import SQLean.MergeFieldContract.Checker

namespace SQLean.CopyContract.Field
open Advanced SelectContract MergeFieldContract

def conditions := [
  "Complete COPY privileges on writable ordinary tables without row security, generated columns, identity columns or rewrite rules. Conflict keys denote immediate unconditional unique indexes.",
  "Named row descriptors, effective visibility, built-in types, assignment casts and default collations match PostgreSQL 16.15. Field reads use declared attributes without function-call reinterpretation.",
  "Transfer data, runtime errors, triggers, constraints and external I/O remain external."]

private def checked {α : Type} (x : Except Failure α) : Except Failure {a // x = .ok a} :=
  match x with
  | .ok a => .ok ⟨a,rfl⟩
  | .error d => .error d

private def prepared {α : Type} (x : Except Error α) : Except Failure {a // x = .ok a} :=
  match x with
  | .ok a => .ok ⟨a,rfl⟩
  | .error e => .error (CopyContract.fail e)

private def input (p : Profile) (ts : Catalog) (fuel : Nat) :
    (t : Option MutationTree) → Except Failure (PLift (Input p ts t))
  | none => pure ⟨trivial⟩
  | some tree => do
    let c ← MutationTreeContract.check p (scalars ts) [] tree fuel
    return ⟨⟨_,c.valid⟩⟩

private def requireProof (proposition : Prop) [Decidable proposition] (error : Failure) :
    Except Failure (PLift proposition) :=
  if h : proposition then .ok ⟨h⟩ else .error error

private def extract {α : Type} (x : Option α) : Except Failure {v // x = some v} :=
  match x with
  | some a => .ok ⟨a,rfl⟩
  | none => .error outside

def check (p : Profile) (ts rows : Catalog) (s : State) (cmd : CopyCommand) (fuel : Nat) :
    Except Failure (Certificate p ts rows s cmd) := do
  if fuel == 0 then throw exhausted
  let ⟨tree,subject⟩ ← extract (written? cmd.subject)
  let ⟨direction⟩ ← requireProof (cmd.fromInput = false ∧ cmd.predicate = none) (CopyContract.fail .syntax)
  let ⟨wf⟩ ← requireProof (wellFormed ts s = true)
    (invalid "copy.catalog" "Inconsistent relation and column COPY privileges")
  let ⟨layout⟩ ← requireProof (CatalogWellFormed (ts ++ rows))
    (invalid "copy.field_catalog" "Supply distinct table and composite identities with well-formed columns")
  let channel ← prepared (endpoint s cmd.fromInput cmd.endpoint)
  let ready ← prepared (prepare ts s cmd)
  let format ← prepared (options cmd.fromInput cmd.options)
  let ⟨access⟩ ← requireProof (writeAccess ts s = true)
    (unsupported "copy.query_privileges" "Extended COPY mutations need complete ordinary table privileges")
  let ⟨bound⟩ ← requireProof (writeBound ts tree = true) (CopyContract.fail .missingRelation)
  let ⟨returns⟩ ← requireProof (producesRows tree = true ∧ subjectOK cmd.subject cmd.fromInput cmd.predicate = true)
    (CopyContract.fail .feature)
  let ⟨action,extracted⟩ ← extract (plan tree)
  let ⟨table,found⟩ ← extract ((MutationTreeContract.relationName action.target.path).bind
    (fun (n,ns) => MergeFieldContract.resolve ts n ns))
  let ⟨safe⟩ ← requireProof (safeProjection ts action table = true) outside
  let env ← checkEnvironment p (scalars ts) []
  let source ← input p ts fuel action.input
  let req ← checked (assignments (ts ++ rows) table action)
  let leaves ← checked (MergeFieldContract.leaves (ts ++ rows) table req.val)
  let bounds ← checkBounds p (scalars ts) [] .empty fuel (groups req.val.targets)
  let child := checkExpressionSubquery fuel p (scalars ts) [] []
  let values ← MutationContract.checkWrites p (scalars ts) [] [] .empty child fuel req.val.values leaves.val
  let cols ← checked (action.returning.mapM (result (ts ++ rows) table))
  let forced ← prepared (forceColumns format.val (cols.val.map OutputColumn.name) (cols.val.map OutputColumn.name))
  let ⟨hb⟩ ← requireProof (bounds.val = []) outside
  let ⟨hv⟩ ← requireProof (values.val = []) outside
  return ⟨tree,subject,returns.2,direction,returns.1,bound,wf,access,channel.property,ready.property,
    format.val,format.property,layout,⟨env.down.wellFormed,env.down.supported,env.down.collations⟩,
    action,extracted,table,found,safe,source.down,req.val,req.property,leaves.val,leaves.property,
    hb ▸ bounds.property,hv ▸ values.property,cols.val,cols.property,forced.property⟩

end SQLean.CopyContract.Field
