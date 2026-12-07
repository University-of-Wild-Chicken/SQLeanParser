import SQLean.SetReturningContract.Spec

/-! Scalar procedure-like functions with PostgreSQL pseudo-type VOID as a top-level SELECT
target. VOID never enters the ordinary scalar type, cast, array or operator judgments. -/
namespace SQLean.BackendEffectContract
open Advanced SelectContract

def profileName := "sqlean-pg16-backend-void-v0.1"

inductive Function where
  | advisoryXactLock | notify
  deriving BEq, DecidableEq, Inhabited, Repr

def Function.name : Function → Name
  | .advisoryXactLock => "pg_advisory_xact_lock" | .notify => "pg_notify"

def Function.inputs : Function → List ScalarType
  | .advisoryXactLock => [.int64] | .notify => [.text,.text]

def function? (ids : List Name) := (builtinName ids).bind fun n =>
  [Function.advisoryXactLock, .notify].find? (fun f => f.name == n)

def handles (q : Advanced.Query) := match q.body with
  | .select s => s.items.any fun
    | .expression (.call ids _) _ => (function? ids).isSome
    | _ => false
  | _ => false

inductive Definitions (p : Profile) (params : SelectContract.ParameterEnv) :
    List Advanced.CTE → CTEEnv → List Parameter → Prop where
  | nil : Definitions p params [] [] []
  | setRows {opts : CTEOptions} (ordinary : opts.traversal = false) (nameOK : n ≠ "" ∧ n.utf8ByteSize < 64)
      (checked : SetReturningContract.Valid p [] params [] q cols uses) :
      Definitions p params [⟨n,q,[],opts⟩] [⟨n,cols,.ordinary⟩] uses

inductive Valid (p : Profile) (params : SelectContract.ParameterEnv) : Advanced.Query → Name → Prop where
  | projection (defs : Definitions p params ctes env cteUses)
      (src : SourceValid p [] params env source scope srcUses)
      (builtin : function? ids = some f)
      (typed : ExprListValidCore (QueryValid p [] params) params env scope args types argUses)
      (collated : ExprCollationListValidCore (QueryValid p [] params) p params env scope args types ds)
      (binds : KnownOrTextInputs (scalarInputs args types) f.inputs)
      (coerced : contextualCollations args types ds (concreteCollationTargets f.inputs) = some inputs)
      (merged : CollationDerivation.mergeList inputs = some coll)
      (label : ∀ n ∈ alias, n ≠ "" ∧ n.utf8ByteSize < 64)
      (notationOK : ParameterOrder (cteUses ++ argUses ++ srcUses)) :
      Valid p params ⟨.select ⟨[.expression (.call ids args) alias],source,none,[],none,false,[]⟩,
        ctes,false,[],none,none,[],false⟩ (alias.getD f.name)

structure Certificate (p : Profile) (params : SelectContract.ParameterEnv) (q : Advanced.Query) where
  label : Name
  environment : WellFormedEnvironment [] params
  supported : SupportedEnvironment [] params
  collations : CollationEnvironment p []
  valid : Valid p params q label

end SQLean.BackendEffectContract
