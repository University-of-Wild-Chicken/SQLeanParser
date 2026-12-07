import SQLean.WithContract.Spec
import SQLean.MutationContract.Checker

namespace SQLean.WithContract
open SelectContract Advanced

private def requireProof (p : Prop) [Decidable p] (err : Failure) : Except Failure (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error err

structure Analyzed (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (env : CTEEnv) (cmd : WithBody) where
  output : List OutputColumn
  uses : List Parameter
  valid : BodyValid profile catalog params env cmd output uses

def analyze (fuel : Nat) (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (env : CTEEnv) : (cmd : WithBody) → Except Failure (Analyzed profile catalog params env cmd)
  | .query q => do
    if SetReturningContract.handles q then
      let cert ← SetReturningContract.analyze fuel profile catalog params env q
      return ⟨cert.output, cert.uses, .projectSet cert.valid⟩
    let cert ← checkQueryIn fuel profile catalog params env q
    return ⟨cert.output, cert.uses, .query cert.valid⟩
  | .insert i => do
    let cert ← MutationContract.analyzeIn fuel profile catalog params env (.insert i)
    return ⟨cert.output, cert.uses, .insert cert.valid⟩
  | .update u => do
    let cert ← MutationContract.analyzeIn fuel profile catalog params env (.update u)
    return ⟨cert.output, cert.uses, .update cert.valid⟩
  | .delete d => do
    let cert ← MutationContract.analyzeIn fuel profile catalog params env (.delete d)
    return ⟨cert.output, cert.uses, .delete cert.valid⟩

structure ScopeResult (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (recursive : Bool) (env : CTEEnv) (blocked : List Name) (bindings : List WithBinding) where
  visible : CTEEnv
  unreadable : List Name
  uses : List Parameter
  valid : Bindings profile catalog params recursive env blocked bindings visible unreadable uses

private def checkReads (blocked : List Name) (body : WithBody) :=
  requireProof (ready blocked body = true) (invalid "with_returning" "A referenced data-modifying CTE requires RETURNING")

def checkBindings (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (recursive : Bool) : (fuel : Nat) → (env : CTEEnv) → (blocked : List Name) → (bindings : List WithBinding) →
    Except Failure (ScopeResult profile catalog params recursive env blocked bindings)
  | _, env, blocked, [] => .ok ⟨env, blocked, [], .nil⟩
  | 0, _, _, _ :: _ => .error exhausted
  | fuel + 1, env, blocked, head :: tail => do
    let ⟨deps⟩ ← requireProof (ordered recursive head tail = true)
      (unsupported "with_recursive_dependency" "Recursive and reordered writable WITH dependencies require additional rules")
    let ⟨source⟩ ← checkReads blocked head.body
    let body ← analyze fuel profile catalog params env head.body
    let ⟨aliases⟩ ← requireProof (ColumnAliasesValid head.columns body.output)
      (invalid "with_aliases" "WITH aliases require a corresponding output column and a nonempty name")
    let rest ← checkBindings profile catalog params recursive fuel (nextEnv env head body.output) (nextUnreadable blocked head) tail
    return ⟨rest.visible, rest.unreadable, _, .cons deps source body.valid aliases rest.valid⟩

private def environment (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (snapshot : Option NominalContract.Snapshot) :
    Except Failure (PLift (WellFormedEnvironment catalog params ∧ Types catalog params snapshot ∧ CollationEnvironment profile catalog)) := do
  if hs : snapshot.isSome then
    let s := snapshot.get hs
    if decl : CatalogStatementContract.Declared s catalog params then
      let ⟨well⟩ ← requireProof (WellFormedEnvironment catalog params) (invalid "invalid_environment" "Malformed catalog or parameter declarations")
      let ⟨coll⟩ ← requireProof (CollationEnvironment profile catalog) (invalid "invalid_collation_environment" "Malformed collation declarations")
      return ⟨well, (Option.some_get hs) ▸ Types.registered decl, coll⟩
  let ⟨env⟩ ← checkEnvironment profile catalog params
  return ⟨env.wellFormed, .concrete env.supported, env.collations⟩

def check (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (cmd : WithStatement)
    (fuel : Nat := 1024) (snapshot : Option NominalContract.Snapshot := none) : Except Failure (Certificate profile catalog params cmd snapshot) := do
  if fuel = 0 then throw exhausted
  let ⟨env⟩ ← environment profile catalog params snapshot
  let ⟨present⟩ ← requireProof (cmd.bindings.isEmpty = false) (invalid "with_empty" "WITH requires at least one definition")
  let ⟨names⟩ ← requireProof ((cmd.bindings.map (·.name)).Nodup) (invalid "with_duplicate" "Repeated CTE name")
  let ⟨named⟩ ← requireProof (cmd.bindings.all (fun b => !b.name.isEmpty) = true) (invalid "with_name" "Empty CTE name")
  let ⟨single⟩ ← requireProof (singleWith cmd.body = true) (invalid "with_nested" "Multiple WITH clauses on one query")
  let scope ← checkBindings profile catalog params cmd.recursive fuel [] [] cmd.bindings
  let ⟨source⟩ ← checkReads scope.unreadable cmd.body
  let body ← analyze fuel profile catalog params scope.visible cmd.body
  let ⟨order⟩ ← requireProof (ParameterOrder (scope.uses ++ body.uses))
    (invalid "parameter_notation" "Use one parameter notation across WITH definitions and the final statement")
  return ⟨body.output, _, .statement env.1 env.2.1 env.2.2 present names named single scope.valid source body.valid order⟩

end SQLean.WithContract
