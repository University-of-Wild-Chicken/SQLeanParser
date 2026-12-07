import SQLean.TruncateContract.Spec
import SQLean.SelectContract.Checker

namespace SQLean.TruncateContract
open Advanced SelectContract

private def externalName := unsupported "truncate_namespace"
  "The catalog does not resolve database qualifications, system namespaces or legacy physical schemas"

private def bindTargets (catalog : Catalog) : (fuel : Nat) → (targets : List TruncateTarget) →
    Except Failure {ids // Bindings catalog targets ids}
  | _, [] => .ok ⟨[], .nil⟩
  | 0, _ :: _ => .error exhausted
  | fuel + 1, target :: rest => do
    if localDb : target.database = none then
      if userNamespace : ordinaryNamespace target.schema then
        match resolved : catalog.filter (fun t => t.matchesReference target.name target.schema) with
        | [table] =>
          if ordinary : ordinaryNamespace table.schema then
            let tail ← bindTargets catalog fuel rest
            return ⟨table.identity :: tail.val, .cons localDb userNamespace resolved ordinary tail.property⟩
          else throw externalName
        | [] =>
          if target.schema.isSome && catalog.any (fun t => t.name == target.name && t.schema.isNone) then
            throw externalName
          throw (invalid "truncate_target" s!"'{target.name}' does not resolve to a truncatable table in the catalog")
        | _ => throw (invalid "truncate_target" s!"Ambiguous table '{target.name}'")
      else throw externalName
    else throw externalName

def check (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (command : TruncateTable) (fuel : Nat := 1024) :
    Except Failure (Certificate profile catalog params command) := do
  if fuel = 0 then throw exhausted
  let ⟨env⟩ ← checkEnvironment profile catalog params
  let bindings ← bindTargets catalog fuel (command.first :: command.rest)
  return ⟨bindings.val.eraseDups, .truncate env.wellFormed env.collations env.supported bindings.property⟩

end SQLean.TruncateContract
