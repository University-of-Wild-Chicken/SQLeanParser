import SQLean.SystemViewContract.Spec
import SQLean.SelectContract.Checker
import SQLean.RenderContract.Admissibility

namespace SQLean.SystemViewContract
open Advanced SelectContract

private def classify (q : Advanced.Query) : Except Failure {hints // Shape q hints} := do
  match found : direct q with
  | some hints => return ⟨hints, .read found⟩
  | none =>
    match eq : q with
    | ⟨.select ⟨[.expression (.exists child) alias], none, none, [], none, false, []⟩,
       [], false, [], none, none, [], false⟩ =>
      match inner : direct child with
      | some _ => return ⟨_,eq.symm ▸ Shape.existsRead (alias := alias) inner⟩
      | none => throw (unsupported "domain_subquery" "Expected a read-only system view as the EXISTS child")
    | _ => throw (unsupported "domain_expression" "Domain coercion for this query shape is outside the system-view contract")

def check (profile : Profile) (registry : Registry) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat := 1024) : Except Failure (Certificate profile registry params q) := do
  if fuel = 0 then throw exhausted
  let _ ← (RenderContract.inspectQuery q).mapError (fun _ =>
    unsupported "system_view_representation" "Query fields require an exact PostgreSQL representation")
  let hints ← classify q
  let c ← checkQuery profile (baseCatalog registry) params q fuel
  if h : linked hints.val c.output then return ⟨c.output, hints.val, hints.property, c.valid, h⟩
  else throw (unsupported "domain_descriptor" "Direct domain projection disagrees with its registered wire type")

end SQLean.SystemViewContract
