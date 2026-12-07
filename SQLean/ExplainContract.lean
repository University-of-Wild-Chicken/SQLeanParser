import SQLean.ExplainContract.Spec
import SQLean.SelectContract.Descriptor.Checker

namespace SQLean.ExplainContract
open Advanced SelectContract

private theorem ofDescriptor {p cat ps q out opts} (opt : OptionsValid opts) (child : Descriptor.Valid p cat ps q out) :
    Valid p cat ps (.explain opts q) [⟨"QUERY PLAN",resultType opts,false⟩] := by
  cases child with
  | select c => exact .query opt c
  | aggregate c => exact .aggregate opt c
  | nestedAggregate c => exact .nestedAggregate opt c
  | window c => exact .window opt c
  | projectSet c => exact .projectSet opt c
  | correlated c => exact .correlated opt c

def check (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (opts : List ExplainOption) (query : Advanced.Query) (fuel : Nat := 1024) :
    Except Failure (Certificate profile catalog params (.explain opts query)) := do
  if fuel = 0 then throw exhausted
  if let some code := explainOptionError opts then throw (invalid ("postgresql." ++ code) "Invalid EXPLAIN option or argument")
  if options : OptionsValid opts then
    let child ← Descriptor.check profile catalog params query fuel
    return ⟨_,ofDescriptor options child.valid⟩
  else throw (invalid "explain_options" "TIMING and WAL require ANALYZE; GENERIC_PLAN and ANALYZE cannot both be enabled")

end SQLean.ExplainContract
