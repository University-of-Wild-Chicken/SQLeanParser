import SQLean.SelectContract.Descriptor.Spec
import SQLean.NestedAggregateContract.Checker
import SQLean.WindowContract.Checker
import SQLean.SetReturningContract.Checker

namespace SQLean.SelectContract.Descriptor
open Advanced

def check (p : Profile) (cat : Catalog) (params : ParameterEnv) (q : Advanced.Query) (fuel : Nat) :
    Except Failure (Certificate p cat params q) := do
  if fuel = 0 then throw exhausted
  if SetReturningContract.handles q then
    return ⟨_, .projectSet (← SetReturningContract.check fuel p cat params q)⟩
  if WindowContract.handles q then return ⟨_, .window (← WindowContract.check p cat params q fuel)⟩
  if AggregateContract.handles q then
    match AggregateContract.check p cat params q fuel with
    | .ok c => return ⟨_, .aggregate c⟩
    | .error e =>
      if let .ok c := NestedAggregateContract.check p cat params q fuel then return ⟨_, .nestedAggregate c⟩
      throw e
  match checkQuery p cat params q fuel with
  | .ok c => return ⟨_,.select c.valid⟩
  | .error (.unsupported d) =>
    if CorrelatedContract.handles q && d.code == "subquery_correlation" then
      return ⟨_,.correlated (← CorrelatedContract.check p cat params q fuel)⟩
    throw (.unsupported d)
  | .error e => throw e

end SQLean.SelectContract.Descriptor
