import SQLean.NestedAggregateContract.Spec
import SQLean.WindowContract.Spec
import SQLean.SetReturningContract.Spec

namespace SQLean.SelectContract.Descriptor
open Advanced

/-- A query embedded in a utility retains the child's exact output descriptor. -/
inductive Valid (p : Profile) (cat : Catalog) (params : ParameterEnv) (q : Advanced.Query) :
    List OutputColumn → Prop where
  | select (proof : SelectValid p cat params q out) : Valid p cat params q out
  | aggregate (c : AggregateContract.Certificate p cat params q) : Valid p cat params q c.output
  | nestedAggregate (c : NestedAggregateContract.Certificate p cat params q) : Valid p cat params q c.output
  | window (c : WindowContract.Certificate p cat params q) : Valid p cat params q c.output
  | projectSet (c : SetReturningContract.Certificate p cat params q) : Valid p cat params q c.output
  | correlated (c : CorrelatedContract.Certificate p cat params q) : Valid p cat params q c.output

structure Certificate (p : Profile) (cat : Catalog) (params : ParameterEnv) (q : Advanced.Query) where
  output : List OutputColumn
  valid : Valid p cat params q output

end SQLean.SelectContract.Descriptor
