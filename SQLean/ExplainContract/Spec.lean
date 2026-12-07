import SQLean.NestedAggregateContract.Spec
import SQLean.WindowContract.Spec
import SQLean.SetReturningContract.Spec

/-! PostgreSQL 16 EXPLAIN over a query with an independent SELECT derivation.
The output descriptor belongs to EXPLAIN, independently of the child's columns. -/
namespace SQLean.ExplainContract
open Advanced SelectContract

def profileName := "sqlean-pg16-explain-v0.1"

inductive PlanType where
  | text | json | xml
  deriving Repr, BEq, DecidableEq

def PlanType.name : PlanType → String
  | .text => "text" | .json => "json" | .xml => "xml"

def PlanType.collation : PlanType → Option CollationId
  | .text => some .databaseDefault
  | .json | .xml => none

def resultType (opts : List ExplainOption) : PlanType :=
  match explainFormat opts with
  | .text | .yaml => .text
  | .json => .json
  | .xml => .xml

structure PlanColumn where
  name : Name
  type : PlanType
  nullable : Bool
  deriving Repr, BEq, DecidableEq

inductive Valid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) :
    Advanced.Statement → List PlanColumn → Prop where
  | query (options : OptionsValid opts)
      (child : SelectValid profile catalog params query inner) :
      Valid profile catalog params (.explain opts query) [⟨"QUERY PLAN", resultType opts, false⟩]
  | aggregate (options : OptionsValid opts)
      (child : AggregateContract.Certificate profile catalog params query) :
      Valid profile catalog params (.explain opts query) [⟨"QUERY PLAN", resultType opts, false⟩]
  | window (options : OptionsValid opts)
      (child : WindowContract.Certificate profile catalog params query) :
      Valid profile catalog params (.explain opts query) [⟨"QUERY PLAN", resultType opts, false⟩]
  | projectSet (options : OptionsValid opts)
      (child : SetReturningContract.Certificate profile catalog params query) :
      Valid profile catalog params (.explain opts query) [⟨"QUERY PLAN", resultType opts, false⟩]
  | correlated (options : OptionsValid opts)
      (child : CorrelatedContract.Certificate profile catalog params query) :
      Valid profile catalog params (.explain opts query) [⟨"QUERY PLAN", resultType opts, false⟩]
  | nestedAggregate (options : OptionsValid opts)
      (child : NestedAggregateContract.Certificate profile catalog params query) :
      Valid profile catalog params (.explain opts query) [⟨"QUERY PLAN", resultType opts, false⟩]

structure Certificate (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (statement : Advanced.Statement) where
  output : List PlanColumn
  valid : Valid profile catalog params statement output

end SQLean.ExplainContract
