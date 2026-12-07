import SQLean.MutationContract.Spec
import SQLean.NominalContract.Spec

/-! A catalog may contain enums on unrelated tables. The query or mutation
derivation below uses the full catalog, including every relation used for
lookup. Exact field and expression types are still required by each source and
expression rule. No table is removed to make name resolution succeed. -/
namespace SQLean.CatalogStatementContract
open Advanced SelectContract

def profileName := "sqlean-pg16-catalog-statement-v0.1"

def known (s : NominalContract.Snapshot) (t : DataType) : Bool :=
  (concreteType t).isSome || (NominalContract.resolve s t).isSome

def Declared (s : NominalContract.Snapshot) (catalog : Catalog) (params : SelectContract.ParameterEnv) : Prop :=
  NominalContract.WellFormed s ∧
    (∀ table ∈ catalog, table.schema ≠ some "pg_temp" ∧ ∀ c ∈ table.columns, known s c.type = true) ∧
    (∀ p ∈ params, known s p.type = true)

instance (s : NominalContract.Snapshot) (c : Catalog) (p : SelectContract.ParameterEnv) :
    Decidable (Declared s c p) := by unfold Declared; infer_instance

inductive Body (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) :
    Advanced.Statement → List OutputColumn → List Parameter → Prop where
  | query (proof : QueryValid profile catalog params [] q out uses) :
      Body profile catalog params (.query q) out uses
  | mutation (proof : MutationContract.BodyValid profile catalog params cmd out uses) :
      Body profile catalog params cmd out uses

structure Certificate (profile : Profile) (s : NominalContract.Snapshot) (catalog : Catalog)
    (params : SelectContract.ParameterEnv) (cmd : Advanced.Statement) where
  output : List OutputColumn
  uses : List Parameter
  catalogValid : WellFormedEnvironment catalog params
  declarations : Declared s catalog params
  collations : CollationEnvironment profile catalog
  analysis : Body profile catalog params cmd output uses
  parameterOrder : ParameterOrder uses

end SQLean.CatalogStatementContract
