import SQLean.CatalogStatementContract.Spec
import SQLean.MutationContract.Checker

namespace SQLean.CatalogStatementContract
open Advanced SelectContract

def applies (catalog : Catalog) (params : SelectContract.ParameterEnv) : Bool :=
  catalog.any (fun t => t.columns.any (fun c => (concreteType c.type).isNone)) ||
    params.any (fun p => (concreteType p.type).isNone)

def check (profile : Profile) (s : NominalContract.Snapshot) (catalog : Catalog)
    (params : SelectContract.ParameterEnv) (cmd : Advanced.Statement) (fuel : Nat := 1024) :
    Except Failure (Certificate profile s catalog params cmd) := do
  if fuel = 0 then throw exhausted
  if env : WellFormedEnvironment catalog params then
    if decl : Declared s catalog params then
      if coll : CollationEnvironment profile catalog then
        match h : cmd with
        | .query q =>
          let c ← checkTopLevelQuery fuel profile catalog params q
          if order : ParameterOrder c.uses then
            return ⟨c.output, c.uses, env, decl, coll, h.symm ▸ .query c.valid, order⟩
          else throw (invalid "parameter_notation" "Expected consistent parameter notation in source order")
        | _ =>
          let c ← MutationContract.analyzeIn fuel profile catalog params [] cmd
          if order : ParameterOrder c.uses then
            return ⟨c.output, c.uses, env, decl, coll, .mutation c.valid, order⟩
          else throw (invalid "parameter_notation" "Expected consistent parameter notation in source order")
      else throw (invalid "invalid_collation_environment" "Invalid catalog collation declarations")
    else throw (unsupported "catalog_declarations" "Every declared type must resolve to a supported scalar or registered nominal type")
  else throw (invalid "invalid_environment" "The catalog or parameter declarations are malformed")

end SQLean.CatalogStatementContract
