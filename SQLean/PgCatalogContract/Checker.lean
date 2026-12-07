import SQLean.PgCatalogContract.Spec
import SQLean.SelectContract.Checker
import SQLean.RenderContract.Admissibility

namespace SQLean.PgCatalogContract
open Advanced SelectContract

def check (profile : Profile) (registry : Registry) (app : Catalog) (params : ParameterEnv)
    (q : Advanced.Query) (fuel : Nat) : Except Failure (Certificate profile registry app params q) := do
  if fuel == 0 then throw exhausted
  if let .error _ := RenderContract.inspectQuery q then
    throw (unsupported "catalog_representation" "The system catalog read requires representable identifiers and types")
  if h : compatible registry app = true then
    match SelectContract.checkQuery profile registry.catalog params q fuel with
    | .ok cert => return ⟨cert.output,h,cert.valid⟩
    | .error (.invalid diagnostic) =>
      throw (unsupported "catalog_read" ("System catalog analysis did not establish this query: " ++ diagnostic.message))
    | .error err => throw err
  else throw (unsupported "catalog_visibility" "Application and stock relation visibility declarations conflict")

end SQLean.PgCatalogContract
