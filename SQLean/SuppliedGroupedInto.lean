import SQLean.SelectIntoContract.Checker
import SQLean.SuppliedGroupExpressions

/-! Materialize a grouped query using the effective table namespace.
The destination rules consume the actual certified output fields and
recheck the resulting table environment. -/
namespace SQLean.SuppliedGroupedInto
open Advanced SelectContract SelectIntoContract

structure Certificate (tables : Catalog) (ns : TableNamespace.State)
    (s : ViewDefinitionContract.State) (target : SelectIntoTarget) (q : Advanced.Query) where
  snapshot : ViewDefinitionContract.legal ns s tables = true
  leftSelect : hasSelect q = true
  before : EnvironmentEvidence .basicV37 (ViewDefinitionContract.queryCatalog ns s tables) []
  fields : List OutputColumn
  source : SuppliedGroupExpressions.Valid (ViewDefinitionContract.queryCatalog ns s tables) q fields
  result : Created
  creation : create tables ns s target fields = .ok result
  after : TableNamespace.wellFormed result.after = true ∧ TableNamespace.compatible result.after result.tables = true
  environment : EnvironmentEvidence .basicV37 result.tables []

def check? (tables : Catalog) (ns : TableNamespace.State) (s : ViewDefinitionContract.State)
    (target : SelectIntoTarget) (q : Advanced.Query) : Option (Certificate tables ns s target q) := do
  let .ok _ := RenderContract.inspectQuery q | none
  if h : ViewDefinitionContract.legal ns s tables = true ∧ hasSelect q = true then
    let input := ViewDefinitionContract.queryCatalog ns s tables
    let env ← (checkEnvironment .basicV37 input []).toOption
    let proof ← SuppliedGroupExpressions.valid? input q
    match creation : create tables ns s target proof.val with
    | .ok r =>
      if post : TableNamespace.wellFormed r.after = true ∧ TableNamespace.compatible r.after r.tables = true then
        let output ← (checkEnvironment .basicV37 r.tables []).toOption
        return ⟨h.1,h.2,env.down,proof.val,proof.property,r,creation,post,output.down⟩
      none
    | .error _ => none
  none

end SQLean.SuppliedGroupedInto
