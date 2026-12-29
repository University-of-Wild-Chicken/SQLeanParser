import SQLean.SchemaJson
import SQLean.LateralContract.Refutation
import SQLean.RecordContract
import SQLean.PLpgSQL.LocalValue

/-! Query-local bindings with an explicit table snapshot. In particular,
missing routines and absent composite fields in the initial catalog are
not evidence about the caller's search path. -/
namespace SQLean.SuppliedScopes
open Advanced SelectContract

def profileName := "sqlean-pg16-supplied-scopes-v0.1"

def conditions := [
  "The supplied tables expose their PostgreSQL 16 columns and aliases. Built-in operators, casts, types and selected pg_catalog functions have their stock signatures and precedence.",
  "This checks parse analysis and result description. Access permissions, evaluation, planning and row values remain external."]

/-- An error depending on absence from PostgreSQL's initial routine,
type or table inventory must never escape into this judgment. In particular,
a missing attribute might still resolve by functional notation. -/
def lexical : LateralContract.Issue → Bool
  | .forbidden | .aliasWidth | .duplicateAlias | .localLimit | .emptyStar => true
  | _ => false

theorem lexical_no_absence (h : lexical error = true) :
    error ≠ .missingTable ∧ error ≠ .missingFunction ∧ error ≠ .missingField := by
  cases error <;> simp_all [lexical]

inductive Resolution (tables : Catalog) (q : Advanced.Query) : LateralContract.Result → Prop where
  | scoped (tree : LateralContract.ValidIn tables q cols) : Resolution tables q (.projected cols)
  | record (tree : RecordContract.Valid q (.projected cols)) : Resolution tables q (.projected cols)
  | rejected (localError : lexical issue = true) (proof : LateralContract.QueryError [] q issue) :
      Resolution tables q (.rejected issue)

inductive Statement (tables : Catalog) : Advanced.Statement → LateralContract.Result → Prop where
  | query (tree : Resolution tables q result) : Statement tables (.query q) result
  | explain (valid : ExplainContract.OptionsValid opts) (tree : Resolution tables q (.projected cols)) :
      Statement tables (.explain opts q) (.explained [⟨"QUERY PLAN",ExplainContract.resultType opts,false⟩])
  | explainError (valid : ExplainContract.OptionsValid opts) (tree : Resolution tables q (.rejected issue)) :
      Statement tables (.explain opts q) (.rejected issue)

structure Certificate (stmt : Advanced.Statement) where
  tables : Catalog
  environment : EnvironmentEvidence .basicV37 tables []
  result : LateralContract.Result
  proof : Statement tables stmt result

private def resolve? (tables : Catalog) (q : Advanced.Query) :
    Option {r // Resolution tables q r} := do
  if let some c := LateralContract.checkIn tables q then return ⟨_,.scoped c.property⟩
  -- Every input descriptor in this judgment is derived without any
  -- external relation. Only successful field or wildcard projections
  -- can be lifted. No creation or missing-name decision is reused.
  if let some ⟨.projected _,proof⟩ := RecordContract.check q then return ⟨_,.record proof⟩
  let .ok _ := RenderContract.inspectQuery q | none
  let issue ← LateralContract.queryError 128 [] q
  if localError : lexical issue.val then return ⟨_,.rejected localError issue.property⟩
  none

def analyze? (tables : Catalog) : (stmt : Advanced.Statement) → Option {r // Statement tables stmt r}
  | .query q => do
    let result ← resolve? tables q
    return ⟨_,.query result.property⟩
  | .explain opts q => do
    if valid : ExplainContract.OptionsValid opts then
      match ← resolve? tables q with
      | ⟨.projected _,p⟩ => return ⟨_,.explain valid p⟩
      | ⟨.rejected _,p⟩ => return ⟨_,.explainError valid p⟩
      | _ => none
    none
  | _ => none

def check? (schema : String) (stmt : Advanced.Statement) : Option (Certificate stmt) := do
  guard (PLpgSQL.LocalValue.tablesOnly schema)
  let tables ← (Advanced.decodeCatalogJson schema).toOption
  let .ok env := checkEnvironment .basicV37 tables [] | none
  let checked ← analyze? tables stmt
  return ⟨tables,env.down,checked.val,checked.property⟩

def applies (stmt : Advanced.Statement) (reason : String) : Bool :=
  ["composite_field","pg_scalar_operands","lateral_source","lateral_function_scope",
    "table_function_outer_scope","subquery_correlation"].contains reason ||
    (reason == "function_signature" && LateralContract.setSource stmt)

end SQLean.SuppliedScopes
