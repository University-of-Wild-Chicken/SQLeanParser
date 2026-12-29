import SQLean.InitialCatalog.CallResolution
import SQLean.InitialCatalog.DescribedLiterals
import SQLean.InitialCatalog.ScalarCalls
import SQLean.PgCatalogContract.Checker
import SQLean.RecordContract
import SQLean.SelectContract.SearchObject

/-!
A table list alone does not identify the stock routines, types or namespaces.
These derivations make the additional bootstrap premises explicit. In
particular, preserve the record and system catalog derivations that establish
the output columns instead of inferring types from the rendered SQL.
-/
namespace SQLean.InitialCatalog.ContextQueries
open Advanced SelectContract

def profileName := "sqlean-pg16-query-context-v0.1"

inductive Result where
  | reject (rule state : String)
  | cstring (label : Name)
  | projection (cols : List OutputColumn)

def Result.rule : Result → String
  | .reject name _ => name
  | .cstring _ => "record-output"
  | .projection _ => "catalog-descriptor"

def Result.code : Result → Option String
  | .reject _ state => some state
  | _ => none

def registry : PgCatalogContract.Registry := ⟨PgCatalogContract.relations⟩

/-- A qualified call in the vacant public namespace cannot bind. First
transform its argument with the same date-range and input checks as a CTAS
projection. In particular an ill-formed date must not be hidden by 42883. -/
def dateArgument (q : Advanced.Query) : Option Name := do
  let .select s := q.body | none
  guard (q == {body := .select {items := s.items}})
  let [.expression (.call ["public",n] [arg]) label] := s.items | none
  guard (TableNamespace.idOK n && label.all TableNamespace.idOK)
  let attr ← DescribedLiterals.item (.expression arg none)
  guard (attr.typeOid == 3912)
  return n

inductive Valid (q : Advanced.Query) : Result → Prop where
  | recordOutput (proof : RecordContract.StatementValid (.query q) (.cstring n)) :
      Valid q (.cstring n)
  | recordFailure (proof : RecordContract.StatementValid (.query q) (.rejected code)) :
      Valid q (.reject "record-analysis" code)
  | catalog (localName : QueryLookup.databaseRange q = some (.ok localQuery))
      (proof : PgCatalogContract.Certificate .basicV37 registry [] [] localQuery) :
      Valid q (.projection proof.output)
  | database (lookup : QueryLookup.databaseRange q = some (.error e)) :
      Valid q (.reject "database-lookup" e.code)
  | search (proof : SearchObject.Missing q dictionary value) :
      Valid q (.reject "search-object" "42704")
  | scalar (proof : ScalarCalls.Proof q) (bad : proof.decision = .error state) :
      Valid q (.reject "scalar-call" state)
  | signature (proof : CallResolution.Certificate q) (bad : proof.result = .error issue) :
      Valid q (.reject "call-resolution" issue.state)
  | missingPublic (lookup : dateArgument q = some n) :
      Valid q (.reject "public-call" "42883")

abbrev Certificate (q : Advanced.Query) := {r // Valid q r}

private def record? (q : Advanced.Query) : Option (Certificate q) := do
  let stmt := Advanced.Statement.query q
  let v ← RecordContract.statement? stmt <|> RecordContract.closedStatement? stmt
  match v with
  | ⟨.cstring n,h⟩ => return ⟨.cstring n,.recordOutput h⟩
  | ⟨.rejected code,h⟩ => return ⟨.reject "record-analysis" code,.recordFailure h⟩
  | _ => none

private def resolve? (q : Advanced.Query) : Option (Certificate q) := do
  let c ← CallResolution.check? q
  match h : c.result with
  | .error e => return ⟨.reject "call-resolution" e.state,.signature c h⟩
  | .ok _ => none

def check? (reason : String) (q : Advanced.Query) : Option (Certificate q) := do
  match reason with
  | "function_signature" => record? q <|> resolve? q
  | "composite_field" | "pg_scalar_operands" | "row_sublink" | "jsonpath_input" => record? q
  | "generate_series_overload" => resolve? q
  | "literal_input" =>
    let ⟨_,h⟩ ← (dateArgument q).attach
    return ⟨.reject "public-call" "42883",.missingPublic h⟩
  | "table_function_descriptor" =>
    let ⟨_,_,h⟩ ← SearchObject.refute? q
    return ⟨.reject "search-object" "42704",.search h⟩
  | "unnest_argument" =>
    let c ← ScalarCalls.check? q
    match h : c.decision with
    | .error state => return ⟨.reject "scalar-call" state,.scalar c h⟩
    | .ok _ => none
  | "system_catalog_snapshot" =>
    match ← QueryLookup.databaseRange? q with
    | ⟨.error e,h⟩ => return ⟨.reject "database-lookup" e.code,.database h⟩
    | ⟨.ok localQuery,h⟩ =>
      let c ← (PgCatalogContract.check .basicV37 registry [] [] localQuery 1024).toOption
      return ⟨.projection c.output,.catalog h c⟩
  | _ => none

theorem catalog_output {q cols} (h : Valid q (.projection cols)) :
    ∃ localQuery, QueryLookup.databaseRange q = some (.ok localQuery) ∧
      SelectValid .basicV37 registry.catalog [] localQuery cols := by
  cases h with
  | catalog localName cert => exact ⟨_,localName,cert.valid⟩

theorem record_output {q label} (h : Valid q (.cstring label)) :
    RecordContract.Valid q (.cstring label) := by
  cases h with
  | recordOutput proof => cases proof with
    | cstring tree => exact tree

def conditions (r : Result) : List String :=
  ["The database is postgres with the stock PostgreSQL 16.15 catalogs, default search path, empty public and temporary namespaces, and no additional functions, casts or operators."] ++
  match r.rule with
  | "call-resolution" | "scalar-call" => CallResolution.conditions
  | "search-object" => ["Only the initial text search configurations and dictionaries are visible."]
  | "catalog-descriptor" => ["The relation descriptor is fixed. Execution, privileges and row contents are external."]
  | "public-call" => ["Date range input uses the built-in date type and ISO dates."]
  | _ => []

end SQLean.InitialCatalog.ContextQueries
