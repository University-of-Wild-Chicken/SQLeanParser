import SQLean.SelectContract.WindowSources
import SQLean.InitialCatalog.QueryRegistration
import SQLean.InitialCatalog.SystemRelations
import SQLean.BoundaryContract
import SQLean.RecordContract

/-! Conditional resolution for SELECT expressions, the read part of a utility
or a leading WITH query. A supplied table list is not a routine, cast or
operator inventory. Restrict the projection and expose all additional
conditions, including those needed for result descriptions. -/
namespace SQLean.SelectContract.ExpressionResolution
open Advanced InitialCatalog
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 UTF8 as the bootstrap superuser with stock pg_catalog before empty public, including stock types, routines, operators, casts, collations and relation descriptors. No additional extensions, temporary objects, shadowing, hooks or concurrent catalog changes.",
  "A destination view or prepared statement name is free. Each input is analyzed independently. A registered descriptor or a result type makes no claim about runtime values, effects, function execution or termination."]

structure Report where
  issue : Option Diagnostic
  output : List OutputColumn
  unchanged : Bool
  json : Json
  conditions : List String := []

private def fields (rule : String) (state : Option String) (additional : List (String × Json)) :=
  Json.mkObj ([("rule",toJson rule),("sqlstate",toJson state)] ++ additional)

private def failure (rule state detail : String) (extra : List (String × Json) := []) : Report :=
  ⟨some ⟨"postgresql." ++ state,detail⟩,[],true,fields rule state extra,[]⟩

private def projection (rule : String) (cols : List OutputColumn) (scope : List String := []) : Report :=
  ⟨none,cols,true,fields rule none [],scope⟩

private def registration (rule : String) (r : QueryRegistration.Registration) : Report :=
  ⟨none,[],false,fields rule none [("registration",toJson r)],QueryRegistration.conditions⟩

/-- The error must be reached in transformation order. The child checker
also covers explicit parameter declarations, which precede the query. -/
inductive First : Advanced.Statement → QueryLookup.Error → Type where
  | query (checked : QueryLookup.refute? q = some e) : First (.query q) e
  | target (proof : Recursive.Refuted s "42P01") (shape : Recursive.prerequisite? s = some (child,n)) :
      First s (.noRelation n)
  | child (proof : QueryChild.Rejection s) : First s proof.error
  | call (proof : CheckedCalls.Certificate q) (checked : proof.result = .error e) : First (.query q) e
  | input (proof : LookupInputs.Decision s) (checked : proof.result = .error e) : First s e
  | operand (proof : BoundaryContract.Decision q (.rejected (.noRoutine n))) :
      First (.query q) (.noRoutine n)

structure Refutation (schema : String) (stmt : Advanced.Statement) (err : QueryLookup.Error) where
  first : First stmt err
  absent : WindowSources.Missing schema err

/-- In particular, lack of a routine is insufficient if function notation
could still resolve a type. The initial transformation also handles the
field projection alternative for row constructors. -/
theorem Refutation.noCandidate (c : Refutation schema stmt (.noRoutine n))
    (routines types : List Name) (rs : ∀ x ∈ routines, x ∈ routineNames)
    (ts : ∀ x ∈ types, x ∈ catalogNames) : ¬ (n ∈ routines ∨ n ∈ types) := by
  cases c.absent with
  | routine absent noCast =>
    exact fun h => h.elim (fun r => absent (rs _ r)) (fun t => noCast (ts _ t))

private def Refutation.report {err} (proof : Refutation schema stmt err) : Report :=
  let (kind,n) := match proof.absent with
    | .relation (n := n) _ => ("relation",n)
    | .routine (n := n) .. => ("routine-or-type",n)
    | .typeName (n := n) _ => ("type",n)
    | .schema (n := n) _ => ("schema",n)
  failure kind err.code err.detail [("name",toJson n)]

private def refuse (src : String) {err} (first : First s err) : Option Report := do
  -- A stock operator can exist but have no candidate for these operand
  -- types. No absence claim about the symbol itself follows in that case.
  if let .noOperator op := err then
    return failure "operator" err.code err.detail [("symbol",toJson op)]
  let absent ← WindowSources.missing? src err
  return (Refutation.mk first absent).report

private def record? (s : Advanced.Statement) : Option Report := do
  let proof ← RecordContract.statement? s <|> RecordContract.closedStatement? s
  match proof.val with
  | .rejected state => return failure "record" state "No applicable field, cast or operator for this row"
  | .projected cols => return projection "record" cols
  | .view target cols =>
    let row ← cols.mapM fun c => do
      guard (c.type.base == .int32 && c.collation.isNone)
      return QueryRegistration.Column.mk c.name "integer" none
    return registration "record-view" ⟨target.name,"view",[],row⟩
  | _ => none

private def query? (src : String) (q : Advanced.Query) : Option Report := do
  if let some proof := Recursive.check? q then return projection "recursive" proof.val
  if let some proof := TableCalls.decide? q then
    match proof.val with
    | .ok cols => return projection "table-call" cols
    | .error code => return failure "table-call" code "Invalid table function invocation or descriptor"
  if let some proof := LateralContract.statement? (.query q) then
    match proof.val with
    | .projected cols => return projection "lateral" cols
    | .rejected issue => return failure "lateral" issue.sqlstate issue.detail
    | _ => none
  if let some (code,detail) := SystemRelations.refute? q then
    return failure "catalog-operand" code detail
  if let some cert := CheckedCalls.check? q then
    match err : cert.result with
    | .error _ => return ← refuse src (.call cert err)
    | .ok cols => return projection "checked-call" cols
  if let some proof := Xml.decide? q then
    match proof.result with
    | .ok cols => return projection "xml" cols Xml.conditions
    | .error state => return {failure "xml" state "Invalid XML content" with conditions := Xml.conditions}
  let proof ← BoundaryContract.check q
  match result : proof.val with
  | .projected cols => return projection "context" cols
  | .rejected (.noRoutine _) =>
    refuse src (.operand (result ▸ proof.property))
  | .rejected issue => return failure "context" issue.sqlstate issue.detail

private def resolve (src : String) (s : Advanced.Statement) : Option Report := do
  -- Analyze the recursive producer before opening a DELETE target.
  -- A missing name on its own cannot skip the prerequisite query.
  if let .withStatement ⟨true,[_],.delete _⟩ := s then
    match h : Recursive.prerequisite? s with
    | some (child,n) =>
      let checked ← (checkQuery .basicV37 [] [] child).toOption
      match missing : QueryLookup.relation none n with
      | some (.noRelation _) => return ← refuse src (.target (.lookup h checked.valid missing) h)
      | _ => none
    | _ => none
  if let some child := QueryChild.refute? s then return ← refuse src (.child child)
  if let .query q := s then
    match h : QueryLookup.refute? q with
    | some _ => return ← refuse src (.query h)
    | none => pure ()
  if let some cert := QueryRegistration.check s then return registration "registration" cert.val
  if let some (code,detail) := SystemRelations.viewFailure? s then return failure "view" code detail
  if let some cert := Recursive.refute? s then
    return failure "recursive" cert.val "Illegal dependency or aggregate in the recursive query"
  if let some cert := LookupInputs.decide? s then
    match h : cert.result with
    | .error _ => return ← refuse src (.input cert h)
    | .ok cols => return projection "lookup-inputs" cols LookupInputs.conditions
  if let some row := record? s then return row
  let .query q := s | none
  query? src q

private def applies (s : Advanced.Statement) (reason : String) : Bool :=
  match s with
  | .query _ => ["function_signature","cast_type","type_catalog_missing","geometric_input",
      "unknown_string_context","aggregate_query","aggregate","aggregate_item","composite_field",
      "set_returning_select","recursive_body_with","subquery","lateral_source","xmltable_input",
      "literal_input"].contains reason
  | .view _ => ["function_signature","cast_type","aggregate","composite_field",
      "collation_environment","subquery_correlation"].contains reason
  | .prepared (.prepare _) => ["function_signature","cast_type","prepare_type","group_by"].contains reason
  | .withStatement ⟨true,[_],.delete _⟩ => reason == "with_recursive_dependency"
  | .withStatement _ => reason == "function_signature"
  | _ => false

structure Certificate (src : String) (reason : String) (s : Advanced.Statement) where
  compact : IndexContract.Lookup.compact src = true
  empty : Advanced.decodeCatalogJson src = .ok []
  deferred : applies s reason = true
  result : Report
  derivation : resolve src s = some result

theorem Certificate.unique (a b : Certificate src reason s) : a.result = b.result :=
  Option.some.inj (a.derivation.symm.trans b.derivation)

def check? (src reason : String) (s : Advanced.Statement) : Option (Certificate src reason s) := do
  if ok : applies s reason then
    if compact : IndexContract.Lookup.compact src then
      match empty : Advanced.decodeCatalogJson src with
      | .ok [] =>
        match h : resolve src s with
        | some result => return ⟨compact,empty,ok,result,h⟩
        | none => none
      | _ => none
    else none
  else none

end SQLean.SelectContract.ExpressionResolution
