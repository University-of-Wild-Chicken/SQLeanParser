import SQLean.InitialCatalog.StandaloneUtility
import SQLean.InitialCatalog.ScalarBoundaries
import SQLean.InitialCatalog.CallResolution
import SQLean.InitialCatalog.CallContexts
import SQLean.InitialCatalog.CheckedCalls
import SQLean.InitialCatalog.CollatedSelect
import SQLean.InitialCatalog.CatalogSelect
import SQLean.InitialCatalog.QueryScopes

/-!
Conditional Parse and Describe of a deferred query in an empty user table
inventory. The table argument alone entails none of the namespace, cast,
collation or operator facts below. Retain a proof for the selected rule
and require its premises separately. In particular a missing signature
is never inferred from failure of a partial overload search.
-/
namespace SQLean.InitialCatalog.StandaloneCalls
open Advanced SelectContract
open Lean (Json toJson)

inductive Verdict where
  | failure (code detail : String)
  | projection (output : List OutputColumn) (parameters : List ScalarType := [])
  | composite (label relation : Name)

/-- A catalog whole row is a named composite, not anonymous record. -/
inductive Evidence (q : Advanced.Query) where
  | scalar (c : ScalarBoundaries.Certificate q)
  | absent (e : QueryLookup.Error) (first : QueryLookup.refute? q = some e)
  | child (c : QueryChild.Rejection (.query q))
  | collation (c : CollatedSelect.Decision q)
  | systemError (c : SystemRelations.Rejection q)
  | system (c : SystemRelations.Certificate q)
  | descriptor (c : SystemRelations.StockCertificate q)
  | operator (c : Definitions.Decision (ScalarOperators.evaluate q))
  | application (c : CheckedCalls.Certificate q)
  | overload (c : CallResolution.Certificate q)
  | context (c : CallContexts.Certificate q)
  | whole (row : CatalogSelect.Composite)
      (found : (CatalogSelect.composite? q).map Subtype.val = some row)
  | catalog (c : CatalogSelect.Certificate q)
  | scope (d : QueryScopes.Decision) (checked : QueryScopes.evaluate q = some d)

def scopeGap (q : Advanced.Query) (reason : String) :=
  ["aggregate","aggregate_item","aggregate_order_binding","aggregate_query","composite_field",
    "distinct_composite","distinct_on","group_by","group_key","group_key_binding",
    "group_key_comparison","having","lateral_source","record_comparison","row_sublink",
    "scalar_subquery_collation","set_returning_select","subquery","subquery_correlation",
    "system_view_snapshot","table_function_descriptor","table_function_outer_scope",
    "ungrouped_column","unnest_signature","window.declarations","window_query"].contains reason ||
  (reason == "function_signature" && !q.ctes.isEmpty)

def callGap (reason : String) :=
  ["function_signature","pg_scalar_operands","named_function_signature","array_element_operator",
    "geometric_input"].contains reason

def relevant (q : Advanced.Query) (reason : String) :=
  scopeGap q reason || callGap reason ||
  ["literal_input","unknown_string_context","cast_type","collation_environment","collation_database",
    "type_catalog_missing","type_modifier_catalog","interval_precision","aggregate_signature",
    "generate_series_overload","operator_signature","sort_operator","jsonb_subscript",
    "subscript_dimensions","backend_void_call","backend_arguments","system_catalog_snapshot"].contains reason

/-- A complete earlier failure takes precedence over a later application.
Catalog and scope resolution remain restricted to their own open obligations. -/
private def derive (q : Advanced.Query) (reason : String) : Option (Evidence q) := do
  if let some c := ScalarBoundaries.check? q then return .scalar c
  if ["type_catalog_missing","pg_scalar_operands","function_signature"].contains reason then
    match first : QueryLookup.refute? q with
    | some e => return .absent e first
    | none => pure ()
    if let some c := QueryChild.refute? (.query q) then return .child c
  if reason == "collation_environment" then
    if let some c := CollatedSelect.decide? q then return .collation c
  if ["type_catalog_missing","collation_environment","system_catalog_snapshot"].contains reason then
    if let some c := SystemRelations.reject? q then return .systemError c
    if let some c := SystemRelations.certify? q then return .system c
    if let some c := SystemRelations.stockCheck? q then return .descriptor c
  if let some c := Definitions.decide? (ScalarOperators.evaluate q) then return .operator c
  if let some c := CheckedCalls.check? q then return .application c
  if let some c := CallResolution.check? q then return .overload c
  if callGap reason then
    if let some c := CallContexts.check? q then return .context c
  if reason == "system_catalog_snapshot" ||
      ((callGap reason || reason == "lateral_source") && CatalogSelect.supplemental q) then
    match h : (CatalogSelect.composite? q).map Subtype.val with
    | some row => return .whole row h
    | none => pure ()
    if let some c := CatalogSelect.check? q then return .catalog c
  guard (scopeGap q reason)
  let ⟨d,checked⟩ ← QueryScopes.check? q
  return .scope d checked

structure Certificate (source reason : String) (q : Advanced.Query) where
  compact : StandaloneUtility.accepts source = true
  deferred : relevant q reason = true
  proof : Evidence q
  selected : derive q reason = some proof

def check? (source reason : String) (q : Advanced.Query) : Option (Certificate source reason q) := do
  if deferred : relevant q reason then
    if compact : StandaloneUtility.accepts source then
      match h : derive q reason with
      | some e => return ⟨compact,deferred,e,h⟩
      | none => none
  none

private def columns (detail : String → String) : Except String (List OutputColumn) → Verdict
  | .error code => .failure code (detail code)
  | .ok out => .projection out

variable {source reason : String} {q : Advanced.Query}

def Certificate.result (c : Certificate source reason q) : Verdict :=
  match c.proof with
  | .scalar w => match w.decision.result with
    | .projection cols params => .projection cols params
    | .failure code detail => .failure code detail
  | .absent e _ => .failure e.code e.detail
  | .child w => .failure w.error.code w.error.detail
  | .collation w => match w.result with
    | .error n => .failure "42704" s!"No visible collation '{n}' for UTF8"
    | .ok out => .projection out
  | .systemError w => .failure w.issue.1 w.issue.2
  | .system w => .projection w.output
  | .descriptor w => .projection w.output
  | .operator (.accept out _) => .projection out
  | .operator (.reject code _) => .failure code "Stock scalar input, cast or operator resolution failed"
  | .application w => match w.result with
    | .error e => .failure e.code e.detail
    | .ok out => .projection out
  | .overload w => match w.result with
    | .error e => .failure e.state e.phase.detail
    | .ok out => .projection out
  | .context w => columns (fun _ => "Stock function, operator or argument analysis failed") w.result
  | .whole row _ => .composite row.label row.relation.name
  | .catalog w => columns CatalogSelect.failureDetail w.result
  | .scope d _ => columns QueryScopes.failureDetail d

/-- Distinct spellings of the empty inventory or additional evidence
for the same obligation cannot change the descriptor or first error. -/
theorem Certificate.unique {other : String}
    (a : Certificate source reason q) (b : Certificate other reason q) :
    a.result = b.result := by
  have same := Option.some.inj (a.selected.symm.trans b.selected)
  unfold Certificate.result
  rw [same]

theorem Certificate.noProjection {other code detail cols params}
    (a : Certificate source reason q) (b : Certificate other reason q)
    (failure : a.result = .failure code detail) :
    b.result ≠ .projection cols params := by
  rw [← a.unique b,failure]
  nofun

private def Evidence.profile : Evidence q → String
  | .scalar _ => ScalarBoundaries.profileName
  | .absent .. | .child _ | .application _ => InitialCatalog.profileName
  | .collation _ => CollatedSelect.profileName
  | .systemError _ | .system _ | .descriptor _ => SystemRelations.profileName
  | .operator _ => ScalarOperators.profileName
  | .overload _ => CallResolution.profileName
  | .context _ => CallContexts.profileName
  | .whole .. | .catalog _ => CatalogSelect.profileName
  | .scope .. => QueryScopes.profileName

def Certificate.conditions (c : Certificate source reason q) : List String :=
  ["Independent PostgreSQL 16.15 Parse and Describe in database postgres as bootstrap role sqlean_test. UTF8, default settings and search path, stock catalogs and plpgsql, empty public schema and no session objects or supplied parameter OIDs. Execution, function effects and row contents remain external."] ++
  match c.proof with
  | .scalar w => ScalarBoundaries.conditions w.decision
  | .collation _ => CollatedSelect.conditions
  | .operator _ => ScalarOperators.conditions
  | .overload _ => CallResolution.conditions
  | .context _ => CallContexts.conditions
  | .scope .. => QueryScopes.conditions
  | .systemError _ | .system _ | .descriptor _ | .whole .. | .catalog _ => CatalogSelect.conditions
  | .absent .. | .child _ | .application _ => []

def Certificate.rule (c : Certificate source reason q) : String :=
  match c.proof with
  | .scalar w => w.decision.rule
  | .absent .. => "name-lookup"
  | .child _ => "child-lookup"
  | .collation _ => "collation"
  | .systemError _ => "system-lookup"
  | .system _ | .descriptor _ => "system-projection"
  | .operator _ => "operator"
  | .application _ => "application"
  | .overload _ => "overload"
  | .context _ => "call-context"
  | .whole .. => "catalog-composite"
  | .catalog _ => "catalog-projection"
  | .scope .. => "query-scope"

def Certificate.json (c : Certificate source reason q) : Json :=
  let state := match c.result with
    | .failure code _ => some code
    | _ => none
  Json.mkObj [("profile",toJson c.proof.profile),("rule",toJson c.rule),("sqlstate",toJson state)]

end SQLean.InitialCatalog.StandaloneCalls
