import SQLean.InitialCatalog.Types
import SQLean.InitialCatalog.Relations
import SQLean.InitialCatalog.Routines
import SQLean.InitialCatalog.Settings
import SQLean.RoutineContract.SQLDefinition

/-! Negative header and first-expression lookups for SQL bodies against a fresh cluster. Explicit
schemas and routine snapshots use the caller's type and namespace evidence.
A failed lookup here establishes no fact about body execution. -/
namespace SQLean.RoutineContract.InitialCatalog
open Advanced SelectContract

private def missingNamespace (ns : Name) : Bool :=
  exactIdentifier ns && !["pg_catalog", "public", "information_schema", "pg_toast", "pg_temp"].contains ns &&
    !ns.startsWith "pg_temp_" && !ns.startsWith "pg_toast_temp_"

private def absentSchema (ns : Name) : Diagnostic :=
  ⟨"postgresql.3F000", "Schema '" ++ ns ++ "' is absent from the initial catalog"⟩

/-- Return the first definite lookup failure in declaration order. A type we
cannot resolve or whose modifier is outside the rule blocks subsequent
negative conclusions. An array lookup must first find the element type. -/
private def firstMissing : List DataType → Option Diagnostic
  | [] => none
  | t :: ts => do
    guard t.modifiers.isEmpty
    if let .named ns name := t.name.scalarBase then
      guard (exactIdentifier name)
      if ns.any missingNamespace then return absentSchema (ns.getD "")
      let present ← SQLean.InitialCatalog.hasType? ns name
      unless present do
        return ⟨"postgresql.42704", "Type '" ++ name ++ "' is absent from the initial catalog"⟩
    guard (signatureType t)
    firstMissing ts

/-- Rule out a SQL call only when neither an overload nor a type coercion
can have this spelling on the initial search path. -/
private def missingCall (n : Name) : Bool :=
  exactIdentifier n && !SQLean.InitialCatalog.routineNames.contains n &&
    !SQLean.InitialCatalog.catalogNames.contains n

private def simpleName (s : String) : Bool :=
  exactIdentifier s && s.toList.head?.any (fun c => c.isLower || c == '_') &&
  s.toList.all (fun c => c.isLower || c.isDigit || c == '_')

/-- A single SET clause on a quoted SQL function. The catalog installs
proconfig for the validator after checking the declaration, but before
analyzing the quoted body. These inventories use the bootstrap identity
and stock text search configurations of the initial settings profile. -/
private def settingFailure? (r : Routine) : Option Diagnostic := do
  guard (r.defaults.isEmpty && r.schema.all (· == "public") && (r.body matches .quoted _) &&
    (r.result matches .scalar _) && r.arguments.all (·.mode == .input))
  let [.config (.set key (some value))] := r.properties.filter (fun p => p matches .config _) | none
  let plain := {r with properties := r.properties.filter (fun p => !(p matches .config _))}
  guard (headerSupported plain)
  match key.toLower with
  | "transaction_read_only" =>
    guard (["true","false","on","off","1","0","yes","no"].contains value.toLower)
    return ⟨"postgresql.0A000", "Cannot change transaction_read_only in the validator's local setting scope"⟩
  | "role" =>
    guard (simpleName value && value != "none" && !SQLean.InitialCatalog.roleNames.contains value)
    return ⟨"postgresql.22023", "The requested role does not exist in the initial catalog"⟩
  | "default_text_search_config" =>
    guard (simpleName value && !SQLean.InitialCatalog.textSearch.contains value)
    return ⟨"postgresql.22023", "The requested text search configuration does not exist in the initial catalog"⟩
  | _ => none

/-- A chosen namespace is resolved before argument types. To proceed from
that header to the first default or body expression, require a supported
signature and an unambiguous first lookup in PostgreSQL's analysis order. -/
def refute? (r : Routine) (reason : String := "routine_signature") : Option Diagnostic := do
  guard (!(r.body matches .plpgsql _) && r.typeColumns.isEmpty &&
    r.writtenTypes.isEmpty && !hasPolySignature r &&
    exactIdentifier r.name && (inputArgs r).length ≤ 100 &&
    (allArgs r).all (fun a => a.name.all exactIdentifier && a.mode != .variadic) &&
    signatureNamesValid r)
  if reason == "routine_property" then return ← settingFailure? r
  guard ((functionBehavior r).isOk && defaultOrder r)
  if let some ns := r.schema then
    if missingNamespace ns then return absentSchema ns
    guard (ns == "public")
  if reason == "routine_signature" then
    guard r.defaults.isEmpty
    let result := match r.result with
      | .setOf t | .scalar t => [t]
      | _ => []
    return ← firstMissing ((allArgs r).map (·.type) ++ result)
  guard (headerSupported r)
  if ["function_signature","call_environment","table_function_descriptor"].contains reason &&
      SQLDefinition.absentFirstCallWith missingCall r then
    return ⟨"postgresql.42883", "No visible routine or type matches the first call"⟩
  if reason == "function_signature" then
    let n ← SQLDefinition.firstNextvalInput? r
    guard (!SQLean.InitialCatalog.relationNames.contains n)
    return ⟨"postgresql.42P01", "Unresolved relation name in a regclass input"⟩
  if reason == "routine.default_operand" then
    let (ns,name) ← SQLDefinition.firstDefaultCast? r
    guard (exactIdentifier name && SQLean.InitialCatalog.hasType? ns name == some false)
    return ⟨"postgresql.42704", "Unknown cast target in the first default"⟩
  guard (reason == "routine_return" && r.defaults.isEmpty && SQLDefinition.incompatibleResult r)
  return ⟨"postgresql.42P13", "The final expression cannot supply the declared result"⟩

end SQLean.RoutineContract.InitialCatalog
