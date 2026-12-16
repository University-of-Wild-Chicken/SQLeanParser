import SQLean.DefinitionPrerequisites
import SQLean.TypeDefinitionContract.Json
import SQLean.DDLContract.SchemaCreate
import SQLean.SchemaJson

namespace SQLean.DefinitionPrerequisites
open Advanced
open Lean (Json toJson)

def relevant : Advanced.Statement → Bool
  | .callableDefinition _ | .baseType _ => true
  | _ => false

def prerequisites := [
  "PostgreSQL 16.15 utility checks in a stable session without intervening catalog changes, hooks or event triggers.",
  "When supplied, the type-definition inventory covers the target schemas, effective CREATE and USAGE, current search path and closed type names. The relation inventory closes type names in listed namespaces only."]

def Reason.message : Reason → String
  | .database => "Cross-database definition references are unavailable"
  | .permission => "The actor lacks the required schema privilege or base-type creation authority"
  | .namespace => "The target schema is absent or no creation schema is selected"
  | .absent => "No matching type is visible"
  | .attribute => "Unrecognized or immutable ALTER TYPE attribute"
  | .required => "A mandatory operator implementation or aggregate transition attribute is missing"
  | .collision => "The requested type name is already occupied"
  | .noShell => "A base type definition needs a pre-existing shell"
  | .io => "A base type definition requires input and output functions"

def Defect.code : Defect → String
  | .implementation => "callable_definition.implementation"
  | .stateType => "callable_definition.state_type"
  | .transition => "callable_definition.transition"
  | .setting => "base_type.attribute"
  | .io => "base_type.io"

def Defect.message : Defect → String
  | .implementation => "No operator implementation is specified. The first SQLSTATE depends on namespace resolution."
  | .stateType => "No aggregate state type is specified. The first SQLSTATE depends on namespace resolution."
  | .transition => "No aggregate transition function is specified. The first SQLSTATE depends on namespace resolution."
  | .setting => "The first ALTER TYPE attribute cannot be set. Type lookup can fail before attribute checking."
  | .io => "No input or output functions are specified. Authority and shell lookup can fail first."

private def phase (predicate : String) (failure : Reason) : Json :=
  Json.mkObj [("predicate",toJson predicate),("sqlstate",toJson failure.state)]

/-- These are the inputs to select a diagnostic. In the universal case
they are unnecessary for the proof that no successor exists. -/
private def resolution (path : List Name) (problem : Option Defect) : Json :=
  let qualified := path.length == 3
  let db := if qualified then [phase "foreign-database" .database] else []
  let steps := match problem with
    | some .setting => db ++ [phase "missing-explicit-schema" .namespace,
        phase "schema-usage-denied" .permission,phase "missing-or-shell-type" .absent,
        phase "invalid-type-attribute" .attribute]
    | some .io => [phase "base-type-superuser-required" .permission] ++ db ++
        [phase "missing-creation-schema" .namespace,phase "type-name-conflict-or-missing-shell" .noShell,
          phase "missing-io-functions" .io]
    | some _ => db ++ [phase "missing-creation-schema" .namespace,phase "schema-create-denied" .permission,
        phase "missing-required-attribute" .required]
    | none => [phase "base-type-superuser-required" .permission] ++ db ++
        [phase "missing-creation-schema" .namespace,phase "type-name-conflict-or-missing-shell" .noShell]
  let inputs := [Json.mkObj [("field",toJson "typeDefinitionState"),
        ("type",toJson "TypeDefinitionContract.State")]] ++
    if qualified then [Json.mkObj [("field",toJson "currentDatabase"),("type",toJson "string")]] else []
  Json.mkObj [("kind",toJson "definition-prerequisites"),("stage",toJson "catalog-check"),
    ("target",toJson path),("conditions",toJson prerequisites),("obligations",toJson inputs),
    ("failureOrder",toJson steps),
    ("status",toJson (if problem.isSome then "invalid" else "unsupported")),
    ("resolution",toJson (if problem.isSome then "catalog-independent-refutation" else "registration"))]

def report (stmt : Advanced.Statement) (problem : Option Defect) : Json :=
  let name := match stmt with
    | .callableDefinition cmd => callableName cmd
    | .baseType cmd => cmd.target
    | _ => []
  resolution name problem

def shellJson (target : Id) (after : Types) : Json :=
  Json.mkObj [("schema",toJson target.schema),("name",toJson target.name),
    ("owner",toJson after.actor),("defined",toJson false),("kind",toJson "p")]

def decode (source : String) : Option Input := do
  let fields ← ((Json.parse source).bind Json.getObj?).toOption
  guard (fields.toList.all (fun (key,_) =>
    ["tables","rawModeVariables","typeDefinitionState","tableNamespace","currentDatabase"].contains key))
  guard ((fields.get? "rawModeVariables").all (· == .arr #[]))
  let db ← (fields.get? "currentDatabase").mapM (fun j => j.getStr?.toOption)
  let catalog ← (Advanced.decodeCatalogJson source).toOption
  let .ok _ := SelectContract.checkEnvironment .basicV37 catalog [] | none
  let types ← (TypeDefinitionContract.decode source).toOption
  let spaces ← (DDLContract.SchemaCreate.decode source).toOption
  let data ← match types,spaces with
    | none,none => some Inventory.unspecified
    | some s,none => if catalog.isEmpty then some (.types s) else none
    | none,some s => if TableNamespace.compatible s catalog then some (.tables s) else none
    | _,_ => none
  return ⟨data,db⟩

structure Certificate (source : String) (stmt : Advanced.Statement) where
  facts : Input
  decoded : decode source = some facts
  consistent : facts.coherent = true
  outcome : Outcome
  proof : Derives facts stmt outcome

def check? (source : String) (stmt : Advanced.Statement) : Option (Certificate source stmt) :=
  match h : decode source with
  | none => none
  | some i => do
    if ok : i.coherent then
      let target := match stmt with
        | .callableDefinition cmd => callableName cmd
        | .baseType cmd => cmd.target
        | _ => []
      guard (!target.isEmpty && target.length ≤ 3 && target.all TableNamespace.idOK)
      let c ← derive? i stmt
      return ⟨i,h,ok,c.val,c.property⟩
    none

end SQLean.DefinitionPrerequisites
