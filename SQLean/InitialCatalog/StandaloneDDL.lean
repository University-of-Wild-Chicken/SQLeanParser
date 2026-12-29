import SQLean.InitialCatalog.StandaloneDestinations
import SQLean.InitialCatalog.EarlyUtility
import SQLean.InitialCatalog.Foreign
import SQLean.InitialCatalog.RoleRegistration
import SQLean.InitialCatalog.CreateTable
import SQLean.WrittenDomainContract.Checker

/-! Specialize an outstanding obligation with the corresponding stock
rule. An empty list of user tables says nothing about other namespaces,
roles, configuration or session state. Require the stock report to agree
with this selection and retain both the premises and original obligation. -/
namespace SQLean.InitialCatalog.StandaloneDDL
open Advanced
open Lean (Json toJson)

def relevant : Advanced.Statement → Bool
  | .roleDDL _ | .sequenceDDL _ | .systemConfig _ | .extensionDDL _
  | .maintenance _ | .foreignTable _ | .guc _ | .writtenDomain _
  | .typeDefinition _ | .createTable _ | .truncate _ | .queryInto _
  | .selectInto .. | .explainCommand .. => true
  | _ => false

inductive Expected where
  | failure (sqlstate : String)
  | effect (key : String)
  deriving BEq

structure Result where
  rule : String
  outcome : Expected
  deriving BEq

private def reject (rule code : String) : Result := ⟨rule,.failure code⟩
private def accept (rule key : String) : Result := ⟨rule,.effect key⟩

private def domain (cmd : WrittenDomain) : Option Result := do
  let state ← Definitions.domainState cmd
  match WrittenDomainContract.check state cmd with
  | .ok _ => return accept "domain" "outputDomainState"
  | .error (.rejected code) => return reject "domain" code
  | .error (.uncovered _) =>
    let .reject code _ ← Definitions.decide? (Definitions.domainLookup cmd) | none
    return reject "domain-lookup" code

private def destination (stmt : Advanced.Statement) : Option Result := do
  if let some evidence := Transfer.decide? stmt then
    if let .error d := evidence.result then
      return reject "destination-lookup" (d.code.dropPrefix "postgresql.").toString
  if let some issue := Transfer.refuteDestination? stmt then
    return reject "destination-input" issue.val
  let evidence ← DestinationAnalysis.check stmt
  match evidence.verdict with
  | .failure code => return reject "destination" code
  | .registration _ => return accept "destination" "destinationDescriptor"
  | .explanation _ => return accept "explain" "explainedDestination"

private def derive (reason : String) (stmt : Advanced.Statement) : Option Result := do
  match stmt,reason with
  | .selectInto .., "select_into.catalog" =>
    let evidence ← Transfer.decide? stmt
    match evidence.result with
    | .ok _ => return accept "select-into" "outputMaterializationState"
    | .error d => return reject "select-into" (d.code.dropPrefix "postgresql.").toString
  | .queryInto _, "query_materialization.coverage"
  | .explainCommand .., "query_materialization.coverage"
  | .explainCommand .., "explain.creation_namespace" => destination stmt
  | .foreignTable cmd, "foreign_table.catalog" =>
    let .rejected code _ ← Foreign.refuteTable? cmd
    guard (["42701","42804"].contains code)
    return reject "foreign-column" code
  | .roleDDL cmd, "role.catalog" =>
    if (RoleRegistration.check cmd).isSome then return accept "registration" "outputRoleRegistration"
    let .settings _ := cmd.edit | none
    let .error (.invalid d) := RoleContract.check (some roleState.schema) (some roleState.roles) cmd | none
    guard (["postgresql.3D000","postgresql.42704"].contains d.code)
    return reject "role-setting" (d.code.dropPrefix "postgresql.").toString
  | .sequenceDDL cmd, "sequence.catalog" =>
    let .reject code _ ← Definitions.decide? (Definitions.sequence cmd) | none
    return reject "sequence" code
  | .writtenDomain cmd, "domain.catalog" => domain cmd
  | .typeDefinition cmd, "type_definition.catalog" => domain (← WrittenDomainContract.ofTypeDefinition cmd)
  | .createTable cmd, "type_modifier_catalog" =>
    let evidence ← CreateTable.refute? cmd
    guard (evidence.error.code == "42704")
    return reject "type-modifier" evidence.error.code
  | .guc _, "guc_catalog" =>
    let issue ← EarlyUtility.refute? stmt
    return reject "utility-input" issue.val
  | .maintenance _, "maintenance.catalog" =>
    let .rejected code _ _ ← analyze stmt | none
    return reject "maintenance" code
  | .systemConfig _, "alter_system.catalog" | .extensionDDL _, "extension.catalog"
  | .truncate _, "truncate_namespace" =>
    let .reject code _ ← Definitions.decide? (Administration.evaluate stmt) | none
    return reject "administration" code
  | _,_ => none

structure Certificate (schema reason : String) (stmt : Advanced.Statement) where
  compact : StandaloneUtility.accepts schema = true
  result : Result
  selected : derive reason stmt = some result

def check? (schema reason : String) (stmt : Advanced.Statement) : Option (Certificate schema reason stmt) := do
  if ok : StandaloneUtility.accepts schema then
    match h : derive reason stmt with
    | some r => return ⟨ok,r,h⟩
    | none => none
  else none

theorem Certificate.unique {a b reason stmt} (c : Certificate a reason stmt)
    (d : Certificate b reason stmt) : c.result = d.result :=
  Option.some.inj (c.selected.symm.trans d.selected)

/-- Never reuse an unsupported response, a different failure, or an
acceptance without the selected output field and its external conditions. -/
def Certificate.matchesReport {s r stmt} (c : Certificate s r stmt) (doc : Json) : Bool := Id.run do
  let .ok status := doc.getObjValAs? String "status" | return false
  let .ok assumptions := doc.getObjVal? "externalConditions" >>= Json.getArr? | return false
  if assumptions.isEmpty then return false
  match c.result.outcome with
  | .failure state =>
    return ["invalid","rejected"].contains status &&
      (doc.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption == some ("postgresql." ++ state)
  | .effect key => return ["valid","checked"].contains status && (doc.getObjVal? key).isOk

def Certificate.json {s r stmt} (c : Certificate s r stmt) : Json :=
  let code := match c.result.outcome with
    | .failure state => some state
    | .effect _ => none
  Json.mkObj [("rule",toJson c.result.rule),("sqlstate",toJson code)]

end SQLean.InitialCatalog.StandaloneDDL
