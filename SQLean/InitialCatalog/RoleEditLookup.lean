import SQLean.InitialCatalog.RoleDefaults
import SQLean.InitialCatalog.ObjectAlterations
import SQLean.InitialCatalog.Objects
import SQLean.InitialCatalog.StandaloneUtility
import SQLean.RoleContract.Checker

/-! Conditional role and object edits on the standalone PostgreSQL 16.15
catalog. Persistent settings and pg_proc attributes are distinct from the
current session. An explicit catalog never inherits these defaults. -/
namespace SQLean.InitialCatalog.RoleEditLookup
open Advanced
open Lean (Json toJson)

def relevant : Advanced.Statement → Bool
  | .roleDDL _ | .alterObject _ | .routineProperties _ | .objectOwner _ | .schemaMove _
  | .writtenOpFamily _ | .operatorObject _ | .refreshCollation _ | .schemaElements ..
  | .statistics _ | .structuredType _ | .textSearch _ | .writtenDomain _ => true
  | _ => false

/-- On a fresh graph, accept only identity membership changes. The full
checker sequences the member list, including repeated recipients. A
persistent edit can write one setting but cannot affect active values. -/
def role (cmd : RoleDDL) : Option (Except String RoleContract.State) := do
  match cmd.edit with
  | .settings s =>
    match s.edit with
    | .configuration (.special .implicit (.transaction ..)) => pure ()
    | .configuration (.special .implicit (.names (some _))) => pure ()
    | .configuration (.special .implicit _) | .set _ none | .fromCurrent _ =>
      return ← RoleDefaults.evaluate cmd
    | _ => none
  | .groupMembers _ _ (_ :: _ :: _) => pure ()
  | .membershipList m =>
    let first :: _ :: _ := m.targets | none
    guard (first.columns.isEmpty && !roleNames.contains first.name)
  | _ => none
  match RoleContract.check (some roleState.schema) (some roleState.roles) cmd with
  | .ok c =>
    guard (c.before == roleState)
    guard ((cmd.edit matches .settings _) || c.output == c.before)
    return .ok c.output
  | .error (.invalid d) =>
    match d.code with
    | "membership.cycle" => return .error "0LP01"
    | "postgresql.42704" => return .error "42704"
    | "postgresql.3D000" => return .error "3D000"
    | "postgresql.22023" => return .error "22023"
    | "postgresql.0A000" => return .error "0A000"
    | _ => none
  | _ => none

/-- Only specialize the prerequisite that was actually left open. The
owner and SET SCHEMA paths both look up the ordered aggregate identity
before considering its destination. -/
private def applicable (reason : String) : Advanced.Statement → Bool
  | .alterObject ⟨.routine ..,.extensionDependency ..⟩ => reason == "alter_object.state"
  | .routineProperties _ => reason == "routine_property.state"
  | .objectOwner ⟨.aggregate a,_⟩ => reason == "object_owner.catalog" && a.ordered.isSome
  | .writtenOpFamily _ => reason == "opfamily.catalog"
  | .operatorObject (.alter ..) => reason == "operator_object.catalog"
  | .refreshCollation _ => reason == "collation_version.state"
  | .schemaElements _ [.grant _] => reason == "schema.environment"
  | .statistics (.alter ..) => reason == "statistics.catalog"
  | .structuredType (.alterComposite ..) => reason == "structured_type.coverage"
  | .textSearch (.dictionary ..) => reason == "textsearch.catalog"
  | .writtenDomain _ => reason == "domain.catalog"
  | _ => false

/-- A successful edit changes only pg_db_role_setting. Erasing that table
must recover the entire input, including grants and current parameters. -/
def eraseRows (s : RoleContract.State) : RoleContract.State :=
  let cfg := s.roles.settings.map fun x => {x with rows := []}
  {s with roles := {s.roles with settings := cfg}}

inductive RoleDecision (cmd : RoleDDL) where
  | accept (after : RoleContract.State) (checked : role cmd = some (.ok after))
      (preserved : eraseRows after = roleState)
  | reject (code : String) (checked : role cmd = some (.error code))

private def roles? (cmd : RoleDDL) : Option (RoleDecision cmd) := do
  match ← Definitions.decide? (role cmd) with
  | .accept after h =>
    if preserved : eraseRows after = roleState then return .accept after h preserved
    none
  | .reject code h => return .reject code h

inductive Result (stmt : Advanced.Statement) where
  | roles (cmd : RoleDDL) (shape : stmt = .roleDDL cmd)
      (decision : RoleDecision cmd)
  | alteration (outcome : ObjectAlterations.Outcome)
      (derivation : ObjectAlterations.Decision stmt outcome)
  | move (code : String) (failure : Objects.evaluate stmt = some (.error code))

private def resolve (reason : String) (stmt : Advanced.Statement) : Option (Result stmt) := do
  match h : stmt with
  | .roleDDL cmd =>
    guard (reason == "role.catalog")
    return .roles cmd h (← roles? cmd)
  | .schemaMove ⟨.catalog (.routine .aggregate _ _ (some _)),_⟩ =>
    guard (reason == "schema_move.catalog")
    let .reject code proof ← Definitions.decide? (Objects.evaluate stmt) | none
    return .move code proof
  | _ =>
    guard (applicable reason stmt)
    let r ← ObjectAlterations.decide? stmt
    return .alteration r.val r.property

structure Certificate (schema : String) (stmt : Advanced.Statement) where
  compact : StandaloneUtility.accepts schema = true
  result : Result stmt

def check? (schema reason : String) (stmt : Advanced.Statement) : Option (Certificate schema stmt) := do
  if h : StandaloneUtility.accepts schema then return ⟨h,← resolve reason stmt⟩
  none

def Certificate.issue (c : Certificate schema stmt) : Option String :=
  match c.result with
  | .roles _ _ (.accept ..) | .alteration (.updated _) _ => none
  | .roles _ _ (.reject code _) | .move code _ => some code
  | .alteration (.rejected issue) _ => some issue.code

def Certificate.unchanged (c : Certificate schema stmt) : Bool :=
  match c.result with
  | .roles _ _ (.accept after _ _) => after == roleState
  | .alteration (.updated change) _ => change.before == change.after
  | _ => false

def Certificate.conditions (c : Certificate schema stmt) : List String :=
  match c.result with
  | .roles .. => RoleDefaults.conditions ++ [
      "Stock client encodings, time zone files, active session settings and the original membership graph. No pre-existing default settings for any role or database."]
  | .alteration .. => Objects.conditions ++ ObjectAlterations.conditions
  | .move .. => Objects.conditionsFor stmt

private def settingsRows (s : RoleContract.State) : Json :=
  let rows := s.roles.settings.map (·.rows) |>.getD []
  toJson (rows.map fun r =>
    let values := r.values.map fun (name,value) => name ++ "=" ++ value
    Json.mkObj [("role",toJson r.role),("database",toJson r.database),("values",toJson values)])

def Certificate.json (c : Certificate schema stmt) : Json :=
  let fields := match c.result with
    | .roles cmd _ decision =>
      let kind := if cmd.edit matches .settings _ then "role-setting" else "membership"
      let extra := match decision with
        | .accept after _ _ => [("settings",settingsRows after)]
        | .reject .. => []
      ("kind",toJson kind) :: extra
    | .alteration (.updated change) _ =>
      [("kind",toJson "routine-property"),("change",toJson change)]
    | .alteration (.rejected issue) _ =>
      [("kind",toJson "object"),("detail",toJson issue.detail)]
    | .move .. => [("kind",toJson "aggregate-move")]
  Json.mkObj (("sqlstate",toJson c.issue) :: fields)

end SQLean.InitialCatalog.RoleEditLookup
