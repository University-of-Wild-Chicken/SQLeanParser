import SQLean.InitialCatalog.EarlyUtility
import SQLean.InitialCatalog.Foreign
import SQLean.InitialCatalog.Objects
import SQLean.InitialCatalog.Procedure
import SQLean.InitialCatalog.Roles
import SQLean.InitialCatalog.StandaloneUtility
import SQLean.RoleContract.Checker

/-! Close selected role, procedure and removal obligations only under an
explicitly documented bootstrap inventory. A success here must either
preserve the projected state or skip every absent removal target. -/
namespace SQLean.InitialCatalog.RoleRoutineLookup
open Advanced
open Lean (Json toJson)

def relevant : Advanced.Statement → Bool
  | .roleDDL _ | .procedureCall _ | .routineRemoval _ | .dropRoutine _
  | .foreignDDL (.wrapper false ..) | .operatorObject (.dropAggregates ..)
  | .guc .resetAll => true
  | _ => false

inductive Effect where
  | unchanged
  | skipped (targets : Nat)

/-- Retain only verified identity transitions. GRANT and REVOKE resolve
recipients before role targets. The checker tests for a grant cycle after
binding the target, member and issuer against the same graph. -/
private def role (cmd : RoleDDL) : Option (Except String Effect) := do
  match cmd.edit with
  | .settings s => guard (s.edit matches .configuration (.special .implicit (.names none)))
  | .groupMembers _ _ [_] => pure ()
  | .membershipList m =>
    let first :: _ := m.targets | none
    guard (first.columns.isEmpty && !roleNames.contains first.name &&
      m.grantor.isNone && m.members.all (fun r =>
        (RoleContract.targetName roleState r).any roleNames.contains))
  | _ => none
  match RoleContract.check (some roleState.schema) (some roleState.roles) cmd with
  | .ok c =>
    guard (c.before == roleState && c.output == c.before)
    return .ok .unchanged
  | .error (.invalid d) =>
    match d.code with
    | "membership.cycle" => return .error "0LP01"
    | "postgresql.42704" => return .error "42704"
    | "postgresql.3D000" => return .error "3D000"
    | _ => none
  | _ => none

private def removal (stmt : Advanced.Statement) (cmd : RoutineRemoval) :
    Option (Except String Effect) := do
  match ← analyze stmt with
  | .unchanged _ => return .ok (.skipped (cmd.rest.length + 1))
  | .rejected code .. => return .error code

def evaluate (reason : String) (stmt : Advanced.Statement) : Option (Except String Effect) := do
  match reason, stmt with
  | "role.catalog", .roleDDL cmd => role cmd
  | "guc_all", .guc .resetAll =>
    let _ ← EarlyUtility.registry? .resetAll
    return .ok .unchanged
  | "foreign.catalog", .foreignDDL cmd =>
    let .wrapper false _ fs _ := cmd | none
    guard (fs.map ForeignFunction.validator).Nodup
    let .rejected code _ ← Foreign.decide? cmd | none
    return .error code
  | "call_environment", .procedureCall cmd =>
    let (d,proof) ← Procedure.refute? cmd
    -- This path makes no extended-protocol parameter assumptions.
    guard (!(proof matches .inferredParameter ..))
    guard (d.code.startsWith "postgresql.")
    return .error (d.code.drop "postgresql.".length).toString
  | "routine_drop.catalog", .dropRoutine cmd => removal stmt cmd.asRemoval
  | "routine_drop.catalog", .routineRemoval cmd => removal stmt cmd
  | "operator_object.catalog", .operatorObject (.dropAggregates _ _ targets) =>
    guard (targets.all (fun t => t.direct.isEmpty && t.ordered.isNone))
    match ← Objects.evaluate stmt with
    | .error code => return .error code
    | .ok row =>
      guard row.skipped
      return .ok (.skipped targets.length)
  | _, _ => none

structure Certificate (schema reason : String) (stmt : Advanced.Statement) where
  compact : StandaloneUtility.accepts schema = true
  decision : Definitions.Decision (evaluate reason stmt)

def check? (schema reason : String) (stmt : Advanced.Statement) :
    Option (Certificate schema reason stmt) := do
  if h : StandaloneUtility.accepts schema then
    return ⟨h,← Definitions.decide? (evaluate reason stmt)⟩
  none

def Certificate.issue (c : Certificate schema reason stmt) : Option String :=
  match c.decision with
  | .reject code _ => some code
  | .accept .. => none

def Certificate.unchanged (c : Certificate schema reason stmt) : Bool :=
  c.issue.isNone

def Certificate.conditions (_ : Certificate schema reason stmt) : List String :=
  match stmt with
  | .roleDDL _ => roleConditions ++
      ["No persistent role or database settings. Membership grants, grantors and edges are exactly the initial role graph."]
  | .guc _ => settingsConditions
  | .foreignDDL _ => Foreign.conditions
  | _ => Objects.conditions ++
      ["Stock pg_proc inventory including overloaded and pinned names, public empty and no temporary schema. CALL has no input parameters or application procedures."]

def Certificate.json (c : Certificate schema reason stmt) : Json :=
  let kind := match stmt with
    | .roleDDL ⟨_,.settings _⟩ => "role-setting"
    | .roleDDL _ => "membership"
    | .guc _ => "reset"
    | .foreignDDL _ => "wrapper"
    | .procedureCall _ => "call"
    | .operatorObject _ => "aggregate"
    | _ => "routine"
  let skipped := match c.decision with
    | .accept (.skipped n) _ => n
    | _ => 0
  Json.mkObj [("kind",toJson kind),("sqlstate",toJson c.issue),("skipped",toJson skipped)]

end SQLean.InitialCatalog.RoleRoutineLookup
