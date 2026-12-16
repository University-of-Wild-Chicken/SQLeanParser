import SQLean.RoleContract.Json
import SQLean.RoleContract.Checker
import SQLean.RoutineContract.Checker

/-! At entry to a quoted SQL function or procedure, GRANT and REVOKE
resolve membership against the current effective role. The snapshot for
a SECURITY DEFINER function must be the owner's snapshot. A failure stops
the sequence and exposes no successor catalog. -/
namespace SQLean.RoutineContract.MembershipExecution
open Advanced SelectContract
open Lean (Json toJson)

abbrev State := RoleContract.State

private def action : RoutineCommand → Bool
  | .role ⟨.role, .membership _⟩ | .role ⟨.role, .membershipList _⟩ => true
  | _ => false

def commands? (r : Routine) (s : State) (owner : Option Name) : Option (List RoutineCommand) := do
  guard (r.arguments.isEmpty && r.defaults.isEmpty && headerSupported r && r.writtenTypes.isEmpty &&
    r.properties.all (fun p => p matches .volatility "volatile" | .security _) &&
    (r.result == .voidFunction || r.result == .procedure))
  let b ← (functionBehavior r).toOption
  guard (!b.securityDefiner || owner == some s.schema.currentUser)
  let .quotedCommands cs := r.body | none
  guard (!cs.isEmpty && cs.all action)
  return cs

inductive Run : State → List RoutineCommand → Nat → Except Diagnostic State → Prop where
  | done : Run s [] 0 (.ok s)
  | step (cert : RoleContract.Certificate (some s.schema) (some s.roles) cmd)
      (rest : Run cert.output tail n result) : Run s (.role cmd :: tail) (n+1) result
  | failed (err : RoleContract.check (some s.schema) (some s.roles) cmd 1024 = .error (.invalid issue)) :
      Run s (.role cmd :: tail) 0 (.error issue)

theorem Run.complete (h : Run s cs n (.ok final)) : n = cs.length := by
  generalize eq : (Except.ok final : Except Diagnostic State) = res at h
  induction h with
  | done => rfl
  | step _ _ ih => simp [ih eq]
  | failed => contradiction

theorem Run.stopped (h : Run s cs n (.error d)) : n < cs.length := by
  generalize eq : (Except.error d : Except Diagnostic State) = res at h
  induction h with
  | done => contradiction
  | step _ _ ih => simpa using ih eq
  | failed => simp

structure Trace (s : State) (cs : List RoutineCommand) where
  completed : Nat
  result : Except Diagnostic State
  verified : Run s cs completed result

def run (s : State) : (cs : List RoutineCommand) → Option (Trace s cs)
  | [] => some ⟨0,.ok s,.done⟩
  | .role cmd :: cs => do
    match h : RoleContract.check (some s.schema) (some s.roles) cmd 1024 with
    | .ok cert =>
      let rest ← run cert.output cs
      return ⟨rest.completed + 1,rest.result,.step cert rest.verified⟩
    | .error (.invalid d) => return ⟨0,.error d,.failed h⟩
    | _ => none
  | _ => none

def read? (source : String) : Option (State × Option Name) := do
  let doc ← (Json.parse source).toOption
  let keys ← doc.getObj?.toOption
  guard (keys.toList.all fun (k,_) => ["tables","schemaState","roleCatalog","routineOwner"].contains k)
  let owner ← ((doc.getObjVal? "routineOwner").toOption).mapM fun o => o.getStr?.toOption
  let some schema ← (SchemaContract.decodeEnvironment source).toOption | none
  let some catalog ← (RoleContract.decode? source).toOption | none
  guard catalog.memberships.isSome
  return (⟨schema,catalog⟩,owner)

structure Certificate (r : Routine) (source : String) where
  initial : State
  owner : Option Name
  supplied : read? source = some (initial,owner)
  commands : List RoutineCommand
  program : commands? r initial owner = some commands
  trace : Trace initial commands

def check? (r : Routine) (source : String) : Option (Certificate r source) := do
  match facts : read? source with
  | none => none
  | some (s,owner) =>
    match shape : commands? r s owner with
    | none => none
    | some cs => return ⟨s,owner,facts,cs,shape,← run s cs⟩

/-- These labels are specific to the membership checks in this trace. -/
def nativeIssue (d : Diagnostic) : Diagnostic :=
  {d with code := match d.code with
    | "membership.cycle" => "postgresql.0LP01"
    | "membership.dependencies" => "postgresql.2BP01"
    | "role.privilege" => "postgresql.42501"
    | other => other}

def conditions : List String := [
  "The quoted SQL routine is installed, callable and runs without a security restriction in a writable transaction.",
  "The supplied schema and role graph describe the effective actor at entry. For SECURITY DEFINER this is the explicitly supplied owner.",
  "No concurrent membership changes or external hooks intervene. The successor describes the invocation before any later rollback."]

def Certificate.fields (c : Certificate r source) : List (String × Json) :=
  [("stage",toJson "sql-body"),("membershipCommands",toJson c.commands.length),
   ("membershipCompleted",toJson c.trace.completed)] ++
  match c.trace.result with
  | .error _ => [("failurePhase",toJson "invocation")]
  | .ok s => [("membershipAfter",Json.mkObj [
      ("schemaState",RoleContract.schemaJson s.schema),("roleCatalog",RoleContract.catalogJson s.roles)])]

end SQLean.RoutineContract.MembershipExecution
