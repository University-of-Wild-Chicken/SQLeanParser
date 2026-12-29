import SQLean.PrivilegeContract.Json
import SQLean.PrivilegePrerequisites
import SQLean.DefaultPrivilegeContract.Checker
import SQLean.DefaultPrivilegeContract.Json
import SQLean.DefaultPrivilegePrerequisites
import SQLean.OwnershipContract.PrerequisiteJson
import SQLean.InitialCatalog.Roles
import SQLean.InitialCatalog.Access
import SQLean.IndexContract.Lookup

/-! Resolve object grants, default templates and bulk ownership commands
under a closed bootstrap role inventory. A missing object or recipient can
be decided without assuming that an empty user table list supplies an ACL.
Successful edits require a transition certificate over an explicit projection. -/
namespace SQLean.PrivilegeContract.Lookup
open Advanced
open Lean (Json toJson)
open InitialCatalog (roleNames roleSchema roleState)

private theorem bound_is_pinned (s : OwnershipContract.State)
    (all : ∀ n ∈ s.roles, n ∈ s.pinned) (actor : s.currentUser ∈ s.roles)
    (session : s.sessionUser ∈ s.roles) {r n} (found : OwnershipContract.role s r = some n) :
    n ∈ s.pinned := by
  apply all
  cases r <;> simp only [OwnershipContract.role] at found
  case named name =>
    split at found
    · rename_i present
      cases found
      exact List.contains_iff_mem.mp present
    · contradiction
  case publicRole => contradiction
  case currentUser => cases found; exact actor
  case currentRole => cases found; exact actor
  case sessionUser => cases found; exact session

/-- Every bulk command needs a nonempty source list. When every role is
pinned, any source either fails to resolve or violates the pin test.
The contents of the object and grant inventories are immaterial. -/
theorem pinned_excludes {s : OwnershipContract.State} {cmd after}
    (all : ∀ n ∈ s.roles, n ∈ s.pinned) (actor : s.currentUser ∈ s.roles)
    (session : s.sessionUser ∈ s.roles) : ¬ OwnershipContract.Valid s cmd after := by
  intro valid
  obtain ⟨owners,found,nonempty,_,pins,_⟩ := valid.sources
  cases h : cmd.sources with
  | nil =>
    rw [h,List.mapM_nil] at found
    exact nonempty (Option.some.inj found.symm)
  | cons r rs =>
    rw [h,List.mapM_cons] at found
    cases first : OwnershipContract.role s r with
    | none => simp [first] at found
    | some n =>
      cases rest : rs.mapM (OwnershipContract.role s) with
      | none => simp [first,rest] at found
      | some ns =>
        simp [first,rest] at found
        have pinned := bound_is_pinned s all actor session first
        rw [← found] at pins
        simp [pinned] at pins

private def table (pair : Name × List Name) : Object :=
  ⟨⟨.table,pair.1,some "pg_catalog"⟩,roleSchema.currentUser,pair.2⟩

private def grants (target : Object) : List Entry :=
  let own := (mask .table).map fun p =>
    Entry.mk target.id none p (some target.owner) target.owner false
  if target.id.name == "pg_authid" then own
  else own ++ [⟨target.id,none,"select",none,target.owner,false⟩]

/-- Project only the four direct ACLs for which the complete columns
and grants are available. Never interpret this as all of pg_catalog. -/
def relationState : State :=
  let objs := InitialCatalog.Access.stockColumns.map table
  ⟨"postgres",roleSchema.currentUser,roleSchema.sessionUser,roleNames,InitialCatalog.schemas,
    ["pg_catalog","public"],InitialCatalog.schemas,objs,objs.flatMap grants⟩

def templates : DefaultPrivilegeContract.Registry := ⟨"postgres",[],[]⟩

structure Report where
  prerequisites : Json
  issue : Option SelectContract.Diagnostic
  unchanged : Bool
  json : Json
  conditions : List String

private def result (requirements : Json) (error : Option String)
    (prior after : Json := .null) (same := false) : Report :=
  let issue := error.map fun code =>
    SelectContract.Diagnostic.mk ("postgresql." ++ code) "Privilege or ownership lookup failed in the projected catalog"
  let doc := Json.mkObj [("roles",toJson roleNames),("schemas",toJson InitialCatalog.schemas),
    ("currentUser",toJson roleSchema.currentUser),("sessionUser",toJson roleSchema.sessionUser),
    ("sqlstate",toJson error),("before",prior),("after",after)]
  ⟨requirements,issue,same,doc,InitialCatalog.Access.conditions ++ [
    "Use the displayed roles, namespaces and ordinary role memberships. All these roles are pinned. The relation projection covers direct ACLs on the displayed system tables only. Default templates start empty. No event triggers, concurrent changes or hooks interfere."]⟩

private def prior? (schema : String) (stmt : Advanced.Statement) (code : Option String) : Option Json := do
  match stmt,code with
  | .objectPrivileges c,some "acl.state" =>
    return (← PrivilegePrerequisites.object? schema c).json
  | .ownedCommand c,some "ownership.state" =>
    return (← OwnershipContract.Prerequisites.inspect? schema c).down.json
  | .defaultPrivileges c,some "default_privileges.catalog" =>
    return (← DefaultPrivilegePrerequisites.inspect? schema c).json
  | _,_ => none

def inspect? (schema : String) (stmt : Advanced.Statement) (code : Option String) : Option Report := do
  let requirements ← prior? schema stmt code
  guard (IndexContract.Lookup.compact schema)
  let .ok fields := Json.parse schema >>= Json.getObj? | none
  guard (fields.get? "tables" == some (.arr #[]))
  -- Preserve PostgreSQL's failure order. GRANT looks up object names
  -- before grantees, but ALTER DEFAULT PRIVILEGES binds grantees first.
  match ← InitialCatalog.Access.decide? stmt with
  | .reject state _ => return result requirements (some state)
  | .accept output _ =>
    match stmt with
    | .objectPrivileges cmd =>
      -- This projection covers named system tables and the empty
      -- public namespace. A schema-wide pg_catalog edit is not covered.
      match cmd.targets with
      | .objects .table _ | .inSchemas _ ["public"] => pure ()
      | _ => none
      let cert ← (check (some relationState) cmd 1024).toOption
      return result requirements none (toJson cert.before) (toJson cert.after) (cert.before == cert.after)
    | .defaultPrivileges cmd =>
      let cert ← (DefaultPrivilegeContract.check (some roleSchema) (some roleState.roles)
        (some templates) none cmd).toOption
      guard (cert.after.rows == output.templates)
      return result requirements none (toJson cert.before) (toJson cert.after) (cert.before == cert.after)
    | _ => none

end SQLean.PrivilegeContract.Lookup
