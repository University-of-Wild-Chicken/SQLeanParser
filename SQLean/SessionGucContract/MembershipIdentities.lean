import SQLean.SessionGucContract.Spec
import SQLean.RoleContract.Json

/-! Bind identity-setting authority from the role catalog. The active role
is not necessarily the session user, and neither need be the login. -/
namespace SQLean.SessionGucContract.Identity.Membership
open Lean (Json)

structure Binding where
  names : List String
  session : RoleContract.Entry
  graph : RoleContract.MembershipGraph
  login : Option RoleContract.Entry

def Binding.settable (b : Binding) := b.graph.closure b.session.name (·.setRole)

def Binding.facts (b : Binding) : Facts where
  present n := some (b.names.contains n)
  allowed auth n :=
    if auth then b.login.map fun r => r.flags.contains .superuser || r.name == n
    else some (b.session.flags.contains .superuser || b.session.name == n || b.settable.contains n)

theorem session_request (b : Binding) (present : n ∈ b.names) :
    (Request.named false n).resolve? b.facts =
      some (if b.session.flags.contains .superuser || b.session.name == n || b.settable.contains n
        then .selectRole n else .refuse "42501") := by
  simp [Request.resolve?,Binding.facts,present]
  split <;> simp_all

theorem login_request (b : Binding) (present : n ∈ b.names) (bound : b.login = some r) :
    (Request.named true n).resolve? b.facts =
      some (if r.flags.contains .superuser || r.name == n then .authorize n else .refuse "42501") := by
  simp [Request.resolve?,Binding.facts,present,bound]
  split <;> simp_all

theorem unknown_login (b : Binding) (present : n ∈ b.names) (missing : b.login = none) :
    (Request.named true n).resolve? b.facts = none := by
  simp [Request.resolve?,Binding.facts,present,missing]

/-- Concrete evidence needed to instantiate Checked.transfer and Checked.iff_success.
Reachability is required only for the session principal. The login's SET
privileges, and the effective user's flags, play no part in its authorization. -/
structure Projects (b : Binding) (s : State) : Prop where
  names : ∀ n, (s.roles.map (·.name)).contains n = b.names.contains n
  session : ∃ r, principal s false = some r ∧ r.name = b.session.name ∧
      r.superuser = b.session.flags.contains .superuser ∧
      (∀ n, !r.superuser = true → r.settable.contains n = b.settable.contains n)
  login : ∀ e, b.login = some e → ∃ r, principal s true = some r ∧
    r.name = e.name ∧ r.superuser = e.flags.contains .superuser

theorem Projects.agree (p : Projects b s) : b.facts.Agree s := by
  constructor
  · intro n v h
    exact (p.names n).trans (Option.some.inj h)
  · intro a n v h
    cases a with
    | false =>
      obtain ⟨r,found,name,flag,reach⟩ := p.session
      change ((principal s false).any fun x => x.superuser || x.name == n || (!false && x.settable.contains n)) = v
      rw [found]
      cases hs : r.superuser with
      | true => simpa [Binding.facts,← flag,hs] using h
      | false =>
        have eq := reach n (by simp [hs])
        simp at eq
        simpa [Binding.facts,← flag,hs,← name,eq] using h
    | true =>
      cases hl : b.login with
      | none => simp [Binding.facts,hl] at h
      | some e =>
        obtain ⟨r,found,name,flag⟩ := p.login e hl
        change ((principal s true).any fun x =>
          x.superuser || x.name == n || (!true && x.settable.contains n)) = v
        rw [found]
        simpa [Binding.facts,hl,name,flag] using h

def decode? (source : String) : Option Binding := do
  let fields ← ((Json.parse source).bind Json.getObj?).toOption
  guard (fields.toList.all fun (n,_) =>
    ["tables","schemaState","rawModeVariables","roleCatalog","sessionLogin"].contains n)
  guard (fields.get? "tables" == some (.arr #[]) && (fields.get? "rawModeVariables").all (· == .arr #[]))
  let .ok (some schema) := SchemaContract.decodeEnvironment source | none
  let .ok (some roles) := RoleContract.decode? source | none
  let graph ← roles.memberships
  let state : RoleContract.State := ⟨schema,roles⟩
  guard state.wellFormed
  let session ← state.lookup schema.sessionUser
  let login ← (fields.get? "sessionLogin").mapM fun j => do
    let r ← state.lookup (← j.getStr?.toOption)
    guard (r.flags.contains .login)
    return r
  return ⟨schema.roles,session,graph,login⟩

end SQLean.SessionGucContract.Identity.Membership
