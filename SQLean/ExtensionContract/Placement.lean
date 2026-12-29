import SQLean.ExtensionContract.Json
import SQLean.ExtensionContract.NamespaceAcl
import SQLean.CatalogObjectContract.Lookup

/-! ALTER EXTENSION ... SET SCHEMA can fail, or finish without moving
anything, before the server traverses the member and dependent lists.
Use the installed-extension projection without inventing those lists. -/
namespace SQLean.ExtensionContract.Placement
open Advanced

inductive Boundary where
  | refuse (code : String)
  | unchanged
  | relocate
  deriving DecidableEq, Repr

/-- CREATE on the destination is independent of USAGE and of CREATE
on the database. An unregistered destination may itself be a member. -/
def membership (s : State) (ext dst : Name) : Option Bool := do
  let m ← s.objects.find? (fun x => x.object.catalog == .pgNamespace && x.object.name == dst)
  return m.extension == some ext

def agrees (s : State) (ext dst : Name) (create member : Bool) : Bool :=
  (NamespaceAcl.create? s dst).all (· == create) && (membership s ext dst).all (· == member)

/-- PostgreSQL checks destination privileges before extension ownership.
A self dependency takes precedence over a non-relocatable control file. -/
def boundary (s : State) (ext dst : Name) (create member : Bool) : Boundary := Id.run do
  let some e := s.installed.find? (·.name == ext) | return .refuse "42704"
  unless s.schemas.contains dst do return .refuse "3F000"
  unless create && owns s e.owner do return .refuse "42501"
  if member then return .refuse "55000"
  if dst == e.schema then return .unchanged
  unless e.relocatable do return .refuse "0A000"
  return .relocate

/-- All work after the namespace checks, including ordinary dependencies,
no_relocate on dependents and member failures, is left to the physical plan. -/
def run (s : State) (ext dst : Name) (create member : Bool)
    (physical : Except String State) : Except String State :=
  match boundary s ext dst create member with
  | .refuse code => .error code
  | .unchanged => .ok s
  | .relocate => physical

def uniform (s : State) (ext dst : Name) (result : Boundary) : Bool :=
  [false,true].all fun create => [false,true].all fun member =>
    !agrees s ext dst create member || decide (boundary s ext dst create member = result)

theorem compatible (s : State) (ext dst : Name) :
    agrees s ext dst ((NamespaceAcl.create? s dst).getD true)
      ((membership s ext dst).getD false) = true := by
  cases a : NamespaceAcl.create? s dst <;> cases h : membership s ext dst <;> simp [agrees,a,h]

theorem uniform_iff (s : State) (ext dst : Name) (result : Boundary) :
    uniform s ext dst result = true ↔
      ∀ create member, agrees s ext dst create member = true →
        boundary s ext dst create member = result := by
  simp only [uniform,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · intro h a b ok
    have row := h a (by cases a <;> simp) b (by cases b <;> simp)
    simp [ok] at row
    exact row
  · intro h a _ b _
    by_cases ok : agrees s ext dst a b = true
    · exact .inr (h a b ok)
    · exact .inl (by simp [ok])

structure Checked (source : String) (cmd : SchemaMove) where
  state : State
  ext : Name
  parsed : cmd.target = .catalog (.named .extension [ext])
  single : CatalogObjectContract.Lookup.single source "extensionState" = true
  supplied : decode source = .ok (some state)
  valid : legal state = true
  ordinary : cmd.destination ≠ "pg_temp"
  result : Boundary
  known : result ≠ .relocate
  agreesAll : uniform state ext cmd.destination result = true

theorem Checked.sound (r : Checked source cmd) (more : Except String State)
    (allowed : agrees r.state r.ext cmd.destination a b = true) :
    run r.state r.ext cmd.destination a b more =
      match r.result with
      | .refuse code => .error code
      | _ => .ok r.state := by
  unfold run
  rw [(uniform_iff ..).mp r.agreesAll a b allowed]
  cases h : r.result <;> first | rfl | exact absurd h r.known

def inspect? (source : String) (cmd : SchemaMove) : Option (Checked source cmd) := do
  match h : cmd.target with
  | .catalog (.named .extension [ext]) =>
    if single : CatalogObjectContract.Lookup.single source "extensionState" then
      match supplied : decode source with
      | .ok (some state) =>
        if valid : legal state then
          if ordinary : cmd.destination ≠ "pg_temp" then
            let member := (membership state ext cmd.destination).getD false
            let create := (NamespaceAcl.create? state cmd.destination).getD true
            let result := boundary state ext cmd.destination create member
            if done : result ≠ .relocate then
              if same : uniform state ext cmd.destination result then
                return ⟨state,ext,h,single,supplied,valid,ordinary,result,done,same⟩
        none
      | _ => none
    none
  | _ => none

def conditions := [
  "The installed extension and namespace lists, registered schema memberships and effective ownership are stable. Ordinary schema names are used. No event triggers or concurrent DDL.",
  "Registered schema ACLs are nspacl::text[] rows. Missing ACL rows mean SQL NULL. Effective inherited roles include all roles available without SET ROLE.",
  "The outcome holds for every unreported CREATE privilege and destination membership. The physical member move is never assumed to succeed."]

end SQLean.ExtensionContract.Placement
