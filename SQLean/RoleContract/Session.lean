import SQLean.RoleContract.Prerequisites
import SQLean.SessionGucContract.Spec

/-! Positive evidence for attribute-free role declarations. A session
settings image may omit roles. An omission never proves nonexistence. -/
namespace SQLean.RoleContract.Session
open Advanced

structure Facts where
  currentUser : Name
  sessionUser : Name
  superuser : List (Name × Bool)
  readOnly : Bool := false

def project? (settings : SessionGucContract.State) (schema : Option SchemaContract.Context) :
    Option Facts := do
  let (actor,session) ← SessionGucContract.authorization? settings
  guard (settings.roles.all fun r => SchemaContract.ordinaryRole r.name)
  if let some ctx := schema then
    guard (ctx.wellFormed && ctx.currentUser == actor.name && ctx.sessionUser == session &&
      settings.roles.all (fun r => ctx.roles.contains r.name))
  -- The standalone profile assumes a writable transaction when omitted.
  let readOnly ← match settings.entries.find? (·.name.toLower == "transaction_read_only") with
    | none => some false
    | some e => do
      guard (e.context == "user" && e.vartype == "bool" && !e.listInput && !e.listQuote)
      match e.current.display with
      | "on" => some true
      | "off" => some false
      | _ => none
  return ⟨actor.name,session,settings.roles.map (fun r => (r.name,r.superuser)),readOnly⟩

def Facts.target (f : Facts) : SchemaRole → Option Name
  | .named n => some n
  | .currentUser | .currentRole => some f.currentUser
  | .sessionUser => some f.sessionUser
  | .publicRole => none

/-- Check the written spelling before consulting either privilege bit.
Even a superuser needs positive evidence that the target exists. -/
def permits? (f : Facts) (ref : SchemaRole) : Option Bool := do
  if writtenReserved ref then none
  let name ← f.target ref
  let actor ← f.superuser.lookup f.currentUser
  let target ← f.superuser.lookup name
  return actor || !target

/-- A read-only transaction is rejected before PostgreSQL opens the
role catalog, even for a missing role or an unchanged projected state. -/
def resolve (f : Facts) (ref : SchemaRole) (fallback : Prerequisites.Plan) : Prerequisites.Plan :=
  if f.readOnly then .reject "25006"
  else match permits? f ref with
    | some true => .unchanged
    | some false => .reject "42501"
    | none => fallback

theorem read_only (f : Facts) (h : f.readOnly = true) (ref : SchemaRole) (p : Prerequisites.Plan) :
    resolve f ref p = .reject "25006" := by simp [resolve,h]

/-- Only observed role names and flags constrain the full state.
No facts about ADMIN, membership, passwords or dependencies are needed. -/
structure Agrees (f : Facts) (s : State) (actor : Entry) : Prop where
  current : s.schema.currentUser = f.currentUser
  session : s.schema.sessionUser = f.sessionUser
  acting : s.lookup f.currentUser = some actor
  known : ∀ n b, f.superuser.lookup n = some b →
    n ∈ s.schema.roles ∧ ∃ e, s.lookup n = some e ∧ e.flags.contains .superuser = b

theorem declaration_agrees {f : Facts} {s : State} {actor : Entry} (a : Agrees f s actor)
    (alias : RoleAlias) (ref : SchemaRole) {allowed : Bool} (decided : permits? f ref = some allowed) :
    declarationStep s actor alias false ref [] =
      if allowed then .ok s else .error (.sql "42501") := by
  have same : targetName s ref = f.target ref := by
    cases ref <;> simp [targetName,Facts.target,a.current,a.session]
  cases plain : writtenReserved ref <;> cases target : f.target ref <;>
    cases acting : f.superuser.lookup f.currentUser <;>
    simp [permits?,plain,target,acting] at decided
  rename_i name su
  cases flag : f.superuser.lookup name <;> simp [flag] at decided
  obtain ⟨_,other,found,h⟩ := a.known _ _ acting
  rw [a.acting] at found
  cases found
  obtain ⟨present,entry,known,bit⟩ := a.known _ _ flag
  simp [declarationStep,lookupStep,plain,same,target,present,known,bit,h,decided]

theorem transition_iff {f : Facts} {s : State} {actor : Entry} (a : Agrees f s actor)
    (alias : RoleAlias) (ref : SchemaRole) (raw : roleAction ⟨alias,.declaration false ref []⟩ = none)
    {allowed : Bool} (decided : permits? f ref = some allowed) (output : State) :
    Transition s actor ⟨alias,.declaration false ref []⟩ output ↔ allowed = true ∧ output = s := by
  have step := declaration_agrees a alias ref decided
  constructor
  · intro t
    cases t with
    | declaration _ result =>
      rw [step] at result
      cases allowed <;> simp_all
  · rintro ⟨rfl,rfl⟩
    exact .declaration raw step

end SQLean.RoleContract.Session
