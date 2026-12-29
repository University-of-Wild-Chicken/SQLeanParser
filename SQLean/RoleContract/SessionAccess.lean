import SQLean.RoleContract.DatabaseActions

/-! A schema snapshot closes the set of role names. A narrower session
snapshot need not observe every superuser flag. Eliminate an unobserved
flag only when both completions yield the very same role action. -/
namespace SQLean.RoleContract.SessionAccess
open Advanced OwnerActions

deriving instance DecidableEq for Effect
deriving instance DecidableEq for Answer

/-- A fully populated role registry realizes each name by an entry.
Partial role registries need not do so. -/
def Populated (s : State) := ∀ n ∈ s.schema.roles, ∃ e, s.lookup n = some e

def Sound (names : SchemaContract.Context) (f : Session.Facts) (db : Option Name)
    (cmd : RoleDDL) (result : Answer) : Prop :=
  f.readOnly = false ∧
  ∀ s actor cfg g, Session.Agrees f s actor → s.wellFormed = true →
    s.schema.roles = names.roles → Populated s →
    s.roles.settings = some cfg → s.roles.memberships = some g →
    (∀ n, db = some n → n ∈ cfg.databases) →
    match result with
    | .update action => Transition s actor cmd (action.apply s)
    | .reject _ => ∀ out, ¬ Transition s actor cmd out

abbrev Checked (names : SchemaContract.Context) (f : Session.Facts) (db : Option Name)
    (cmd : RoleDDL) := {a : Answer // Sound names f db cmd a}

/-- Specialize the ordinary session check for one complete observation. -/
private def step? (names : SchemaContract.Context) (f : Session.Facts) (db : Option Name) :
    (cmd : RoleDDL) → roleAction cmd = none → Option (Checked names f db cmd)
  | ⟨alias,.declaration false ref []⟩,raw => do
    if writable : f.readOnly = false then
      if ok : Session.permits? f ref = some true then
        return ⟨.update .unchanged,writable,by
          intro s actor _ _ agree _ _ _ _ _ _
          exact (Session.transition_iff agree alias ref raw ok s).mpr ⟨rfl,rfl⟩⟩
    none
  | cmd,raw => do
    if let some action := SessionActions.check? (some names) f cmd raw then
      return ⟨action.val,action.property.1,by
        intro s actor cfg g agree wf same _ reg mem _
        exact action.property.2 s actor cfg g agree wf (by simp [same]) reg mem⟩
    let ⟨dbname,h⟩ ← db.attach
    let action ← DatabaseActions.session? f dbname cmd raw
    return ⟨action.val,action.property.1,by
      intro s actor cfg g agree wf _ _ reg mem present
      exact action.property.2 s actor cfg g agree wf reg mem (present dbname h)⟩

def withFlag (f : Session.Facts) (n : Name) (b : Bool) : Session.Facts :=
  {f with superuser := (n,b) :: f.superuser}

/-- For every consistent completion, its actual target entry selects one
of the two branches. No flag is assumed and no privileges are granted. -/
theorem splitFlag (h : Session.Agrees f s actor) (present : n ∈ s.schema.roles)
    (populated : Populated s) : ∃ b, Session.Agrees (withFlag f n b) s actor := by
  obtain ⟨e,found⟩ := populated n present
  refine ⟨e.flags.contains .superuser,h.current,h.session,h.acting,?_⟩
  intro k value known
  by_cases eq : k = n
  · subst k
    simp only [withFlag,List.lookup_cons_self,Option.some.injEq] at known
    exact ⟨present,e,found,known⟩
  · exact h.known k value (by simpa [withFlag,List.lookup_cons,show (k == n) = false by simp [eq]] using known)

theorem combine (present : n ∈ names.roles)
    (low : Sound names (withFlag f n false) db cmd a)
    (high : Sound names (withFlag f n true) db cmd a) :
    Sound names f db cmd a := by
  refine ⟨low.1,?_⟩
  intro s actor cfg g agree wf same populated reg mem connected
  obtain ⟨b,extended⟩ := splitFlag agree (same.symm ▸ present : n ∈ s.schema.roles) populated
  cases b
  · exact low.2 s actor cfg g extended wf same populated reg mem connected
  · exact high.2 s actor cfg g extended wf same populated reg mem connected

def target? (cmd : RoleDDL) : Option Name :=
  match cmd.edit with
  | .declaration false (.named n) _ | .alter (.named n) _ | .create n _
  | .groupMembers (.named n) .. | .settings ⟨some (.named n),_,_⟩ => some n
  | _ => none

def check? (names : SchemaContract.Context) (f : Session.Facts) (db : Option Name)
    (cmd : RoleDDL) (raw : roleAction cmd = none) :
    Option (Checked names f db cmd) := do
  let n ← target? cmd
  guard ((f.superuser.lookup n).isNone && ordinary n)
  if present : n ∈ names.roles then
    let low ← step? names (withFlag f n false) db cmd raw
    let high ← step? names (withFlag f n true) db cmd raw
    if equal : low.val = high.val then
      return ⟨low.val,combine present low.property (equal.symm ▸ high.property)⟩
  none

/-- PostgreSQL refuses a utility statement in an aborted transaction
after parsing and before attempting to open the role catalog. -/
structure Aborted (settings : SessionGucContract.State) (cmd : RoleDDL) : Prop where
  parsed : roleAction cmd = none
  valid : SessionGucContract.legal settings = true
  primary : settings.recovery = false
  failed : settings.phase = "failed"

def aborted? (settings : SessionGucContract.State) (cmd : RoleDDL) (raw : roleAction cmd = none) :
    Option (PLift (Aborted settings cmd)) :=
  if valid : SessionGucContract.legal settings = true ∧ settings.recovery = false ∧ settings.phase = "failed"
  then some ⟨raw,valid.1,valid.2.1,valid.2.2⟩ else none

theorem Aborted.no_authorization (h : Aborted settings cmd) :
    Session.project? settings schema = none := by
  simp [Session.project?,SessionGucContract.authorization?,h.failed,guard,show (failure : Option Unit) = none from rfl]

def conditions := [
  "The current actor and complete role names describe the same writable session. Each listed role has an entry in the full catalog with effective grants and settings.",
  "The action is identical for both possible superuser flags of the target. A supplied currentDatabase exists. Locks, external hooks, concurrent catalog changes and commit are external."]

end SQLean.RoleContract.SessionAccess
