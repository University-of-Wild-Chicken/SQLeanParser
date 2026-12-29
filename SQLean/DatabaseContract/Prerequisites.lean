import SQLean.DatabaseContract.Spec

/-! Necessary database lookups after DefElem conversion. Every statement
below has already passed the option checks that precede database access. -/
namespace SQLean.DatabaseContract.Prerequisites
open Advanced RoleContract

inductive Defect where
  | sameName | globalDestination | mixedMove
  deriving DecidableEq, Repr

def defect (cmd : DatabaseDDL) : Option Defect :=
  match cmd.edit with
  | .rename newName => if cmd.name == newName then some .sameName else none
  | .move dest => if dest == "pg_global" then some .globalDestination else none
  | .alter opts => if flagsOnly opts then none else some .mixedMove
  | _ => none

/-- The role settings and the database inventory must agree on every
database name. A successful target lookup excludes freshness of that name. -/
private theorem names (cert : Certificate sc rc cmd site) :
    ∀ e ∈ cert.inventory.entries, e.name ∈ cert.settings.databases := by
  have wf := cert.inputValid
  simp only [RoleContract.State.wellFormed,cert.declaredSettings,Option.all_some, Bool.and_eq_true] at wf
  have settings := wf.1.1.1.1.1
  simp only [Settings.wellFormed,cert.declaredInventory,Option.all_some,Bool.and_eq_true] at settings
  have db := settings.1.1.1.1.2
  simp only [DatabaseInventory.wellFormed,Bool.and_eq_true] at db
  intro e mem
  exact List.contains_iff_mem.mp (List.all_eq_true.mp db.1.2 _ (List.mem_map_of_mem mem))

private theorem ordinary {db : DatabaseInventory} {cfg : Settings}
    (listed : ∀ e ∈ db.entries, e.name ∈ cfg.databases)
    (step : Transition s actor cfg db cmd out) : defect cmd = none := by
  cases step with
  | rename found _ _ _ _ fresh _ =>
    have same := eq_of_beq (List.find?_some (p := fun (e : DatabaseEntry) => e.name == _) found)
    have present := listed _ (List.mem_of_find?_eq_some found)
    rw [same] at present
    simp [defect]
    intro eq
    exact fresh (eq ▸ present)
  | alter _ _ allowed _ _ _ => simp [defect,allowed]
  | _ => rfl

theorem excludes (decoded : decodeCommand raw = .ok cmd) (bad : defect cmd = some reason)
    (cert : Certificate sc rc raw site) : False := by
  have listed := names cert
  have step := cert.step
  generalize cert.output = out at step ⊢
  cases step with
  | ordinary converted valid =>
    cases Except.ok.inj (decoded.symm.trans converted)
    rw [ordinary listed valid] at bad
    contradiction
  | move converted _ _ _ _ _ _ _ _ notGlobal _ =>
    cases Except.ok.inj (decoded.symm.trans converted)
    simp [defect,notGlobal] at bad

/-- A guarded DROP may skip an absent name. An ownership no-op does not
require the same authority as a transfer. A move needs clearance for
the actual decoded destination. -/
def Required (s : RoleContract.State) (actor : Entry) (cfg : Settings) (db : DatabaseInventory)
    (site : Option MoveSite) (cmd : DatabaseDDL) (out : RoleContract.State) : Prop :=
  let found := fun e => lookup db cmd.name = some e
  let owned := fun (e : DatabaseEntry) => found e ∧ canOwn s actor e.owner = true
  match cmd.edit with
  | .create os =>
    canCreate actor = true ∧ cmd.name ∉ cfg.databases ∧
    (∃ owner, ownerName s os = some owner ∧ owner ∈ s.schema.roles ∧
      (owner = actor.name ∨ owner ∈ s.schema.settableRoles)) ∧
    ∃ src, lookup db (templateName os) = some src ∧ os.all (sameLayout src) = true ∧
      (src.isTemplate = true ∨ canOwn s actor src.owner = true) ∧ src.quiet = true ∧
      src.cloneReady = true ∧ (src.layout.collationVersion = none ∨
        src.layout.collationVersion = src.layout.actualVersion)
  | .rename fresh =>
    canCreate actor = true ∧ cmd.name ≠ db.current ∧ fresh ∉ cfg.databases ∧
    ∃ e, owned e ∧ e.quiet = true
  | .move dest =>
    cmd.name ≠ db.current ∧ ∃ e d, owned e ∧ site = some d ∧ d.database = cmd.name ∧
      d.destination = dest ∧ d.present = true ∧ d.createAllowed = true ∧
      (dest = e.layout.tablespace ∨ (e.quiet = true ∧ d.occupied = false))
  | .owner role =>
    ∃ e, found e ∧ ((targetName s role = some e.owner ∧ out = s) ∨
      (∃ owner, targetName s role = some owner ∧ owner ∈ s.schema.roles ∧
        (owner = actor.name ∨ owner ∈ s.schema.settableRoles) ∧ canOwn s actor e.owner = true ∧
        canCreate actor = true ∧ cmd.name ≠ db.current ∧ e.defaultAcl = true))
  | .drop guarded _ =>
    (guarded = true ∧ cmd.name ∉ cfg.databases ∧ out = s) ∨
    (cmd.name ≠ db.current ∧ ∃ e, owned e ∧ e.isTemplate = false ∧ e.quiet = true ∧ e.dropReady = true)
  | .refreshVersion =>
    ∃ e, owned e ∧ e.layout.actualVersion.isSome = e.layout.collationVersion.isSome
  | .alter opts =>
    (cmd.name ≠ db.current ∨ opts.contains (.allowConnections false) = false) ∧ ∃ e, owned e
  | .settings edit =>
    (∃ e, owned e) ∧ ∃ after, SettingsUpdate cfg none (some cmd.name) (actor.flags.contains .superuser) edit after

private theorem needs (step : Transition s actor cfg db cmd out) :
    Required s actor cfg db site cmd out := by
  cases step with
  | create right _ _ owner known settable template layout copy quiet ready version fresh _ =>
    exact ⟨right,fresh,⟨_,owner,known,settable⟩,_,template,layout,copy,quiet,ready,version⟩
  | settings found own update => exact ⟨⟨_,found,own⟩,_,update⟩
  | alter found own _ _ _ connect => exact ⟨connect,_,found,own⟩
  | rename found own right other quiet fresh _ => exact ⟨right,other,fresh,_,⟨found,own⟩,quiet⟩
  | refreshVersion found own version => exact ⟨_,⟨found,own⟩,version⟩
  | ownerNoop found same => exact ⟨_,found,.inl ⟨same,rfl⟩⟩
  | owner found target known own right settable other acl =>
    exact ⟨_,found,.inr ⟨_,target,known,settable,own,right,other,acl⟩⟩
  | drop found own other ordinary quiet ready => exact .inr ⟨other,_,⟨found,own⟩,ordinary,quiet,ready⟩
  | missing absent => exact .inl ⟨rfl,absent,rfl⟩

theorem required (decoded : decodeCommand raw = .ok cmd) (cert : Certificate sc rc raw site) :
    Required cert.before cert.actor cert.settings cert.inventory site cmd cert.output := by
  have step := cert.step
  generalize cert.output = out at step ⊢
  cases step with
  | ordinary converted valid =>
    cases Except.ok.inj (decoded.symm.trans converted)
    exact needs valid
  | move converted found own other supplied target dest present auth _ idle =>
    cases Except.ok.inj (decoded.symm.trans converted)
    exact ⟨other,_,_,⟨found,own⟩,supplied,target,dest,present,auth,idle⟩

end SQLean.DatabaseContract.Prerequisites
