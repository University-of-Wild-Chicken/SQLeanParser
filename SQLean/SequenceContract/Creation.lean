import SQLean.SequenceContract.Spec

/-! A CREATE SEQUENCE declaration can determine the full physical row before
the caller supplies the owner, namespace and default ACLs. The effect below
characterizes the complete transition, including the separate skip branch. -/
namespace SQLean.SequenceContract.Creation
open Advanced NominalContract

/-- The session's pg_temp alias selects temporary storage even when TEMP
was omitted. UNLOGGED in this schema is excluded by locationOK. -/
def storage (cmd : SequenceDDL) : TablePersistence :=
  if cmd.target.schema == some "pg_temp" then .temporary else cmd.persistence

def locationOK (cmd : SequenceDDL) : Bool :=
  nameOK cmd.target.name && cmd.target.schema.all fun ns =>
    if ns == "pg_temp" then cmd.persistence != .unlogged
    else cmd.persistence != .temporary && nameOK ns && !ns.startsWith "pg_" && ns != "information_schema"

def physical (cmd : SequenceDDL) : SequenceDDL :=
  {cmd with persistence := storage cmd}

theorem ordinary {cmd : SequenceDDL} (h : cmd.target.schema ≠ some "pg_temp") : physical cmd = cmd := by
  simp [physical,storage,h]

/-- No option depends on a shadowable type alias or a table lookup.
OWNED BY NONE is admissible and starts with no ownership edge. -/
structure Plan (cmd : SequenceDDL) : Type where
  creation : cmd.create = true
  location : locationOK cmd = true
  plain : cmd.options.any hasAlias = false
  regular : cmd.options.all regularOption = true
  unique : (cmd.options.map optionKey).Nodup
  bounds : (parameters none cmd.options).legal = true
  detached : (ownedOption cmd.options).join = none

def inspect? (cmd : SequenceDDL) : Option (Plan cmd) :=
  if h : cmd.create = true ∧ locationOK cmd = true ∧ cmd.options.any hasAlias = false ∧
      cmd.options.all regularOption = true ∧ (cmd.options.map optionKey).Nodup ∧
      (parameters none cmd.options).legal = true ∧ (ownedOption cmd.options).join = none then
    some ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
  else none

def row (cmd : SequenceDDL) (id : Identity) (owner : Name) : Row :=
  ⟨id,owner,parameters none cmd.options,none,false,storage cmd⟩

/-- The exact two successful outputs of the declaration. The full
inventory chooses the branch. An occupied guarded target does not
inspect type conflicts, visibility constraints or default grants. -/
def Effect (cmd : SequenceDDL) (grants : Option CreationGrants) (s : State)
    (tables : Catalog) (actor : RoleContract.Entry) (out : State) : Prop :=
  ∃ id, creationLookupClosed s cmd.target (storage cmd) = true ∧
    createNamespace s cmd.target (storage cmd) = some id ∧
    createAllowed s id (storage cmd) = true ∧
    ((cmd.conditional = true ∧ s.types.relations.contains id = true ∧ out = s) ∨
     (¬ s.types.relations.contains id = true) ∧
     (!s.types.enums.any (·.id == id) && !s.types.otherTypes.contains id) = true ∧
     stableNames s tables id (storage cmd) = true ∧
     ∃ gs, granteesFor s id grants = some gs ∧ out = created s (row cmd id actor.name) gs)

private theorem unowned {id : Identity} {req : Option (Option SequenceColumn)} (empty : req.join = none) :
    Ownership s tables id owner none req result ↔ result = none := by
  constructor
  · intro h
    cases h with
    | preserve | detach => rfl
    | attach => contradiction
  · rintro rfl
    cases req with
    | none => exact .preserve
    | some c =>
      change c = none at empty
      rw [empty]
      exact .detach

/-- Both directions quantify over arbitrary supplied grants. The result is
an actual state including the updated relation and sequence inventories,
owner dependency and default grantee dependencies. -/
theorem Plan.transition_iff {cmd : SequenceDDL} (plan : Plan cmd) :
    TransitionWith grants s tables actor (physical cmd) out ↔ Effect cmd grants s tables actor out := by
  have opts : boundOptions s cmd.options = cmd.options := by simp [boundOptions,plan.plain]
  change TransitionWith grants s tables actor
    ⟨cmd.create,cmd.conditional,cmd.target,cmd.options,storage cmd⟩ out ↔ _
  rw [plan.creation]
  generalize eq : cmd.conditional = cond
  constructor
  · intro step
    cases step with
    | «exists» closed found allowed used =>
      exact ⟨_,closed,found,allowed,.inl ⟨eq,used,rfl⟩⟩
    | create closed found allowed free fresh acl stable _ _ _ dep =>
      have noEdge := (unowned plan.detached).mp dep
      rw [opts,noEdge]
      exact ⟨_,closed,found,allowed,.inr ⟨free,fresh,stable,_,acl,rfl⟩⟩
  · rintro ⟨id,closed,found,allowed,skipped | installed⟩
    · obtain ⟨guarded,used,rfl⟩ := skipped
      rw [← eq,guarded]
      exact .exists closed found allowed used
    · obtain ⟨free,fresh,stable,_,acl,rfl⟩ := installed
      have step := TransitionWith.create (tables := tables) (actor := actor) (cond := cond)
        (opts := cmd.options) (owned := none) closed found allowed free fresh acl stable
      rw [opts] at step
      exact step plan.regular plan.unique plan.bounds ((unowned plan.detached).mpr rfl)

/-- Every new counter begins at its initial value before the first call,
including declarations with distinct START and RESTART values. -/
theorem Plan.initial {cmd : SequenceDDL} (plan : Plan cmd) (id : Identity) (owner : Name) :
    (row cmd id owner).params.legal = true ∧ (row cmd id owner).params.called = false ∧
    (row cmd id owner).ownedBy = none ∧ (row cmd id owner).identity = false :=
  ⟨plan.bounds,rfl,rfl,rfl⟩

end SQLean.SequenceContract.Creation
