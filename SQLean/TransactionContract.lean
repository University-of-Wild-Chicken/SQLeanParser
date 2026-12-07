import SQLean.AdvancedSyntax

/-! PostgreSQL explicit one-phase transaction blocks observed between standalone
client commands on a primary. A transition is conditional on the supplied
effective transaction settings and completion of the command. No database,
catalog, lock, deferred constraint, or durability outcome is claimed. -/
namespace SQLean.TransactionContract
open Advanced

def profileName := "sqlean-pg16-transaction-v0.1"

structure Characteristics where
  isolation : IsolationLevel := .readCommitted
  readOnly : Bool := false
  deferrable : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

structure Savepoint where
  name : Name
  entry : Characteristics
  deriving Repr, BEq, DecidableEq, Inhabited

structure Block where
  current : Characteristics := {}
  snapshotTaken : Bool := false
  /-- Newest first. Same-name savepoints shadow earlier ones. -/
  savepoints : List Savepoint := []
  deriving Repr, BEq, DecidableEq, Inhabited

inductive State where
  | idle | active (block : Block) | failed (block : Block)
  deriving Repr, BEq, DecidableEq, Inhabited

def NameValid (name : Name) : Prop :=
  name ≠ "" ∧ name.toList.contains '\u0000' = false ∧ name.utf8ByteSize < 64

instance (name : Name) : Decidable (NameValid name) := by unfold NameValid; infer_instance

/-- A change is unrestricted prior to the first snapshot at top level. -/
def BeforeQuery (block : Block) : Prop := block.snapshotTaken = false ∧ block.savepoints = []

instance (block : Block) : Decidable (BeforeQuery block) := by unfold BeforeQuery; infer_instance

inductive ModeStep : Block → TransactionMode → Block → Prop where
  | isolation (allows : b.current.isolation = level ∨ BeforeQuery b) :
      ModeStep b (.isolation level) {b with current.isolation := level}
  | readOnly (allows : value = true ∨ b.current.readOnly = false ∨ BeforeQuery b) :
      ModeStep b (.readOnly value) {b with current.readOnly := value}
  | deferrable (allows : BeforeQuery b) :
      ModeStep b (.deferrable value) {b with current.deferrable := value}

inductive ApplyModes : Block → List TransactionMode → Block → Prop where
  | nil : ApplyModes b [] b
  | cons : ModeStep b m mid → ApplyModes mid ms final → ApplyModes b (m :: ms) final

/-- The first matching name determines the visible savepoint and its ancestors. -/
inductive Visible (name : Name) : List Savepoint → Savepoint → List Savepoint → Prop where
  | here : Visible name (⟨name, entry⟩ :: ancestors) ⟨name, entry⟩ ancestors
  | skip : s.name ≠ name → Visible name rest focus ancestors →
      Visible name (s :: rest) focus ancestors

inductive Open : State → Block → Prop where
  | active : Open (.active b) b
  | failed : Open (.failed b) b

private def finished (chain : Bool) (settings : Characteristics) : State :=
  if chain then .active {current := settings} else .idle

/-- Aborting open subtransactions restores their entry-time read-only state
before PostgreSQL chains from the outermost transaction. -/
private def outerSettings (b : Block) : Characteristics :=
  (b.savepoints.getLast?.map (·.entry)).getD b.current

/-- PostgreSQL's command tag is observable: COMMIT in a failed transaction
reports ROLLBACK. Every successful command here has empty output and uses. -/
inductive Transition (defaults : Characteristics) :
    State → TransactionStatement → State → String → List SqlType → List Parameter → Prop where
  | start : ApplyModes {current := defaults} modes b →
      Transition defaults .idle (.begin form modes) (.active b)
        (if form == .begin then "BEGIN" else "START TRANSACTION") [] []
  | alreadyActive : ApplyModes b modes next →
      Transition defaults (.active b) (.begin form modes) (.active next)
        (if form == .begin then "BEGIN" else "START TRANSACTION") [] []
  | commitIdle : Transition defaults .idle (.commit false) .idle "COMMIT" [] []
  | rollbackIdle : Transition defaults .idle (.rollback false) .idle "ROLLBACK" [] []
  | commit : Transition defaults (.active b) (.commit chain) (finished chain b.current) "COMMIT" [] []
  | commitFailed : Transition defaults (.failed b) (.commit chain)
      (finished chain (outerSettings b)) "ROLLBACK" [] []
  | rollback : Open before b → Transition defaults before (.rollback chain)
      (finished chain (outerSettings b)) "ROLLBACK" [] []
  | savepoint : NameValid name → Transition defaults (.active b) (.savepoint name)
      (.active {b with savepoints := ⟨name, b.current⟩ :: b.savepoints}) "SAVEPOINT" [] []
  | release : NameValid name → Visible name b.savepoints s older →
      Transition defaults (.active b) (.release name)
        (.active {b with current := s.entry, savepoints := older}) "RELEASE" [] []
  | rollbackTo : Open before b → NameValid name → Visible name b.savepoints s older →
      Transition defaults before (.rollbackTo name)
        (.active {b with current := s.entry, savepoints := s :: older}) "ROLLBACK" [] []

theorem empty_output_and_parameters (h : Transition defaults before cmd after tag cols uses) :
    cols = [] ∧ uses = [] := by cases h <;> exact ⟨rfl, rfl⟩

structure Certificate (defaults : Characteristics) (before : State) (cmd : TransactionStatement) where
  after : State
  tag : String
  valid : Transition defaults before cmd after tag [] []

private def applyMode (b : Block) : (mode : TransactionMode) → Except String {n // ModeStep b mode n}
  | .isolation level => do
    if h : b.current.isolation = level ∨ BeforeQuery b then return ⟨_, .isolation h⟩
    throw "isolation level cannot change inside a savepoint or after the first snapshot"
  | .readOnly value => do
    if h : value = true ∨ b.current.readOnly = false ∨ BeforeQuery b then return ⟨_, .readOnly h⟩
    throw "read-write mode cannot replace read-only inside a savepoint or after the first snapshot"
  | .deferrable _ => do
    if h : BeforeQuery b then return ⟨_, .deferrable h⟩
    throw "deferrability must be set before a snapshot or savepoint"

private def applyModes (b : Block) : (ms : List TransactionMode) → Except String {n // ApplyModes b ms n}
  | [] => .ok ⟨b, .nil⟩
  | m :: ms => do
    let ⟨mid, step⟩ ← applyMode b m
    let ⟨final, tail⟩ ← applyModes mid ms
    return ⟨final, .cons step tail⟩

private structure Focus (name : Name) (stack : List Savepoint) where
  point : Savepoint
  older : List Savepoint
  visible : Visible name stack point older

private def lookup (name : Name) : (stack : List Savepoint) → Except String (Focus name stack)
  | [] => .error s!"savepoint {name} does not exist"
  | ⟨point, entry⟩ :: rest => do
    if h : point = name then
      return ⟨⟨point, entry⟩, rest, by subst point; exact .here⟩
    else
      let f ← lookup name rest
      return ⟨f.point, f.older, .skip h f.visible⟩

private def checkedName (name : Name) : Except String (PLift (NameValid name)) :=
  if h : NameValid name then .ok ⟨h⟩ else .error "savepoint name requires 1 to 63 non-NUL UTF-8 bytes"

private def checkOpen (state : State) : Except String {b // Open state b} :=
  match state with
  | .idle => .error "command requires an explicit transaction block"
  | .active b => .ok ⟨b, .active⟩
  | .failed b => .ok ⟨b, .failed⟩

def check (defaults : Characteristics) : (before : State) → (cmd : TransactionStatement) →
    Except String (Certificate defaults before cmd)
  | .idle, .begin _ modes => do
    let ⟨_, h⟩ ← applyModes {current := defaults} modes
    return ⟨_, _, .start h⟩
  | .active b, .begin _ modes => do
    let ⟨_, h⟩ ← applyModes b modes
    return ⟨_, _, .alreadyActive h⟩
  | .idle, .commit false => return ⟨_, _, .commitIdle⟩
  | .idle, .rollback false => return ⟨_, _, .rollbackIdle⟩
  | .active _, .commit _ => return ⟨_, _, .commit⟩
  | .failed _, .commit _ => return ⟨_, _, .commitFailed⟩
  | state, .rollback _ => do
    let ⟨_, h⟩ ← checkOpen state
    return ⟨_, _, .rollback h⟩
  | .active _, .savepoint name => do return ⟨_, _, .savepoint (← checkedName name).down⟩
  | .active b, .release name => do
    let f ← lookup name b.savepoints
    return ⟨_, _, .release (← checkedName name).down f.visible⟩
  | state, .rollbackTo name => do
    let ⟨b, op⟩ ← checkOpen state
    let f ← lookup name b.savepoints
    return ⟨_, _, .rollbackTo op (← checkedName name).down f.visible⟩
  | .idle, _ => throw "command requires an explicit transaction block"
  | .failed _, _ => throw "command is not permitted in a failed transaction block"

private theorem applyMode_of_step (step : ModeStep b m n) : applyMode b m = .ok ⟨n, step⟩ := by
  cases step <;> simp_all [applyMode, pure, Except.pure]

private theorem applyModes_of_steps (h : ApplyModes b ms n) : applyModes b ms = .ok ⟨n, h⟩ := by
  induction h with
  | nil => rfl
  | cons step _ ih => simp [applyModes, applyMode_of_step step, ih, bind, Except.bind, pure, Except.pure]

private theorem lookup_of_visible (h : Visible name stack s older) :
    lookup name stack = .ok ⟨s, older, h⟩ := by
  induction h with
  | here => simp [lookup, pure, Except.pure]
  | @skip _ _ _ p diff _ ih =>
    cases p
    simp_all [lookup, bind, Except.bind, pure, Except.pure]

theorem check_complete (h : Transition defaults before cmd after tag [] []) :
    check defaults before cmd = .ok ⟨after, tag, h⟩ := by
  cases h with
  | start modes | alreadyActive modes =>
    simp [check, applyModes_of_steps modes, pure, bind, Except.bind, Except.pure]
  | commitIdle | rollbackIdle | commit | commitFailed => rfl
  | rollback op =>
    cases op <;> rfl
  | savepoint valid => simp [check, checkedName, valid, pure, bind, Except.bind, Except.pure]
  | release valid found =>
    simp [check, lookup_of_visible found, checkedName, valid, pure, bind, Except.bind, Except.pure]
  | rollbackTo op valid found =>
    cases op <;> simp [check, checkOpen, lookup_of_visible found, checkedName, valid,
      pure, bind, Except.bind, Except.pure]

end SQLean.TransactionContract
