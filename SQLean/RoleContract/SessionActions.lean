import SQLean.RoleContract.OwnerActions

/-! Symbolic role changes before the full role snapshot is available. -/
namespace SQLean.RoleContract.SessionActions
open Advanced OwnerActions

/-- The current role is a parameter of the transition. It is never
identified with a role literally named current_user or with SESSION_USER. -/
inductive SelfEdit where
  | clearPassword
  | setPassword
  | setting (change : Change)
  deriving Repr, BEq

def SelfEdit.resolve (edit : SelfEdit) (actor : Name) : Effect :=
  match edit with
  | .clearPassword => .clearPassword actor
  | .setPassword => .setPassword actor
  | .setting change => .setting actor none change

def SelfEdit.password (free : Bool) : SelfEdit :=
  if free then .clearPassword else .setPassword

theorem SelfEdit.password_resolves (free : Bool) (actor : Name) :
    (SelfEdit.password free).resolve actor = Effect.password actor free := by
  cases free <;> rfl

def SelfEdit.json : SelfEdit → Lean.Json
  | .setPassword => Lean.Json.mkObj [("kind",Lean.toJson "setOwnPassword")]
  | .clearPassword => Lean.Json.mkObj [("kind",Lean.toJson "clearOwnPassword")]
  | .setting change => Lean.Json.mkObj [("kind",Lean.toJson "ownSettings"),
      ("change",Lean.toJson change)]

/-- A complete state can choose any current identity, superuser status,
password, role memberships and prior configuration rows. -/
def SelfSound (cmd : RoleDDL) (edit : SelfEdit) : Prop :=
  ∀ (s : State) actor cfg, s.schema.currentUser ∈ s.schema.roles →
    s.lookup s.schema.currentUser = some actor → s.roles.settings = some cfg →
    Transition s actor cmd ((edit.resolve s.schema.currentUser).apply s)

abbrev SelfChange (cmd : RoleDDL) := {e : SelfEdit // SelfSound cmd e}

def implicitSelf : SchemaRole → Bool
  | .currentUser | .currentRole => true
  | _ => false

theorem selfName (h : implicitSelf ref = true) (s : State) :
    writtenReserved ref = false ∧ targetName s ref = some s.schema.currentUser := by
  cases ref <;> simp [implicitSelf,writtenReserved,targetName] at h ⊢

deriving instance DecidableEq for Change

/-- Check *both* privilege levels. RESET ALL needs the contexts of
stored entries. A database-qualified change needs database existence. -/
def self? : (cmd : RoleDDL) → roleAction cmd = none → Option (SelfChange cmd)
  | ⟨alias,.settings ⟨some ref,none,edit⟩⟩, raw => do
    if a : alias ≠ .group then
      if self : implicitSelf ref then
        let low ← setting? false edit
        let high ← setting? true edit
        if same : low.val = high.val then
          return ⟨.setting low.val,by
            intro s actor cfg _ known registered
            obtain ⟨plain,bound⟩ := selfName self s
            simp only [SelfEdit.resolve,Effect.apply,registered,Option.map_some]
            refine .settings raw a registered rfl (.current plain bound known) ?_
            cases actor.flags.contains .superuser
            · exact low.property _ _ _
            · rw [same]
              exact high.property _ _ _⟩
    none
  | ⟨alias,.declaration false ref [.password _ value]⟩,raw => do
    guard (alias ≠ .group)
    if self : implicitSelf ref then
      if safe : passwordKnown value then
        return ⟨.password (clearsPassword value),by
          intro s actor cfg present known _
          obtain ⟨plain,bound⟩ := selfName self s
          rw [SelfEdit.password_resolves,Effect.apply_password known]
          exact .declaration raw (OwnerSteps.selfPassword safe plain bound present known)⟩
    none
  | _,_ => none

/-- When the actor is known, instantiate a symbolic self edit with
that name. A new projection need not re-prove grants or password policy. -/
def bindSelf? (o : Owners.Inventory) (cmd : RoleDDL) (raw : roleAction cmd = none) :
    Option (Checked o cmd) := do
  let edit ← self? cmd raw
  return ⟨.update (edit.val.resolve o.actor),by
    intro s actor h
    have current : s.schema.currentUser = o.actor := h.current
    have known : s.lookup s.schema.currentUser = some actor := h.current.symm ▸ h.acting
    have wf := h.wellFormed
    simp only [State.wellFormed,SchemaContract.Context.wellFormed,Bool.and_eq_true] at wf
    have present := List.contains_iff_mem.mp wf.1.1.1.2.1.1.1.2
    have step := edit.property s actor h.settings present known h.registered
    rw [current] at step
    exact step⟩

/-- Only the optional, complete schemaState role list may prove an
absent name. The session roles themselves only provide positive facts. -/
def missing? (schema : Option SchemaContract.Context) (cmd : RoleDDL) : Option Name := do
  let ctx ← schema
  let n ← match cmd.edit with
    | .create n _ | .drop n _ => some n
    | _ => none
  if ctx.roles.contains n then none else some n

theorem absent (agrees : schema.all (fun c : SchemaContract.Context => decide (c.roles = roles)) = true)
    (closed : missing? schema cmd = some n) : n ∉ roles := by
  cases schema with
  | none => simp [missing?] at closed
  | some c =>
    simp at agrees
    rw [← agrees]
    cases eq : cmd.edit <;> simp [missing?,eq] at closed
    all_goals grind

/-- Every database name is open. Neither object locations nor ACLs or
membership options are inferred from the session's SET ROLE list. -/
def project (f : Session.Facts) (missing : Option Name) : Owners.Inventory :=
  { database := "", actor := f.currentUser, sessionUser := f.sessionUser,
    roles := f.superuser.map (fun (n,b) => ⟨n,b,false,false,false,[],[]⟩),
    searchPath := [], usableSchemas := [], objects := [],
    closedNames? := missing.map (fun n => [("pg_authid", n)]) }

theorem observed (f : Session.Facts) (missing : Option Name) :
    (Owners.facts (project f missing)).superuser = f.superuser := by
  simp [project,Owners.facts,List.map_map,Function.comp_def]

theorem noDatabase (f : Session.Facts) (missing : Option Name) (db : Name) :
    database? (project f missing) (some db) = none := by simp [database?,project,guard]

/-- Transport a session observation to the symbolic checker. The
completion supplies no extra evidence beyond ordinary catalog validity
and actual complete settings and membership rows. -/
def complete (h : Session.Agrees f s actor) (wf : s.wellFormed = true)
    (excluded : ∀ n, missing = some n → n ∉ s.schema.roles)
    (settings : s.roles.settings = some cfg) (edges : s.roles.memberships = some g) :
    Completion (project f missing) s actor where
  current := h.current
  session := h.session
  acting := h.acting
  known := by rw [observed]; exact h.known
  absent := by
    intro n closed _
    cases value : missing with
    | none => simp [ObjectOwnerContract.closed,project,value] at closed
    | some k =>
      simp [ObjectOwnerContract.closed,project,value] at closed
      exact excluded _ (by simp [value,closed])
  settings := cfg
  registered := settings
  graph := g
  memberships := edges
  wellFormed := wf
  connected := by simp [project]
  present := by simp [project]
  missing := by cases missing <;> simp [project,ObjectOwnerContract.closed]

/-- UtilityAccess handles read-only transactions before catalog
access. Use the successful observations for writable statements only. -/
def Sound (schema : Option SchemaContract.Context) (f : Session.Facts) (cmd : RoleDDL) (answer : Answer) : Prop :=
  f.readOnly = false ∧
  ∀ s actor cfg g, Session.Agrees f s actor → s.wellFormed = true →
    schema.all (fun c => decide (c.roles = s.schema.roles)) = true →
    s.roles.settings = some cfg → s.roles.memberships = some g →
    match answer with
    | .update effect => Transition s actor cmd (effect.apply s)
    | .reject _ => ∀ out, ¬ Transition s actor cmd out

def check? (schema : Option SchemaContract.Context) (f : Session.Facts) (cmd : RoleDDL) (raw : roleAction cmd = none) :
    Option {a : Answer // Sound schema f cmd a} := do
  if writable : f.readOnly = false then
    let missing := missing? schema cmd
    let change ← decide? (project f missing) cmd raw <|> bindSelf? (project f missing) cmd raw
    return ⟨change.val,writable,by
      intro s actor cfg g agrees wf names settings edges
      exact change.property s actor (complete agrees wf (fun _ h => absent names h) settings edges)⟩
  none

/-- A bare current actor exists and is allowed to change their own
USERSET defaults. A database qualifier must match the connected database. -/
def invalidSelfCode? (current : Option Name) : (cmd : RoleDDL) → roleAction cmd = none →
    Option { _code : String // ∀ s actor out, ¬ Transition s actor cmd out }
  | ⟨alias,.settings ⟨some ref,db,edit⟩⟩,_ => do
    guard (alias != .group && implicitSelf ref && db.all (fun n => current == some n))
    if let some ⟨code,bad⟩ := (literalError? edit).attach then
      return ⟨code,by
        intro s actor out step
        cases step with
        | settings _ _ _ _ _ update => exact literalError?.excludes bad update⟩
    none
  | _,_ => none

def invalidSelf? (current : Option Name) (cmd : RoleDDL) (raw : roleAction cmd = none) :
    Option (PLift (∀ s actor out, ¬ Transition s actor cmd out)) :=
  (invalidSelfCode? current cmd raw).map fun failure => ⟨failure.property⟩

def selfConditions := [
  "Resolve the action against the current user in a writable standalone session. Supply a complete, consistent role catalog when applying the action. Stock USERSET parameters and no external credential or utility hooks."]

def sessionConditions := [
  "The observed session identifies the current actor, role flags and transaction access mode. An omitted transaction_read_only assumes writable access. An optional schemaState closes the role names. Database names remain open. Apply the action to a complete, consistent role catalog. Locks, hooks, concurrent changes and commit are external."]

end SQLean.RoleContract.SessionActions
