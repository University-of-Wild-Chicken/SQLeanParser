import SQLean.RoleContract.SessionActions

/-! Database-qualified defaults. Current database, database ownership,
and role privileges are distinct observations. -/
namespace SQLean.RoleContract.DatabaseActions
open Advanced Owners OwnerActions SessionActions

/-- Database ownership can be established from the owner row and
effective usage. A SET-only edge cannot satisfy this condition. -/
structure Aligned (o : Inventory) (s : State) (actor : Entry) extends
    completion : Completion o s actor where
  owners : ∀ row ∈ o.objects, row.catalog = "pg_database" →
    databaseRoleOwner? s row.name = some row.owner
  usage : ∀ r ∈ o.roles, actor.flags.contains .superuser = false →
    r.inherited = (graph.closure s.schema.currentUser (·.inheritRole)).contains r.name

def visibleOwner? (o : Inventory) (name : Name) : Option Bool := do
  let row ← o.objects.find? (fun r => r.catalog == "pg_database" && r.name == name)
  if row.owner == o.actor then return true
  let role ← o.roles.find? (·.name == row.owner)
  return role.inherited

theorem agrees (h : Aligned o s actor) (low : actorFlag o = some false)
    (observed : visibleOwner? o name = some b) :
    databaseRoleAccess? s name = some b := by
  cases row : o.objects.find? (fun r => r.catalog == "pg_database" && r.name == name) with
  | none => simp [visibleOwner?,row] at observed
  | some db =>
    have hit := List.find?_some row
    have ⟨dbrow,same⟩ := (Bool.and_eq_true _ _).mp hit
    have known := h.owners db (List.mem_of_find?_eq_some row) (eq_of_beq dbrow)
    rw [eq_of_beq same] at known
    by_cases direct : o.actor = db.owner
    · simp [visibleOwner?,row,direct] at observed
      simp [databaseRoleAccess?,known,h.current,facts,direct,observed]
    have other := Ne.symm direct
    cases found : o.roles.find? (·.name == db.owner) with
    | none => simp [visibleOwner?,row,other,found] at observed
    | some role =>
      have hit := List.find?_some found
      have title := eq_of_beq hit
      have usage := h.usage role (List.mem_of_find?_eq_some found) (h.completion.flag low)
      simp [visibleOwner?,row,other,found] at observed
      simp [databaseRoleAccess?,known,h.current,facts,direct,h.memberships,← observed,usage,title]

/-- Once ownership is observed and the actor is ordinary, the
projection both implies and is required for database-wide scope. -/
theorem authority_iff (h : Aligned o s actor) (low : actorFlag o = some false)
    (observed : visibleOwner? o name = some b) :
    SettingScope s actor (some name) none role ↔ b = true ∧ role = none := by
  have access := agrees h low observed
  constructor
  · intro scope
    cases scope with
    | all super => rw [h.completion.flag low] at super; contradiction
    | database owns => exact ⟨Option.some.inj (access.symm.trans owns),rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .database access

def Sound (o : Inventory) (cmd : RoleDDL) (answer : Answer) : Prop :=
  ∀ s actor, Aligned o s actor → match answer with
    | .update effect => Transition s actor cmd (effect.apply s)
    | .reject _ => ∀ out, ¬ Transition s actor cmd out

/-- Only needed after the ordinary superuser branch. A missing
database precedes the ownership test and any GUC validation. -/
def check? (o : Inventory) : (cmd : RoleDDL) → roleAction cmd = none →
    Option {a : Answer // Sound o cmd a}
  | ⟨alias,.settings ⟨none,some name,edit⟩⟩,raw => do
    if allowed : alias ≠ .group then
      if low : actorFlag o = some false then
        let rows := o.objects.filter (fun r => r.catalog == "pg_database" && r.name == name)
        guard (rows.length ≤ 1 && rows.all (·.schema.isNone))
        match found : database? o (some name) with
        | none => none
        | some false =>
          return ⟨.reject "3D000",by
            intro s actor h out step
            cases step with
            | settings _ _ cfg db _ _ =>
              rw [h.registered] at cfg
              cases cfg
              have missing := h.completion.database found
              exact Bool.false_ne_true (missing.symm.trans db)⟩
        | some true =>
          match observed : visibleOwner? o name with
          | none => none
          | some false =>
            return ⟨.reject "42501",by
              intro s actor h out step
              cases step with
              | settings _ _ _ _ scope _ =>
                exact Bool.false_ne_true ((authority_iff h low observed).mp scope).1⟩
          | some true =>
            if let some ⟨code,bad⟩ := (literalError? edit).attach then
              return ⟨.reject code,by
                intro s actor _ out step
                cases step with
                | settings _ _ _ _ _ update => exact literalError?.excludes bad update⟩
            let change ← setting? false edit
            return ⟨.update (.setting none name change.val),by
              intro s actor h
              simp only [Effect.apply,h.registered,Option.map_some]
              refine .settings raw allowed h.registered (h.completion.database found)
                ((authority_iff h low observed).mpr ⟨rfl,rfl⟩) ?_
              rw [h.completion.flag low]
              exact change.property _ _ _⟩
    none
  | _,_ => none

/-- Supplying the connected database is positive evidence for that
one name. It closes no other names or permissions. -/
def connected (f : Session.Facts) (name : Name) : Inventory :=
  {project f none with database := name}

def withDatabase (f : Session.Facts) (name : Name) (cmd : RoleDDL) (a : Answer) : Prop :=
  f.readOnly = false ∧
  ∀ s actor cfg g, Session.Agrees f s actor → s.wellFormed = true →
    s.roles.settings = some cfg → s.roles.memberships = some g → name ∈ cfg.databases →
    match a with
    | .update effect => Transition s actor cmd (effect.apply s)
    | .reject _ => ∀ out, ¬ Transition s actor cmd out

def session? (f : Session.Facts) (name : Name) (cmd : RoleDDL) (raw : roleAction cmd = none) :
    Option {a : Answer // withDatabase f name cmd a} := do
  let .settings ⟨_,some target,_⟩ := cmd.edit | none
  guard (target == name)
  if writable : f.readOnly = false then
    let decision ← decide? (connected f name) cmd raw
    return ⟨decision.val,writable,by
      intro s actor cfg g ok wf registered graph present
      let h := complete (missing := none) ok wf (by simp) registered graph
      exact decision.property s actor {h with connected := fun _ => present}⟩
  none

/-- A personal edit does not require the name of the current user. -/
def Personal (name : Name) (cmd : RoleDDL) (change : Change) : Prop :=
  ∀ (s : State) actor cfg, s.lookup s.schema.currentUser = some actor →
    s.roles.settings = some cfg → name ∈ cfg.databases →
    Transition s actor cmd ((Effect.setting s.schema.currentUser name change).apply s)

def personal? (name : Name) : (cmd : RoleDDL) → roleAction cmd = none →
    Option {c : Change // Personal name cmd c}
  | ⟨alias,.settings ⟨some ref,some db,edit⟩⟩,raw => do
    if valid : alias ≠ .group then
      if self : implicitSelf ref then
        if selected : db = name then
          let low ← setting? false edit
          let high ← setting? true edit
          if same : low.val = high.val then
            return ⟨low.val,by
              intro s actor cfg known registered present
              obtain ⟨plain,bound⟩ := selfName self s
              subst db
              simp only [Effect.apply,registered,Option.map_some]
              refine .settings raw valid registered (by simp [present]) (.current plain bound known) ?_
              cases actor.flags.contains .superuser
              · exact low.property _ _ _
              · rw [same]
                exact high.property _ _ _⟩
    none
  | _,_ => none

def ownerConditions := OwnerActions.conditions ++ [
  "The pg_database owner and effective inherited role usage agree with the complete database and membership inventories."]

def connectedConditions := [
  "currentDatabase identifies a known database. No other names are closed. Use a complete, consistent role and settings catalog in a writable session with stock parameters and no external hooks."]

end SQLean.RoleContract.DatabaseActions
