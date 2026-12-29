import SQLean.DefaultPrivilegePrerequisites
import SQLean.DefaultPrivilegeContract.Json
import SQLean.SchemaContract.Json

/-! A template action can be determined before the old pg_default_acl
rows are known. Resolve role references on application and preserve
repeated owner, schema, privilege and grantee occurrences. -/
namespace SQLean.DefaultPrivilegeContract.Actions
open Advanced
open Lean (Json toJson)

def resolve (ctx : SchemaContract.Context) : SchemaRole → Option Name
  | .currentRole | .currentUser => some ctx.currentUser
  | .sessionUser => some ctx.sessionUser
  | .named n => some n
  | .publicRole => none

theorem creators (s : RoleContract.State) (cmd : DefaultPrivileges) :
    owners s cmd = (ownerRoles cmd).mapM (resolve s.schema) := by
  have eq : RoleContract.targetName s = resolve s.schema := by
    funext r
    cases r <;> rfl
  rw [owners,eq]

theorem recipients (s : RoleContract.State) (cmd : DefaultPrivileges) :
    beneficiaries s cmd = some (cmd.grantees.map (resolve s.schema)) := by
  unfold beneficiaries
  induction cmd.grantees with
  | nil => rfl
  | cons ref rest ih =>
    simp only [List.mapM_cons,ih,List.map_cons]
    cases ref <;> rfl

/-- Expand the privilege mask once. The owner of every grant in a
template is the template owner, including when the recipient is PUBLIC. -/
structure Action where
  owners : List SchemaRole
  schemas : List (Option Name)
  kind : DefaultPrivilegeKind
  edit : PrivilegeEdit
  privileges : List Name
  grantees : List SchemaRole
  deriving Repr, BEq

def action (cmd : DefaultPrivileges) (mask : List Name) : Action :=
  ⟨ownerRoles cmd,schemas cmd,cmd.kind,cmd.edit,mask,cmd.grantees⟩

def Action.apply (a : Action) (ctx : SchemaContract.Context) (r : Registry) : Option Registry := do
  let target ← a.owners.mapM (resolve ctx)
  let people := a.grantees.map (resolve ctx)
  return target.foldl (fun acc owner => a.schemas.foldl
    (fun s ns => update s a.edit a.privileges people ⟨owner,ns,a.kind⟩) acc) r

/-- The action computes the exact result of every template derivation,
including deletion of rows restored to their built-in baseline. -/
theorem computes (selected : requested cmd = some mask) (step : Valid s actor before cmd after) :
    (action cmd mask).apply s.schema before = some after := by
  obtain ⟨target,names,people,owner,_,_,_,_,rights,granted,_,_,_,out⟩ := step.choices
  rw [creators] at owner
  rw [recipients] at granted
  rw [selected] at rights
  cases granted
  cases rights
  simp [Action.apply,action,owner,out,applied]

/-- A matching full certificate also computes the role clearances and
any linked sequence inventory from the same action. -/
theorem registered (selected : requested cmd = some mask)
    (cert : Certificate contexts roles templates seqs cmd) :
    let applied := (action cmd mask).apply cert.session.schema cert.before
    applied.map (withRoles cert.session) = some (withRoles cert.session cert.after) ∧
    applied.bind (fun next => seqs.map (withSequenceDefaults next cert.session.schema)) =
      cert.afterSequences := by
  simp [computes selected cert.step,Certificate.afterSequences]

def Matches (ctx : Option SchemaContract.Context) (s : RoleContract.State)
    (actor : RoleContract.Entry) : Prop :=
  actor.name = s.schema.currentUser ∧ s.schema.wellFormed = true ∧
    ∀ named, ctx = some named → s.schema = named

/-- No constraint on previous ACL rows is needed for the template step.
Storage invariants and linked catalog consistency are checked separately
by the full registration checker. -/
structure Success (ctx : Option SchemaContract.Context) (cmd : DefaultPrivileges) where
  mask : List Name
  selected : requested cmd = some mask
  total : ∀ s actor r, Matches ctx s actor → ∃ out, Valid s actor r cmd out

def Success.effect (c : Success ctx cmd) := action cmd c.mask

theorem Success.unique (c : Success ctx cmd) (match_ : Matches ctx s actor) (r : Registry) :
    ∃ out, c.effect.apply s.schema r = some out ∧
      ∀ other, Valid s actor r cmd other ↔ other = out := by
  obtain ⟨out,step⟩ := c.total s actor r match_
  have result := computes c.selected step
  refine ⟨out,result,fun other => ⟨?_,fun h => h.symm ▸ step⟩⟩
  intro next
  exact Option.some.inj ((computes c.selected next).symm.trans result)

/-- Once concrete rows and their storage checks become available,
the symbolic action provides the missing step of a full certificate. -/
def Success.complete (c : Success ctx cmd) (agree : Matches ctx s actor)
    (bound : s.lookup s.schema.currentUser = some actor)
    (input : legal s before = true)
    (seqs : Option SequenceContract.Inventory)
    (linked : seqs.all (coherent before s.schema) = true)
    (result : c.effect.apply s.schema before = some after)
    (output : legal (withRoles s after) after = true) :
    Certificate (some s.schema) (some s.roles) (some before) seqs cmd where
  session := s
  schemaSupplied := rfl
  rolesSupplied := rfl
  before := before
  supplied := rfl
  input := input
  actor := actor
  bound := bound
  sequenceInput := linked
  after := after
  step := by
    obtain ⟨_,seen,unique⟩ := c.unique agree before
    exact (unique after).mpr (Option.some.inj (result.symm.trans seen))
  output := output

def global? (prior : DefaultPrivilegePrerequisites.Report source cmd) :
    Option (Success none cmd) := do
  let ⟨mask,selected⟩ ← (requested cmd).attach
  if own : prior.own then
    return ⟨mask,selected,by
      intro s actor r agree
      have wf := agree.2.1
      simp only [SchemaContract.Context.wellFormed,Bool.and_eq_true] at wf
      exact prior.transition own s actor r agree.1 wf.1.1.1.2⟩
  none

inductive Decision (ctx : SchemaContract.Context) (cmd : DefaultPrivileges) where
  | change (c : Success (some ctx) cmd)
  | reject (state : String) (proof : ∀ s actor r out, Matches (some ctx) s actor →
      ¬ Valid s actor r cmd out)

/-- In order to return an error here its failing test must be a
necessary condition of *every* transition, independent of the ACL. -/
private def need {ctx : SchemaContract.Context} {cmd : DefaultPrivileges}
    (code : String) (p : Prop) [Decidable p]
    (necessary : ∀ s actor r out, Matches (some ctx) s actor → Valid s actor r cmd out → p) :
    Except (Option (Decision ctx cmd)) (PLift p) :=
  if h : p then .ok ⟨h⟩
  else .error (some (.reject code (fun s actor r out a step => h (necessary s actor r out a step))))

private def resolveNames (ctx : SchemaContract.Context) (cmd : DefaultPrivileges) :
    Except (Option (Decision ctx cmd)) (Success (some ctx) cmd) := do
  unless ctx.wellFormed do throw none
  let some ⟨target,ownersEq⟩ := ((ownerRoles cmd).mapM (resolve ctx)).attach | throw none
  let some ⟨mask,selected⟩ := (requested cmd).attach | throw none
  let people := cmd.grantees.map (resolve ctx)
  let ⟨good⟩ ← (if h : scopesOK cmd = true ∧ people ≠ [] then pure (PLift.up h) else throw none)
  let ⟨present⟩ ← need "42704" (target.all ctx.roles.contains = true) (by
    intro s actor r out agree step
    obtain ⟨_,_,_,bound,found,_⟩ := step.choices
    rw [creators,agree.2.2 ctx rfl,ownersEq] at bound
    rw [agree.2.2 ctx rfl] at found
    cases bound
    exact found)
  let ⟨known⟩ ← need "42704" (people.all (Option.all ctx.roles.contains) = true) (by
    intro s actor r out agree step
    obtain ⟨_,_,_,_,_,_,_,_,_,bound,_,found,_⟩ := step.choices
    rw [recipients,agree.2.2 ctx rfl] at bound
    rw [agree.2.2 ctx rfl] at found
    cases bound
    exact found)
  -- Another owner can require inherited rights. SET ROLE alone is insufficient.
  let ⟨self⟩ ← (if h : ∀ n ∈ target, n = ctx.currentUser then pure (PLift.up h) else throw none)
  let ⟨visible⟩ ← need "3F000"
      ((schemas cmd).all (fun ns => ns.all (fun n => ctx.namespaces.any (·.name == n))) = true) (by
    intro s actor r out agree step
    obtain ⟨_,_,_,_,_,_,found,_⟩ := step.choices
    rw [agree.2.2 ctx rfl] at found
    exact found)
  let ⟨global⟩ ← need "0LP01" (cmd.kind ≠ .schemas ∨ schemas cmd = [none]) (by
    intro s actor r out _ step
    obtain ⟨_,_,_,_,_,_,_,databaseWide,_⟩ := step.choices
    exact databaseWide)
  let ⟨permitted⟩ ← need "0LP01" (cmd.edit ≠ .grant true ∨ none ∉ people) (by
    intro s actor r out agree step
    obtain ⟨_,_,_,_,_,_,_,_,_,bound,_,_,allowed,_⟩ := step.choices
    rw [recipients,agree.2.2 ctx rfl] at bound
    cases bound
    exact allowed)
  return ⟨mask,selected,by
    intro s actor r agree
    have same := agree.2.2 ctx rfl
    refine ⟨applied r cmd target mask people,good.1,?_⟩
    refine ⟨target,mask,people,?_,?_,?_,?_,global,selected,?_,good.2,?_,permitted,rfl⟩
    · rw [creators,same,ownersEq]
    · rw [same]; exact present
    · apply List.all_eq_true.mpr
      intro n mem
      simp [DatabaseContract.canOwn,agree.1,same,self n mem]
    · rw [same]; exact visible
    · rw [recipients,same]
    · rw [same]; exact known⟩

def named? (ctx : SchemaContract.Context) (cmd : DefaultPrivileges) : Option (Decision ctx cmd) :=
  match resolveNames ctx cmd with
  | .ok c => some (.change c)
  | .error result => result

/-- A schema-only registration closes names. No other registration may
be displaced, including partial ACL and role catalogs. -/
def namesOnly (source : String) : Bool := Id.run do
  let some fields := ((Json.parse source).bind Json.getObj?).toOption | return false
  return fields.get? "tables" == some (.arr #[]) && fields.contains "schemaState" &&
    fields.toList.all fun (k,v) => k == "tables" || k == "schemaState" ||
      (k == "rawModeVariables" && v == Json.arr #[])

private def principal : SchemaRole → Json
  | .currentUser | .currentRole => toJson "current"
  | .sessionUser => toJson "session"
  | .publicRole => toJson "public"
  | .named n => Json.mkObj [("name",toJson n)]

private def op : PrivilegeEdit → Json
  | .grant opt => Json.mkObj [("operation",toJson "grant"),("grantOption",toJson opt)]
  | .revoke opt cascade => Json.mkObj [("operation",toJson "revoke"),
      ("optionOnly",toJson opt),("cascade",toJson cascade)]

def Action.json (a : Action) : Json :=
  Json.mkObj [("owners",toJson (a.owners.map principal)),("schemas",toJson a.schemas),
    ("kind",toJson a.kind),("edit",op a.edit),("privileges",toJson a.privileges),
    ("grantees",toJson (a.grantees.map principal))]

def conditions := [
  "Apply the default privilege action to a consistent owner-issued template registry in a writable session. An explicit schemaState supplies all role and schema names.",
  "Recompute role dependency clearance and any linked sequence defaults from the resulting registry. Concurrent changes, event triggers, hooks and commit are external."]

end SQLean.DefaultPrivilegeContract.Actions
