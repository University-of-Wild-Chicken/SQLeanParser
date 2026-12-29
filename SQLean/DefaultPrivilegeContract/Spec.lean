import SQLean.SequenceContract.Spec
import SQLean.PrivilegeContract.Spec

namespace SQLean.DefaultPrivilegeContract
open Advanced
def profileName := "sqlean-pg16-default-privileges-v0.1"

structure Key where
  owner : Name
  schema : Option Name
  kind : DefaultPrivilegeKind
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The grantor of every pg_default_acl item is its template owner. -/
structure Right where
  grantee : Option Name
  privilege : Name
  grantable : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure Template where
  key : Key
  acl : List Right
  deriving Repr, BEq, DecidableEq, Inhabited

structure Registry where
  database : Name
  rows : List Template
  /-- Role clearance for object dependencies other than this database's
  pg_default_acl objects. Membership dependencies are described by roleCatalog. -/
  externalObjectClear : List Name
  deriving Repr, BEq, DecidableEq, Inhabited

def rights : DefaultPrivilegeKind → List Name
  | .tables => PrivilegeContract.mask .table | .sequences => PrivilegeContract.mask .sequence
  | .schemas => PrivilegeContract.mask .schema | .types => PrivilegeContract.mask .typeName
  | .routines => ["execute"]

def baseline (k : Key) : List Right :=
  if k.schema.isSome then []
  else (rights k.kind).map (fun n => ⟨some k.owner,n,false⟩) ++ match k.kind with
    | .routines => [⟨none,"execute",false⟩] | .types => [⟨none,"usage",false⟩] | _ => []

def sameSet [BEq α] (a b : List α) := a.all b.contains && b.all a.contains

def free (r : Registry) := r.externalObjectClear.filter fun role =>
  !r.rows.any (fun t => t.key.owner == role || t.acl.any (·.grantee == some role))

def sequenceClear (r : Registry) (actor : Name) (names : List Name) :=
  names.filter fun ns => !r.rows.any (fun t => t.key.owner == actor && t.key.kind == .sequences &&
    (t.key.schema.isNone || t.key.schema == some ns))

def coherent (r : Registry) (ctx : SchemaContract.Context) (seqs : SequenceContract.Inventory) :=
  seqs.actor == ctx.currentUser && sameSet seqs.defaultAclSchemas (sequenceClear r seqs.actor (ctx.namespaces.map (·.name)))

def withSequenceDefaults (r : Registry) (ctx : SchemaContract.Context) (s : SequenceContract.Inventory) : SequenceContract.Inventory :=
  {s with defaultAclSchemas := sequenceClear r s.actor (ctx.namespaces.map (·.name))}

def legal (s : RoleContract.State) (r : Registry) : Bool := Id.run do
  let known := s.schema.roles.contains
  let namespaces := s.schema.namespaces.map (·.name)
  return s.wellFormed && SchemaContract.catalogName r.database && r.externalObjectClear.Nodup &&
    r.externalObjectClear.all known && s.roles.settings.all (fun cfg => cfg.databaseInfo.all (·.current == r.database)) &&
    s.roles.memberships.any (fun g => sameSet g.objectClear (free r)) && (r.rows.map (·.key)).Nodup &&
    r.rows.all (fun t => known t.key.owner && t.key.schema.all namespaces.contains &&
      (t.key.kind != .schemas || t.key.schema.isNone) && !sameSet (baseline t.key) t.acl &&
      (t.acl.map (fun a => (a.grantee,a.privilege))).Nodup && t.acl.all (fun a =>
        a.grantee.all known && (!a.grantable || a.grantee.isSome) && (rights t.key.kind).contains a.privilege))

/-- Creating a sequence establishes a non-template dependency on the actor.
The role's previous external clearance is no longer available to later revokes. -/
def afterSequence (r : Registry) (before after : SequenceContract.State) : Registry :=
  if before.types.relations == after.types.relations then r
  else {r with externalObjectClear := r.externalObjectClear.filter (· != before.sequences.actor)}

structure SequenceLink (r : Registry) (before after : SequenceContract.State) : Prop where
  input : legal before.roles r = true
  clearance : coherent r before.roles.schema before.sequences = true
  output : legal after.roles (afterSequence r before after) = true
  successor : coherent (afterSequence r before after) after.roles.schema after.sequences = true

def scopesOK (cmd : DefaultPrivileges) :=
  (cmd.scopes.map (fun s => s matches .roles _)).Nodup &&
    cmd.scopes.all (fun s => match s with | .roles xs => !xs.isEmpty | .schemas xs => !xs.isEmpty)

def ownerRoles (cmd : DefaultPrivileges) : List SchemaRole :=
  let opt := cmd.scopes.findSome? (fun clause => match clause with | .roles xs => some xs | _ => none)
  opt.getD [.currentUser]

def owners (s : RoleContract.State) (cmd : DefaultPrivileges) : Option (List Name) :=
  (ownerRoles cmd).mapM (RoleContract.targetName s)

def schemas (cmd : DefaultPrivileges) : List (Option Name) :=
  let ns := cmd.scopes.findSome? (fun clause => match clause with | .schemas xs => some xs | _ => none)
  (ns.map (List.map some)).getD [none]

def beneficiary (s : RoleContract.State) : SchemaRole → Option (Option Name)
  | .publicRole => some none
  | r => (RoleContract.targetName s r).map some

def beneficiaries (s : RoleContract.State) (cmd : DefaultPrivileges) : Option (List (Option Name)) :=
  cmd.grantees.mapM (beneficiary s)

def requested (cmd : DefaultPrivileges) : Option (List Name) := do
  let mask := rights cmd.kind
  match cmd.privileges with
  | .all [] => return mask
  | .all _ => none
  | .listed xs =>
    guard (!xs.isEmpty && xs.all (fun a => a.columns.isEmpty && (a.name == "rule" || mask.contains a.name)))
    return (xs.map (·.name)).filter (· != "rule")

def applyRight (edit : PrivilegeEdit) (acl : List Right) (grantee : Option Name) (p : Name) : List Right :=
  let target := fun (a : Right) => a.grantee == grantee && a.privilege == p
  match edit with
  | .grant w => if acl.any target then acl.map (fun x => if target x then {x with grantable := w || x.grantable} else x)
    else acl ++ [⟨grantee,p,w⟩]
  | .revoke true _ => acl.map (fun x => if target x then {x with grantable := false} else x)
  | .revoke false _ => acl.filter (fun x => !target x)

def update (r : Registry) (edit : PrivilegeEdit) (names : List Name) (recipients : List (Option Name)) (k : Key) : Registry :=
  let old := r.rows.find? (·.key == k)
  let acl := (old.map (·.acl)).getD (baseline k)
  let after := recipients.foldl (fun a target => names.foldl (fun b n => applyRight edit b target n) a) acl
  let rows := if sameSet after (baseline k) then r.rows.filter (·.key != k)
    else if old.isSome then r.rows.map (fun t => if t.key == k then {t with acl := after} else t)
    else r.rows ++ [⟨k,after⟩]
  {r with rows}

def applied (r : Registry) (cmd : DefaultPrivileges) (creators : List Name) (names : List Name) (recipients : List (Option Name)) :=
  creators.foldl (fun acc owner => (schemas cmd).foldl (fun s ns => update s cmd.edit names recipients ⟨owner,ns,cmd.kind⟩) acc) r

def withRoles (s : RoleContract.State) (r : Registry) : RoleContract.State :=
  match s.roles.memberships with
  | none => s
  | some old =>
    let g := {old with objectClear := free r}
    {s with roles := {s.roles with memberships := some g, entries := s.roles.entries.map fun e => {e with dropClear := g.clear e.name}}}

structure Valid (s : RoleContract.State) (actor : RoleContract.Entry) (r : Registry) (cmd : DefaultPrivileges)
    (out : Registry) : Prop where
  scopes : scopesOK cmd = true
  choices : ∃ creatorList names recipients,
    owners s cmd = some creatorList ∧ creatorList.all s.schema.roles.contains = true ∧
    creatorList.all (DatabaseContract.canOwn s actor) = true ∧
    (schemas cmd).all (fun ns => ns.all (fun n => s.schema.namespaces.any (·.name == n))) = true ∧
    (cmd.kind ≠ .schemas ∨ schemas cmd = [none]) ∧ requested cmd = some names ∧
    beneficiaries s cmd = some recipients ∧ recipients ≠ [] ∧ recipients.all (Option.all s.schema.roles.contains) = true ∧
    (cmd.edit ≠ .grant true ∨ none ∉ recipients) ∧ out = applied r cmd creatorList names recipients

structure Certificate (schemas : Option SchemaContract.Context) (roles : Option RoleContract.Catalog)
    (registry : Option Registry) (sequenceState : Option SequenceContract.Inventory) (cmd : DefaultPrivileges) where
  session : RoleContract.State
  schemaSupplied : schemas = some session.schema
  rolesSupplied : roles = some session.roles
  before : Registry
  supplied : registry = some before
  input : legal session before = true
  actor : RoleContract.Entry
  bound : session.lookup session.schema.currentUser = some actor
  sequenceInput : sequenceState.all (coherent before session.schema) = true
  after : Registry
  step : Valid session actor before cmd after
  output : legal (withRoles session after) after = true

def Certificate.afterSequences {schemas : Option SchemaContract.Context} {roles : Option RoleContract.Catalog}
    {registry : Option Registry} {seqs : Option SequenceContract.Inventory} {cmd : DefaultPrivileges}
    (c : Certificate schemas roles registry seqs cmd) : Option SequenceContract.Inventory :=
  (seqs : Option SequenceContract.Inventory).map (withSequenceDefaults c.after c.session.schema)

/-- Duplicate scope options, an inadmissible privilege mask or a schema
filter on schema defaults all prevent a transition independently of
which lookup would be the first server error. -/
inductive Defect where
  | scope | privilege | namespace
  deriving Repr, BEq

def defect? (cmd : DefaultPrivileges) : Option Defect :=
  if !scopesOK cmd then some .scope
  else if (requested cmd).isNone then some .privilege
  else if cmd.kind = .schemas ∧ schemas cmd ≠ [none] then some .namespace
  else none

theorem defect_excludes_certificate (bad : defect? cmd = some issue)
    (cert : Certificate contexts roles templates seqs cmd) : False := by
  obtain ⟨_,_,_,_,_,_,_,global,mask,_⟩ := cert.step.choices
  have ok : defect? cmd = none := by
    rcases global with h | h <;> simp [defect?,cert.step.scopes,mask,h]
  rw [ok] at bad
  contradiction

private def current : SchemaRole → Bool
  | .currentRole | .currentUser => true
  | _ => false

/-- A global template for the current role and only that role as a
recipient. Its transition exists independently of the old ACL. The
actual successor and dependency clearance still use the supplied rows. -/
def selfTemplate (cmd : DefaultPrivileges) : Bool :=
  scopesOK cmd && schemas cmd == [none] && (ownerRoles cmd).all current &&
  !cmd.grantees.isEmpty && cmd.grantees.all current && (requested cmd).isSome

private theorem resolveCurrent (f : SchemaRole → Option α) (x : α)
    (user : f .currentUser = some x) (role : f .currentRole = some x)
    (roles : List SchemaRole) (ok : roles.all current = true) :
    roles.mapM f = some (roles.map fun _ => x) := by
  induction roles with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have found : f head = some x := by
      have valid := ok.1
      cases head <;> simp [current] at valid <;> assumption
    simp [List.mapM_cons,found,ih ok.2]

private theorem repeated (roles : List SchemaRole) (x : α) (p : α → Bool) (ok : p x = true) :
    (roles.map fun _ => x).all p = true := by
  induction roles <;> simp_all

theorem selfTemplate_step (ok : selfTemplate cmd = true) (s : RoleContract.State)
    (actor : RoleContract.Entry) (registry : Registry) (identity : actor.name = s.schema.currentUser)
    (known : s.schema.roles.contains s.schema.currentUser = true) :
    ∃ after, Valid s actor registry cmd after := by
  simp only [selfTemplate,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨scope,ns⟩,creator⟩,nonempty⟩,recipient⟩,present⟩ := ok
  have global : schemas cmd = [none] := eq_of_beq ns
  have nonempty' : cmd.grantees ≠ [] := by intro h; simp [h] at nonempty
  have auth : DatabaseContract.canOwn s actor s.schema.currentUser = true := by
    simp [DatabaseContract.canOwn,identity]
  let creators := (ownerRoles cmd).map fun _ => s.schema.currentUser
  let recipients := cmd.grantees.map fun _ => some s.schema.currentUser
  have ownerEq : owners s cmd = some creators :=
    resolveCurrent (RoleContract.targetName s) _ rfl rfl _ creator
  have recipientEq : beneficiaries s cmd = some recipients :=
    resolveCurrent (beneficiary s) _ rfl rfl _ recipient
  cases mask : requested cmd with
  | none => simp [mask] at present
  | some privileges =>
    refine ⟨applied registry cmd creators privileges recipients,scope,?_⟩
    refine ⟨creators,privileges,recipients,ownerEq,?_,?_,?_,.inr global,mask,recipientEq,?_,?_,.inr ?_,rfl⟩
    · exact repeated _ _ _ known
    · exact repeated _ _ _ auth
    · rw [global]; rfl
    · simp [recipients,nonempty']
    · exact repeated _ _ _ known
    · simp [recipients]

end SQLean.DefaultPrivilegeContract
