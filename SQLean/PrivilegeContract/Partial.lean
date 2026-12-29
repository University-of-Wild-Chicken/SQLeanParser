import SQLean.PrivilegeContract.Checker
import SQLean.CatalogObjectContract.Lookup

/-! Privilege checks before PostgreSQL opens the ACL. An ownership
inventory does not enumerate every object or role. Absence is evidence
only at a closed key. Never skip an earlier indeterminate lookup. -/
namespace SQLean.PrivilegeContract.Partial
open Advanced

abbrev Inventory := ObjectOwnerContract.State

inductive Probe where
  | grantor (role : SchemaRole)
  | object (kind : PrivilegeObjectKind) (ref : ConstraintRef)
  | namespaceUse (name : Name)
  | recipient (role : SchemaRole)
  | rights
  | firstKind

def subjects : PrivilegeTargets → List Probe
  | .objects k refs => refs.map (Probe.object k)
  | .inSchemas _ names => names.map Probe.namespaceUse

def probes (cmd : ObjectPrivileges) : List Probe :=
  cmd.grantor.toList.map Probe.grantor ++ subjects cmd.targets ++
    cmd.grantees.map Probe.recipient ++ [.rights,.firstKind]

/-- A necessary condition of an ACL transition at each stage. -/
def Probe.permitted (s : State) (cmd : ObjectPrivileges) : Probe → Bool
  | .grantor ref => grantee s ref == some (some s.currentUser)
  | .object k ref => (grantTarget s k ref).isSome
  | .namespaceUse n => s.usableSchemas.contains n
  | .recipient ref => (grantee s ref).isSome
  | .rights => (maskError cmd).isNone
  | .firstKind => (targets s cmd.targets).isSome

private theorem all_resolved {xs : List α} {f : α → Option β}
    (h : xs.mapM f = some ys) : ∀ x ∈ xs, (f x).isSome = true := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases e : f x <;> simp [List.mapM_cons,e] at h
    cases tail : xs.mapM f <;> simp [tail] at h
    intro z mem
    rcases List.mem_cons.mp mem with eq | rest
    · simp [eq,e]
    exact ih tail z rest

theorem necessary {s cmd out} (proof : Valid s cmd out) :
    ∀ p ∈ probes cmd, p.permitted s cmd = true := by
  obtain ⟨_,_,found,writes,issuer,_⟩ := proof.transition
  intro p mem
  simp only [probes,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with ((given | target) | recipient) | (rfl | rfl)
  · obtain ⟨ref,hr,rfl⟩ := List.mem_map.mp given
    cases e : cmd.grantor <;> simp [e] at hr issuer
    subst ref
    simpa [Probe.permitted] using issuer
  · cases e : cmd.targets with
    | objects k refs =>
      rw [e] at found target
      obtain ⟨ref,hr,rfl⟩ := List.mem_map.mp target
      cases h : refs.isEmpty <;> simp [targets,h] at found
      exact all_resolved found _ hr
    | inSchemas sequences schemas =>
      rw [e] at found target
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp target
      cases h : schemas.all s.usableSchemas.contains
      · simp [targets,h,guard] at found; contradiction
      · exact List.all_eq_true.mp h n hn
  · obtain ⟨ref,hr,rfl⟩ := List.mem_map.mp recipient
    cases h : cmd.grantees.mapM (grantee s) with
    | none => simp [edits,found,h] at writes
    | some _ => exact all_resolved h _ hr
  · simp [Probe.permitted,proof.maskOK]
  · simp [Probe.permitted,found]

inductive Answer where
  | pass
  | stop (sqlstate : String)
  | unknown
  deriving DecidableEq, Repr, BEq

private def role (o : Inventory) (issuer : Bool) (ref : SchemaRole) : Answer :=
  let compare (n : Name) := if issuer && n != o.actor then Answer.stop "0A000" else .pass
  match ref with
  | .publicRole => if issuer then .stop "42704" else .pass
  | .currentRole | .currentUser => .pass
  | .sessionUser => compare o.sessionUser
  | .named name =>
    if (o.roles.map (·.name)).contains name then compare name
    else if ObjectOwnerContract.closed o "pg_authid" name then .stop "42704"
    else .unknown

def usable (o : Inventory) (n : Name) : Answer :=
  if n == "pg_temp" || n.startsWith "pg_temp_" then .unknown
  else if o.usableSchemas.contains n then .pass
  else if o.objects.any (fun a => a.catalog == "pg_namespace" && a.name == n) then .stop "42501"
  else if ObjectOwnerContract.closed o "pg_namespace" n then .stop "3F000"
  else .unknown

def accessStatus (o : Inventory) (r : ConstraintRef) : Answer :=
  if r.database.any (· != o.database) then .stop "0A000"
  else r.schema.map (usable o) |>.getD .pass

def target (o : Inventory) (k : PrivilegeObjectKind) (r : ConstraintRef) :=
  ObjectOwnerContract.lookup o (catalogOf k) (namespaced k)
    (r.database.toList ++ r.schema.toList ++ [r.name]) (fun _ => true)

def missingCode : PrivilegeObjectKind → String
  | .schema => "3F000"
  | .database => "3D000"
  | .table | .sequence => "42P01"
  | _ => "42704"

def objectProbe (o : Inventory) (k : PrivilegeObjectKind) (r : ConstraintRef) : Answer :=
  if (k == .schema && (r.name == "pg_temp" || r.name.startsWith "pg_temp_")) ||
      (r.schema.isSome && !namespaced k) || (r.database.isSome && r.schema.isNone) then .unknown
  else match accessStatus o r with
    | .stop code => .stop code
    | .unknown => .unknown
    | .pass =>
      if !ObjectOwnerContract.closed o (catalogOf k) r.name then .unknown
      else if (target o k r).isSome then .pass
      else if k == .database && r.name == o.database then .unknown
      else .stop (missingCode k)

/-- A physical name can resolve before PostgreSQL checks the specific
object class. Only the first object is examined here. Even an occupied
second object could follow an earlier privilege or column failure. -/
def mismatch (k : PrivilegeObjectKind) (obj : ObjectOwnerContract.Object) : Bool :=
  match k with
  | .domain => ["b","c","e","p","r","m"].contains obj.kind
  | .sequence => ["r","p","v","m","f"].contains obj.kind
  | _ => false

def inspectKind (o : Inventory) : PrivilegeTargets → Answer
  | .objects k (ref::_) =>
    if ObjectOwnerContract.closed o (catalogOf k) ref.name &&
        (target o k ref).any (mismatch k) then .stop "42809" else .unknown
  | _ => .unknown

def Probe.inspect (o : Inventory) (cmd : ObjectPrivileges) : Probe → Answer
  | .grantor ref => role o true ref
  | .recipient ref => role o false ref
  | .object k ref => objectProbe o k ref
  | .namespaceUse n => usable o n
  | .rights => ((maskError cmd).map Answer.stop).getD .pass
  | .firstKind => inspectKind o cmd.targets

/-- Observations on the full ACL state. Role rows need not cover all
roles. At a closed catalog key a resolved target must have a matching
physical object. This omits ACLs, columns, grants and grant options. -/
structure Agrees (o : Inventory) (s : State) : Prop where
  current : s.currentUser = o.actor
  session : s.sessionUser = o.sessionUser
  roleName : ∀ n, ObjectOwnerContract.closed o "pg_authid" n = true →
    n ∈ s.roles → n ∈ o.roles.map (·.name)
  usableSchemas : s.usableSchemas = o.usableSchemas
  database : s.database = o.database
  hit : ∀ k r obj, ObjectOwnerContract.closed o (catalogOf k) r.name = true →
    grantTarget s k r = some obj → ∃ physical, target o k r = some physical ∧ mismatch k physical = false

private theorem role_denied (a : Agrees o s) (issuer : Bool) (ref : SchemaRole)
    (rejected : role o issuer ref = .stop code) :
    (if issuer then grantee s ref == some (some s.currentUser) else (grantee s ref).isSome) = false := by
  cases ref with
  | named n =>
    cases listed : (o.roles.map (·.name)).contains n with
    | true =>
      simp at listed
      cases issuer <;> simp [role,listed] at rejected
      by_cases same : n = o.actor
      · simp [same] at rejected
      by_cases present : n ∈ s.roles <;> simp [grantee,a.current,present,same]
    | false =>
      simp only [role,listed,Bool.false_eq_true,ite_false] at rejected
      cases h : ObjectOwnerContract.closed o "pg_authid" n <;> simp [h] at rejected
      have missing : n ∉ s.roles := fun known => by
        have := a.roleName n h known
        simp [this] at listed
      simp [grantee,missing]
  | sessionUser =>
    cases issuer <;> simp [role] at rejected
    split at rejected <;> simp_all [grantee,a.current,a.session]
  | _ => cases issuer <;> simp_all [role,grantee]

private theorem noUsage (h : usable o n = .stop code) : o.usableSchemas.contains n = false := by
  cases known : o.usableSchemas.contains n
  · rfl
  simp at known
  simp [usable,known] at h
  split at h <;> contradiction

private theorem inaccessible (a : Agrees o s) (h : accessStatus o r = .stop code) :
    grantTarget s k r = none := by
  have fails (t) : resolve s t r = none := by
    by_cases db : r.database.all (· == s.database) = true
    · have valid : r.database.any (· != o.database) = false := by
        cases e : r.database <;> simp [e,a.database] at db ⊢
        exact db
      cases ns : r.schema <;> simp [accessStatus,valid,ns] at h
      have bad := noUsage h
      simp at bad
      simp [resolve,ns,a.usableSchemas,bad,db,guard]
    · simp only [resolve,db,guard]
      rfl
  cases k <;> simp [grantTarget,fails]

private theorem denied (a : Agrees o s) (p : Probe) (h : p.inspect o cmd = .stop code) :
    p.permitted s cmd = false := by
  cases p with
  | grantor ref => exact role_denied a true ref h
  | recipient ref => exact role_denied a false ref h
  | namespaceUse n => simpa only [Probe.permitted,a.usableSchemas] using noUsage h
  | rights =>
    cases e : maskError cmd <;> simp [Probe.inspect,Probe.permitted,e] at h ⊢
  | firstKind =>
    change inspectKind o cmd.targets = .stop code at h
    change (targets s cmd.targets).isSome = false
    cases e : cmd.targets with
    | inSchemas _ _ => simp [e,inspectKind] at h
    | objects k refs =>
      cases refs with
      | nil => simp [e,inspectKind] at h
      | cons r rest =>
        rw [e,inspectKind] at h
        split at h <;> try contradiction
        rename_i bad
        obtain ⟨closed,conflict⟩ := Bool.and_eq_true_iff.mp bad
        cases g : grantTarget s k r with
        | none => simp [targets,List.mapM_cons,g]
        | some obj =>
          obtain ⟨_,located,kind⟩ := a.hit k r obj closed g
          simp [located,kind] at conflict
  | object k r =>
    change objectProbe o k r = .stop code at h
    unfold objectProbe at h
    split at h <;> try contradiction
    cases access : accessStatus o r with
    | unknown => simp [access] at h
    | stop err => simp [Probe.permitted,inaccessible a access]
    | pass =>
      cases closed : ObjectOwnerContract.closed o (catalogOf k) r.name <;> simp [access,closed] at h
      cases e : grantTarget s k r with
      | none => simp [Probe.permitted,e]
      | some obj =>
        obtain ⟨_,located,_⟩ := a.hit k r obj closed e
        simp [located] at h

/-- Derivation of the first conclusive refusal. Only a proved pass may
advance the search. The unknown case has no inference rule. -/
inductive Reject (o : Inventory) (cmd : ObjectPrivileges) : List Probe → String → Prop where
  | here (h : p.inspect o cmd = .stop code) : Reject o cmd (p::rest) code
  | next (known : p.inspect o cmd = .pass) (later : Reject o cmd rest code) :
      Reject o cmd (p::rest) code

theorem Reject.unique (a : Reject o cmd ps first) (b : Reject o cmd ps second) : first = second := by
  induction a generalizing second with
  | here h => cases b <;> simp_all
  | next _ _ ih => cases b <;> simp_all <;> exact ih (by assumption)

theorem Reject.refutes (h : Reject o cmd ps code) (agree : Agrees o s)
    (ok : ∀ p ∈ ps, p.permitted s cmd = true) : False := by
  induction h with
  | @here p _ _ reason =>
    have good := ok p (by simp)
    rw [denied agree p reason] at good
    contradiction
  | next _ _ ih => exact ih (fun p mem => ok p (List.mem_cons_of_mem _ mem))

def first? (o : Inventory) (cmd : ObjectPrivileges) :
    (ps : List Probe) → Option {code // Reject o cmd ps code}
  | [] => none
  | p :: rest => do
    match h : p.inspect o cmd with
    | .unknown => none
    | .stop _ => return ⟨_,.here h⟩
    | .pass =>
      let later ← first? o cmd rest
      return ⟨_,.next h later.property⟩

structure Refusal (source : String) (cmd : ObjectPrivileges) where
  owners : Inventory
  supplied : CatalogObjectContract.Lookup.typeOwner? source = some owners
  code : String
  failure : Reject owners cmd (probes cmd) code

theorem Refusal.excludes (r : Refusal source cmd) (a : Agrees r.owners s) :
    ¬ Nonempty (Certificate (some s) cmd) := by
  rintro ⟨cert⟩
  have same := Option.some.inj cert.supplied
  exact r.failure.refutes (same ▸ a) (necessary cert.valid)

def inspect? (source : String) (cmd : ObjectPrivileges) : Option (Refusal source cmd) := do
  let ⟨o,h⟩ ← (CatalogObjectContract.Lookup.typeOwner? source).attach
  let answer ← first? o cmd (probes cmd)
  return ⟨o,h,_,answer.property⟩

/-- Granting table-level rights does not visit column privileges. REVOKE
can also remove privileges per column and is deliberately outside this
projection. Project one physical relation with an explicit relacl. -/
private def relation? (o : Inventory) (cmd : ObjectPrivileges) : Option ObjectOwnerContract.Object := do
  let .grant _ := cmd.edit | none
  let .objects k (ref::rest) := cmd.targets | none
  guard ((k == .table || k == .sequence) && objectProbe o k ref == .pass)
  let obj ← target o k ref
  guard (rest.all fun r => objectProbe o k r == .pass && target o k r == some obj)
  guard (obj.schema.any (fun n => !n.startsWith "pg_") && obj.owner == o.actor &&
    (obj.kind == "r" || obj.kind == "S") &&
    obj.acl.any (fun entries => entries.all fun g => g.privilege == g.privilege.toUpper))
  return obj

def relationId (obj : ObjectOwnerContract.Object) : ObjectId :=
  ⟨if obj.kind == "S" then .sequence else .table,obj.name,obj.schema⟩

def grantState (o : Inventory) (obj : ObjectOwnerContract.Object) : State :=
  let id := relationId obj
  { database := o.database, currentUser := o.actor, sessionUser := o.sessionUser
    roles := o.roles.map (·.name), namespaces := o.usableSchemas, searchPath := o.searchPath
    usableSchemas := o.usableSchemas, objects := [⟨id,obj.owner,[]⟩]
    acl := (obj.acl.getD []).map fun g => ⟨id,none,g.privilege.toLower,g.grantee,g.grantor,g.grantable⟩ }

def withRights (obj : ObjectOwnerContract.Object) (s : State) : ObjectOwnerContract.Object :=
  {obj with acl := some (s.acl.map fun e => ⟨e.grantor,e.grantee,e.privilege.toUpper,e.grantable⟩)}

def update (o : Inventory) (obj : ObjectOwnerContract.Object) (s : State) : Inventory :=
  {o with objects := o.objects.map fun row =>
    if row.catalog == obj.catalog && row.oid == obj.oid then withRights obj s else row}

structure Granted (source : String) (cmd : ObjectPrivileges) where
  owners : Inventory
  supplied : CatalogObjectContract.Lookup.typeOwner? source = some owners
  object : ObjectOwnerContract.Object
  selected : relation? owners cmd = some object
  after : State
  valid : Valid (grantState owners object) cmd after
  coherent : ObjectOwnerContract.legal (update owners object after) = true
  roundTrip : relation? (update owners object after) cmd = some (withRights object after)
  exact : grantState (update owners object after) (withRights object after) = after

def Granted.output (g : Granted source cmd) := (update g.owners g.object g.after).objects

theorem Granted.unchanged (g : Granted source cmd) (row : ObjectOwnerContract.Object)
    (known : row ∈ g.owners.objects)
    (other : (row.catalog == g.object.catalog && row.oid == g.object.oid) = false) :
    row ∈ g.output :=
  List.mem_map.mpr ⟨row,known,by simp [other]⟩

theorem Granted.successor (g : Granted source cmd) {next}
    (seen : relation? (update g.owners g.object g.after) cmd = some next) :
    Valid (grantState g.owners g.object) cmd (grantState (update g.owners g.object g.after) next) := by
  rw [Option.some.inj (seen.symm.trans g.roundTrip),g.exact]
  exact g.valid

deriving instance DecidableEq for ObjectOwnerContract.Grant, ObjectOwnerContract.Object, State

def grant? (source : String) (cmd : ObjectPrivileges) (fuel : Nat) : Option (Granted source cmd) := do
  let ⟨o,h⟩ ← (CatalogObjectContract.Lookup.typeOwner? source).attach
  let ⟨obj,found⟩ ← (relation? o cmd).attach
  let cert ← (check (some (grantState o obj)) cmd fuel).toOption
  have same := Option.some.inj cert.supplied
  let after := cert.after
  let changed := update o obj after
  if legal : ObjectOwnerContract.legal changed then
    if picked : relation? changed cmd = some (withRights obj after) then
      if exact : grantState changed (withRights obj after) = after then
        return ⟨o,h,obj,found,after,same.symm ▸ cert.valid,legal,picked,exact⟩
  none

def grantConditions := [
  "The single selected table or sequence has an explicit, expanded relation ACL of direct owner grants. The actor owns the relation. Column ACLs are unaffected. The output is the objectOwners object list, with expanded privileges as an unordered set."]

def conditions := [
  "The supplied ownership inventory covers the actor, session user, effective schema visibility and all objects at each closed key, including shadowing names and implicit types. The application search path includes pg_catalog. Hooks and concurrent changes are external."]

end SQLean.PrivilegeContract.Partial
