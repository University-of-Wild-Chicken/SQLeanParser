import SQLean.PrivilegeContract.OwnerEdits

/-! GRANT and REVOKE by a role that neither owns the target nor
inherits its owner. PostgreSQL checks ordinary access before denying a
request for lack of grant options. A nonempty but insufficient privilege
set can produce a warning with an empty edit. -/
namespace SQLean.PrivilegeContract.Authority
open Advanced OwnerEdits

structure Target where
  actor : ObjectOwnerContract.Role
  selected : Selected
  deriving BEq

def Target.state (t : Target) (inp : Input) := projection inp [t.selected]

def inherits (o : Partial.Inventory) (n : Name) : Bool :=
  o.roles.any (fun r => r.name == n && r.inherited)

private def dataRoles : List Name := ["pg_read_all_data","pg_write_all_data"]

/-- Both predefined data roles confer USAGE on every ordinary schema.
One observed counterexample rules out effective membership of either
role, even when the two role rows are omitted. -/
def ordinarySchema (row : Row) : Bool :=
  row.catalog == "pg_namespace" && row.schema.isNone &&
    nameOK row.name && !row.name.startsWith "pg_"

def restrictedSchema (o : Partial.Inventory) : Bool :=
  o.objects.any (fun row => ordinarySchema row && !o.usableSchemas.contains row.name)

private def actual? (row : Row) : Option PrivilegeObjectKind := do
  match row.catalog with
  | "pg_namespace" =>
    guard (!row.name.startsWith "pg_")
    return .schema
  | "pg_foreign_data_wrapper" => return .foreignWrapper
  | _ => kind? row

/-- Resolve the complete lookup prefix first. All names must refer to
one physical object. This projection never expands a column request.
Names in pg_catalog and other system schemas have additional rules. -/
def select? (inp : Input) (cmd : ObjectPrivileges) : Option Target := do
  let o := inp.owners
  let .objects k (ref::rest) := cmd.targets | none
  guard (!(restrictedSchema o && dataRoles.any (inherits o)))
  guard ((Partial.probes cmd).dropLast.all (fun p => p.inspect o cmd == .pass))
  let row ← Partial.target o k ref
  guard (rest.all fun r => Partial.target o k r == some row)
  let actual ← actual? row
  guard (actual == k || (k == .table && actual == .sequence) || (k == .typeName && actual == .domain))
  let actor ← o.roles.find? (·.name == o.actor)
  guard (actor.inherited && !actor.superuser && row.owner != o.actor && !inherits o row.owner)
  guard (row.schema.all (fun n => !n.startsWith "pg_") && (names cmd.privileges).isEmpty)
  let t : Target := ⟨actor,⟨row,⟨actual,row.name,row.schema⟩,[]⟩⟩
  guard (row.acl.all fun entries => entries.all fun g => g.privilege == g.privilege.toUpper)
  guard (wellFormed (t.state inp) && (edits (t.state inp) cmd).isSome)
  return t

def effective (o : Partial.Inventory) (g : Entry) :=
  g.grantee.all (inherits o)

/-- A missing ACL does not assert a physical NULL. An explicit
attribute inventory can supply that fact for a relation. -/
def expanded (inp : Input) (t : Target) : Bool :=
  t.selected.row.acl.isSome || (t.selected.row.catalog == "pg_class" &&
    (relation inp t.selected.row.oid).any (·.defaultAcl))

/-- For the schema and wrapper kinds the effective rights are reported
directly. Otherwise inspect all grants and, on relations, account for
both predefined roles. Do not infer absence from an omitted role. -/
def access? (inp : Input) (t : Target) : Option Bool :=
  let o := inp.owners
  let id := t.selected.id
  if id.kind == .schema then
    some (o.usableSchemas.contains id.name || t.actor.createSchemas.contains id.name)
  else if id.kind == .foreignWrapper then some (t.actor.useWrappers.contains id.name)
  else if expanded inp t then
    if (t.state inp).acl.any (effective o) then some true
    else if t.selected.row.catalog == "pg_class" then
      if dataRoles.any (inherits o) then some true
      else if dataRoles.all (o.roles.map (·.name)).contains then some false
      else if restrictedSchema o then some false else none
    else some false
  else none

/-- A completion may specify an arbitrary ACL at a missing object
ACL and arbitrary memberships for unlisted roles. When the full
inventory is unnecessary we only need its effective privilege bit. -/
structure Completion (inp : Input) (t : Target) where
  acl : List Entry
  member : Name → Bool
  usage : ∀ n ∈ dataRoles, member n = true → ∀ row ∈ inp.owners.objects,
    ordinarySchema row = true → row.name ∈ inp.owners.usableSchemas
  preserved : expanded inp t = true → acl = (t.state inp).acl
  agrees : ∀ n ∈ inp.owners.roles.map (·.name), member n = inherits inp.owners n
  grantees : expanded inp t = true → ∀ g ∈ acl, ∀ n ∈ g.grantee, n ∈ inp.owners.roles.map (·.name)

theorem Completion.no_data_role (c : Completion inp t)
    (witness : restrictedSchema inp.owners = true) : dataRoles.any c.member = false := by
  obtain ⟨r,seen,both⟩ := List.any_eq_true.mp witness
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at both
  cases yes : dataRoles.any c.member
  · rfl
  obtain ⟨n,mem,known⟩ := List.any_eq_true.mp yes
  have conflict := List.contains_iff_mem.mpr (c.usage n mem known r seen both.1)
  exact Bool.noConfusion (both.2.symm.trans conflict)

def Completion.ordinary (c : Completion inp t) : Bool :=
  if t.selected.id.kind == .schema then
    inp.owners.usableSchemas.contains t.selected.id.name || t.actor.createSchemas.contains t.selected.id.name
  else if t.selected.id.kind == .foreignWrapper then
    t.actor.useWrappers.contains t.selected.id.name
  else c.acl.any (fun g => g.grantee.all c.member) ||
    (t.selected.row.catalog == "pg_class" && dataRoles.any c.member)

private theorem sameAny {f g : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.any_cons,List.any_cons,h x List.mem_cons_self,ih (fun y m => h y (List.mem_cons_of_mem _ m))]

private theorem Completion.sameAcl (c : Completion inp t) (seen : expanded inp t = true) :
    c.acl.any (fun g => g.grantee.all c.member) = (t.state inp).acl.any (effective inp.owners) := by
  rw [← c.preserved seen]
  apply sameAny
  intro g mem
  cases e : g.grantee with
  | none => simp [effective,e]
  | some n =>
    have present := c.grantees seen g mem n (by simp [e])
    simp [effective,e,c.agrees n present]

private theorem listed {o : Partial.Inventory} (h : inherits o n = true) :
    n ∈ o.roles.map (·.name) := by
  obtain ⟨r,mem,ok⟩ := List.any_eq_true.mp h
  simp at ok
  exact List.mem_map.mpr ⟨r,mem,ok.1⟩

theorem access_exact (c : Completion inp t) (answer : access? inp t = some b) :
    c.ordinary = b := by
  simp only [access?] at answer
  unfold Completion.ordinary
  split
  · rename_i h; simpa only [h,ite_true,Option.some.injEq] using answer
  rename_i ns
  simp only [ns,Bool.false_eq_true,ite_false] at answer
  split
  · rename_i h; simpa only [h,ite_true,Option.some.injEq] using answer
  rename_i fd
  simp only [fd,Bool.false_eq_true,ite_false] at answer
  split at answer <;> try contradiction
  rename_i ex
  rw [c.sameAcl ex]
  cases he : (t.state inp).acl.any (effective inp.owners) <;>
    simp only [he,Bool.true_or,Bool.false_or,Bool.false_eq_true,ite_false,ite_true,
      Option.some.injEq] at answer ⊢
  case true => exact answer
  cases hr : t.selected.row.catalog == "pg_class" <;>
    simp only [hr,Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_false,ite_true,
      Option.some.injEq] at answer ⊢
  case false => exact answer
  split at answer
  · rename_i known
    obtain ⟨n,mem,present⟩ := List.any_eq_true.mp known
    have has := c.agrees n (listed present)
    rw [← Option.some.inj answer]
    exact List.any_eq_true.mpr ⟨n,mem,has.trans present⟩
  rename_i missing
  split at answer
  case isFalse =>
    split at answer <;> try contradiction
    rw [← Option.some.inj answer]
    exact c.no_data_role (by assumption)
  rename_i all
  have eq : dataRoles.any c.member = dataRoles.any (inherits inp.owners) := by
    apply sameAny
    intro n hn
    exact c.agrees n (List.contains_iff_mem.mp (List.all_eq_true.mp all n hn))
  rw [eq,← Option.some.inj answer]
  simpa using missing

def illegalOption (cmd : ObjectPrivileges) : Bool :=
  cmd.edit == .grant true && cmd.grantees.contains .publicRole

structure Permitted (c : Completion inp t) (cmd : ObjectPrivileges) : Prop where
  access : c.ordinary = true
  recipients : illegalOption cmd = false

inductive Denied (inp : Input) (cmd : ObjectPrivileges) (t : Target) : String → Prop where
  | absent (access : access? inp t = some false) : Denied inp cmd t "42501"
  | publicOption (access : access? inp t = some true) (bad : illegalOption cmd = true) :
      Denied inp cmd t "0LP01"

theorem Denied.excludes (d : Denied inp cmd t code) (c : Completion inp t) :
    ¬ Permitted c cmd := by
  intro ok
  cases d with
  | absent h => exact Bool.noConfusion (ok.access.symm.trans (access_exact c h))
  | publicOption _ h => exact Bool.noConfusion (ok.recipients.symm.trans h)

theorem Denied.unique (a : Denied inp cmd t left) (b : Denied inp cmd t right) : left = right := by
  cases a <;> cases b <;> simp_all

/-- Grant options belong to particular roles. PostgreSQL selects one
grantor for the statement. Never combine rights from unrelated roles. -/
def available (o : Partial.Inventory) (e : Entry) (p : Name) : Bool :=
  e.privilege == p && e.grantable && e.grantee.any (inherits o)

def issuers (inp : Input) (t : Target) (request : Entry) : List Name :=
  (t.state inp).acl.filterMap fun e =>
    if available inp.owners e request.privilege then e.grantee else none

def permittedEdits (inp : Input) (t : Target) (issuer : Name) (requests : List Entry) : List Entry :=
  requests.filterMap fun e =>
    if (issuers inp t e).contains issuer then some {e with grantor := issuer} else none

/-- If a role has every grant option available to the actor it can
issue all permitted edits. If there is a choice of grantors keep the
actual order of PostgreSQL role search as an open obligation. -/
def covers (inp : Input) (t : Target) (issuer : Name) (requests : List Entry) : Bool :=
  requests.all fun r => (issuers inp t r).all (· == issuer)

private def issuerFor (inp : Input) (t : Target) (requests : List Entry) : Name :=
  ((requests.flatMap (issuers inp t)).head?).getD inp.owners.actor

theorem filtered_iff (only : covers inp t issuer requests = true) :
    e ∈ permittedEdits inp t issuer requests ↔
      ∃ r ∈ requests, (∃ g ∈ (t.state inp).acl, available inp.owners g r.privilege = true) ∧
        {r with grantor := issuer} = e := by
  rw [permittedEdits,List.mem_filterMap]
  constructor
  · rintro ⟨r,mem,h⟩
    split at h <;> try contradiction
    rename_i has
    obtain ⟨g,old,used⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp has)
    split at used <;> try contradiction
    exact ⟨r,mem,⟨g,old,by assumption⟩,Option.some.inj h⟩
  · rintro ⟨r,mem,⟨g,old,ok⟩,rfl⟩
    have h : ∃ n, g.grantee = some n := by
      unfold available at ok
      cases seen : g.grantee <;> simp [seen] at ok ⊢
    obtain ⟨n,hn⟩ := h
    have live : n ∈ issuers inp t r :=
      List.mem_filterMap.mpr ⟨g,old,by simp [ok,hn]⟩
    have eq := List.all_eq_true.mp (List.all_eq_true.mp only r mem) n live
    have keep : issuer ∈ issuers inp t r := (eq_of_beq eq) ▸ live
    exact ⟨r,mem,by simp [keep]⟩

/-- Do not overwrite an effective permission summary when a changed
grant could affect one of its fields. A positive relation-level
revocation also needs to account for any hidden column grant chains. -/
def safeEdit (inp : Input) (cmd : ObjectPrivileges) (t : Target) (changes : List Entry) : Bool :=
  let obj := t.selected.row
  let noColumns := obj.catalog != "pg_class" || !touchesColumns t.selected.id.kind cmd ||
    (relation inp obj.oid).any fun r => r.columns.all fun a => a.acl.isEmpty
  obj.acl.isSome && noColumns && (t.state inp).acl.all (fun g => g.grantor == obj.owner) &&
    (changes.isEmpty || ((t.selected.id.kind != .schema && t.selected.id.kind != .foreignWrapper) &&
      cmd.edit != .grant true))

def resulting (before : State) (cmd : ObjectPrivileges) (changes : List Entry) : State :=
  {before with acl := changes.foldl (applyOne cmd.edit) before.acl}

/-- Only the object ACL participates in this projection. A GRANT
preserves existing attribute grants. For a revocation safeEdit rules
out any affected attribute grants. In both cases the relation ACL was
already explicit, so the default flag also stays unchanged. -/
def output (inp : Input) (cmd : ObjectPrivileges) (t : Target) (changes : List Entry) : Input :=
  if changes.isEmpty then inp
  else
    let next := resulting (t.state inp) cmd changes
    let objects := inp.owners.objects.map (patchRow cmd [t.selected] next)
    {inp with owners := {inp.owners with objects := objects}}

structure Transition (inp : Input) (cmd : ObjectPrivileges) (t : Target) where
  access : access? inp t = some true
  recipients : illegalOption cmd = false
  requests : List Entry
  expanded : edits (t.state inp) cmd = some requests
  issuer : Name
  selected : issuer = issuerFor inp t requests
  only : covers inp t issuer requests = true
  changes : List Entry
  restricted : changes = permittedEdits inp t issuer requests
  safe : safeEdit inp cmd t changes = true
  consistent : wellFormed (resulting (t.state inp) cmd changes) = true
  legal : coherent (output inp cmd t changes) = true
  after : Target
  reselected : select? (output inp cmd t changes) cmd = some after
  exact : after.state (output inp cmd t changes) = resulting (t.state inp) cmd changes

def Transition.result (tr : Transition inp cmd t) := output inp cmd t tr.changes

theorem Transition.columns (tr : Transition inp cmd t) : tr.result.relations = inp.relations := by
  unfold result output
  split <;> rfl

theorem Transition.unchanged (tr : Transition inp cmd t) {row}
    (present : row ∈ inp.owners.objects) (other : matchKey row t.selected = false) :
    row ∈ tr.result.owners.objects := by
  unfold result output
  split
  · exact present
  · exact List.mem_map.mpr ⟨row,present,by simp [patchRow,other]⟩

theorem Transition.permitted (tr : Transition inp cmd t) (c : Completion inp t) :
    Permitted c cmd := ⟨access_exact c tr.access,tr.recipients⟩

theorem Transition.successor (tr : Transition inp cmd t) (lookup : select? tr.result cmd = some target) :
    target.state tr.result = resulting (t.state inp) cmd tr.changes ∧
    ∀ e, e ∈ tr.changes ↔
      ∃ r ∈ tr.requests, (∃ g ∈ (t.state inp).acl, available inp.owners g r.privilege = true) ∧
        {r with grantor := tr.issuer} = e := by
  rw [Option.some.inj (lookup.symm.trans tr.reselected)]
  refine ⟨tr.exact,fun e => ?_⟩
  rw [tr.restricted]
  exact filtered_iff tr.only

/-- Every retained edit has a real grant option for its recorded
issuer in every agreeing completion. PUBLIC and ordinary access alone
cannot witness such an edit. -/
theorem Transition.authorized (tr : Transition inp cmd t) (c : Completion inp t)
    (mem : e ∈ tr.changes) :
    c.member e.grantor = true ∧ ∃ g ∈ c.acl, g.grantee = some e.grantor ∧
      g.grantable = true ∧ g.privilege = e.privilege := by
  have seen : Authority.expanded inp t = true := by
    have safe := tr.safe
    simp only [safeEdit,Bool.and_eq_true] at safe
    simp [Authority.expanded,safe.1.1.1]
  rw [tr.restricted,permittedEdits] at mem
  obtain ⟨r,_,changed⟩ := List.mem_filterMap.mp mem
  split at changed <;> try contradiction
  rename_i h
  cases Option.some.inj changed
  obtain ⟨g,old,used⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp h)
  split at used <;> try contradiction
  rename_i grant
  simp [available,used] at grant
  have actor := c.agrees tr.issuer (listed grant.2)
  rw [c.preserved seen]
  exact ⟨actor.trans grant.2,g,old,used,grant.1.2,grant.1.1⟩

theorem Transition.no_option (tr : Transition inp cmd t)
    (missing : ∀ r ∈ tr.requests, ∀ g ∈ (t.state inp).acl,
      available inp.owners g r.privilege = false) : tr.result = inp := by
  have empty : tr.changes = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e mem
    obtain ⟨r,requested,⟨g,prior,grant⟩,_⟩ := ((tr.successor tr.reselected).2 e).mp mem
    exact Bool.noConfusion ((missing r requested g prior).symm.trans grant)
  simp [result,output,empty]

def transition? (inp : Input) (cmd : ObjectPrivileges) (t : Target)
    (access : access? inp t = some true) (allowed : illegalOption cmd = false) :
    Option (Transition inp cmd t) := do
  let ⟨requests,h⟩ ← (edits (t.state inp) cmd).attach
  let issuer := issuerFor inp t requests
  let changes := permittedEdits inp t issuer requests
  if only : covers inp t issuer requests then
    if safe : safeEdit inp cmd t changes then
      if wf : wellFormed (resulting (t.state inp) cmd changes) then
        let out := output inp cmd t changes
        if legal : coherent out then
          let ⟨next,seen⟩ ← (select? out cmd).attach
          if exact : next.state out = resulting (t.state inp) cmd changes then
            return ⟨access,allowed,requests,h,issuer,rfl,only,changes,rfl,safe,wf,legal,next,seen,exact⟩
  none

inductive Decision (inp : Input) (cmd : ObjectPrivileges) (t : Target) where
  | denied (code : String) (reason : Denied inp cmd t code)
  | granted (tr : Transition inp cmd t)

structure Checked (source : String) (cmd : ObjectPrivileges) where
  input : Input
  supplied : input? source = some input
  target : Target
  resolved : select? input cmd = some target
  decision : Decision input cmd target

def check? (source : String) (cmd : ObjectPrivileges) : Option (Checked source cmd) := do
  let ⟨inp,supplied⟩ ← (input? source).attach
  let ⟨t,resolved⟩ ← (select? inp cmd).attach
  match access : access? inp t with
  | none => none
  | some false => return ⟨inp,supplied,t,resolved,.denied "42501" (.absent access)⟩
  | some true =>
    match bad : illegalOption cmd with
    | true => return ⟨inp,supplied,t,resolved,.denied "0LP01" (.publicOption access bad)⟩
    | false => return ⟨inp,supplied,t,resolved,.granted (← transition? inp cmd t access bad)⟩

def conditions := Partial.conditions ++ [
  "The role rows report effective membership and schema and wrapper privileges. Both predefined data roles confer USAGE on every ordinary schema. Expanded ACLs include every grant. A registered relation default denotes a physical NULL ACL. An ordinary role can receive a warning without changing any grant."]

end SQLean.PrivilegeContract.Authority
