import SQLean.PrivilegeContract.Scope

/-! Non-owner column grants. PostgreSQL chooses a grantor separately for
each attribute, from the union of the table and that attribute's ACLs. -/
namespace SQLean.PrivilegeContract.ColumnAuthority
open Advanced OwnerEdits
open Authority (Target inherits Completion)

def read? (source : String) : Option (Scope.Snapshot × Bool) := do
  if let some s := Scope.read? source then return (s,true)
  let s : Scope.Snapshot := ⟨← input? source,⟨[],[],[]⟩⟩
  guard (Scope.legal s)
  return (s,false)

def dataRoles : List Name := ["pg_read_all_data","pg_write_all_data"]

def reaches (col : Name) (g : Entry) : Bool :=
  g.column.isNone || g.column == some col

/-- DELETE, TRUNCATE, TRIGGER and sequence USAGE are outside the mask
consulted by restrict_and_check_grant for an attribute. -/
def ordinary (acl : List Entry) (member : Name → Bool) (col : Name) : Bool :=
  dataRoles.any member || acl.any (fun g =>
    reaches col g && columnMask.contains g.privilege && g.grantee.all member)

def closedRoles (o : Partial.Inventory) : Bool :=
  dataRoles.all (o.roles.map (·.name)).contains || Authority.restrictedSchema o

private theorem equally {f g : α → Bool} {xs : List α} (h : ∀ n ∈ xs, f n = g n) :
    xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons n ns ih =>
    rw [List.any_cons,List.any_cons,h n List.mem_cons_self,
        ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem access_exact (c : Completion inp t) (complete : Authority.expanded inp t = true)
    (closed : closedRoles inp.owners = true)
    (compatible : Authority.restrictedSchema inp.owners = true →
      dataRoles.any (inherits inp.owners) = false) :
    ordinary c.acl c.member n = ordinary (t.state inp).acl (inherits inp.owners) n := by
  have h : dataRoles.any c.member = dataRoles.any (inherits inp.owners) := by
    rcases Bool.or_eq_true_iff.mp closed with listed | unusable
    · exact equally fun role known => c.agrees _ (List.contains_iff_mem.mp
        (List.all_eq_true.mp listed role known))
    · rw [compatible unusable]
      exact c.no_data_role unusable
  unfold ordinary
  rw [h,← c.preserved complete]
  congr 1
  apply equally
  intro g seen
  cases e : g.grantee with
  | none => rfl
  | some recipient =>
    have reg := c.grantees complete g seen recipient (by simp [e])
    simp [c.agrees _ reg]

/-- A positive right is stable under adding memberships. No complete
negative report on the data roles is needed to establish access. -/
theorem access_preserved (c : Completion inp t) (complete : Authority.expanded inp t = true)
    (known : ordinary (t.state inp).acl (inherits inp.owners) n = true) :
    ordinary c.acl c.member n = true := by
  have member : ∀ role, inherits inp.owners role = true → c.member role = true := by
    intro role has
    obtain ⟨r,seen,right⟩ := List.any_eq_true.mp has
    have listed := eq_of_beq (Bool.and_eq_true_iff.mp right).1
    exact (c.agrees role (List.mem_map.mpr ⟨r,seen,listed⟩)).trans has
  rcases Bool.or_eq_true_iff.mp known with role | entry
  · obtain ⟨r,seen,has⟩ := List.any_eq_true.mp role
    exact Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨r,seen,member r has⟩))
  obtain ⟨g,seen,right⟩ := List.any_eq_true.mp entry
  rw [c.preserved complete]
  apply Bool.or_eq_true_iff.mpr
  right
  refine List.any_eq_true.mpr ⟨g,seen,?_⟩
  cases h : g.grantee with
  | none => simpa [h] using right
  | some r =>
    simp [h] at right
    simp [right.1,member r right.2]

/-- Inspect only direct options of each candidate. Membership chooses
the candidates, and cannot pool options held under different names. -/
def holds (acl : List Entry) (col role p : Name) :=
  acl.any fun g => reaches col g && g.grantable && g.grantee == some role && g.privilege == p

def candidates (o : Partial.Inventory) :=
  (o.roles.map (·.name)).filter (inherits o)

def score (acl requests : List Entry) (col role : Name) :=
  (columnMask.filter fun p => holds acl col role p &&
    requests.any (fun r => r.column == some col && r.privilege == p)).length

/-- Count distinct bits. On a tie the actor comes first. The ordering
among two other roles is not available from the membership booleans. -/
def best (o : Partial.Inventory) (acl requests : List Entry) (col role : Name) : Bool :=
  let rank := score acl requests col
  (candidates o).contains role && (candidates o).all fun other =>
    role == other || decide (rank role > rank other) ||
      (role == o.actor && rank role == rank other)

theorem best.maximum (good : best o acl requests col role = true)
    (other : q ∈ candidates o) :
    score acl requests col q ≤ score acl requests col role ∧
      (score acl requests col q = score acl requests col role → q = role ∨ role = o.actor) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2 q other
  simp at h
  rcases h with (rfl | more) | ⟨actor,_⟩
  · exact ⟨Nat.le_refl _, fun _ => Or.inl rfl⟩
  · exact ⟨Nat.le_of_lt more,fun eq => False.elim ((Nat.ne_of_lt more) eq)⟩
  · exact ⟨by omega,fun _ => Or.inr actor⟩

theorem best.unique (left : best o acl requests col a = true)
    (right : best o acl requests col b = true) : a = b := by
  have h := best.maximum left (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp right).1)
  have k := best.maximum right (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp left).1)
  have eq := Nat.le_antisymm h.1 k.1
  rcases h.2 eq with rfl | ha
  · rfl
  rcases k.2 eq.symm with rfl | hb
  · rfl
  exact ha.trans hb.symm

abbrev Issuers := List (Name × Name)

def choose? (o : Partial.Inventory) (acl requests : List Entry) (cols : List Name) :
    Option Issuers :=
  cols.mapM fun n => do
    return (n,← (candidates o).find? (best o acl requests n))

def allowed (acl : List Entry) (issuers : Issuers) (r : Entry) : Option Entry := do
  let col ← r.column
  let role ← issuers.lookup col
  guard (holds acl col role r.privilege)
  return {r with grantor := role}

/-- A plain grant never removes a grant option. A revocation can be
computed without a cascade search when it removes no grant option or
there is no dependent grant by that recipient on that attribute. -/
def independent (acl : List Entry) (r : Entry) :=
  !(acl.any fun g => sameSlot r g && g.grantable) ||
  !(acl.any fun g => g.column == r.column && g.privilege == r.privilege &&
    r.grantee == some g.grantor)

/-- For a new option PostgreSQL tests circularity against the *column*
ACL alone after removing options held by the recipient. A direct grant
from the owner to a different issuer survives that test. -/
def survives (owner : Name) (acl : List Entry) (r : Entry) :=
  r.grantee != some r.grantor && acl.any fun g =>
    g.grantor == owner && g.grantee == some r.grantor && g.grantable &&
    g.column == r.column && g.privilege == r.privilege

def circular (acl : List Entry) (r : Entry) :=
  !(acl.any fun g => g.column == r.column && g.privilege == r.privilege &&
    g.grantable && g.grantee != r.grantee)

theorem circular.no_support (bad : circular acl r = true) (prior : g ∈ acl)
    (same : g.column = r.column) (bit : g.privilege = r.privilege)
    (had : g.grantable = true) : g.grantee = r.grantee := by
  apply Classical.byContradiction
  intro diff
  have found : acl.any (fun a => a.column == r.column && a.privilege == r.privilege &&
      a.grantable && a.grantee != r.grantee) = true :=
    List.any_eq_true.mpr ⟨g,prior,by simp [same,bit,had,diff]⟩
  simp [circular,found] at bad

/-- With the actor as issuer, we also know the effective memberships
used by PostgreSQL after it erases the recipient's grant options. Other
roles' remaining options cannot help unless the actor inherits them. -/
def actorLoses (o : Partial.Inventory) (acl : List Entry) (r : Entry) :=
  r.grantor == o.actor && !(acl.any fun g =>
    g.column == r.column && g.privilege == r.privilege && g.grantable &&
      g.grantee != r.grantee && g.grantee.any (inherits o))

theorem actorLoses.no_support (full : Completion inp t)
    (complete : Authority.expanded inp t = true)
    (bad : actorLoses inp.owners (t.state inp).acl r = true)
    (prior : g ∈ full.acl) (same : g.column = r.column) (bit : g.privilege = r.privilege)
    (had : g.grantable = true) (held : g.grantee = some role) (eligible : full.member role = true) :
    g.grantee = r.grantee := by
  have reg := full.grantees complete g prior role (by simp [held])
  have inheritsRole := (full.agrees _ reg).symm.trans eligible
  rw [full.preserved complete] at prior
  apply Classical.byContradiction
  intro diff
  have found : (t.state inp).acl.any (fun a =>
      a.column == r.column && a.privilege == r.privilege && a.grantable &&
      a.grantee != r.grantee && a.grantee.any (inherits inp.owners)) = true := by
    rw [held] at diff
    exact List.any_eq_true.mpr ⟨g,prior,by simp [same,bit,had,held,diff,inheritsRole]⟩
  simp [actorLoses,found] at bad

def cycle (o : Partial.Inventory) (acl : List Entry) (r : Entry) :=
  circular acl r || actorLoses o acl r

def safe (owner : Name) (acl : List Entry) (edit : PrivilegeEdit) (changes : List Entry) :=
  match edit with
  | .grant false => true
  | .grant true => changes.all (survives owner acl)
  | .revoke .. => changes.all (independent acl)

structure Request (s : Scope.Snapshot) (cmd : ObjectPrivileges) where
  t : Target
  resolved : Scope.selected? s cmd = some [t.selected]
  reader : Scope.reader? s cmd t.selected = some t
  columnsOnly : relationWrite cmd = false
  explicit : Authority.expanded s.input t = true
  compatible : Authority.restrictedSchema s.input.owners = true →
    dataRoles.any (inherits s.input.owners) = false
  requests : List Entry
  expanded : edits (t.state s.input) cmd = some requests

def Request.acl (q : Request s cmd) := (q.t.state s.input).acl
def Request.cols (q : Request s cmd) := (q.requests.filterMap (·.column)).eraseDups
def Request.access (q : Request s cmd) := ordinary q.acl (inherits s.input.owners)

structure Plan (q : Request s cmd) where
  authorized : q.cols.all q.access = true
  legal : Authority.illegalOption cmd = false
  issuers : Issuers
  selected : choose? s.input.owners q.acl q.requests q.cols = some issuers
  winners : ∀ n role, issuers.lookup n = some role → n ∈ q.cols →
    best s.input.owners q.acl q.requests n role = true
  assigned : ∀ n ∈ q.cols, ∃ role, issuers.lookup n = some role

variable {s : Scope.Snapshot} {cmd : ObjectPrivileges} {q : Request s cmd}

def Plan.changes (p : Plan q) : List Entry := q.requests.filterMap (allowed q.acl p.issuers)

theorem Plan.authority (p : Plan q) (full : Completion s.input q.t)
    (member : e ∈ p.changes) :
    ∃ n ∈ q.cols, e.column = some n ∧ full.member e.grantor = true ∧
      best s.input.owners q.acl q.requests n e.grantor = true ∧
      ∃ g ∈ full.acl, reaches n g = true ∧ g.grantable = true ∧
        g.grantee = some e.grantor ∧ g.privilege = e.privilege := by
  obtain ⟨r,request,h⟩ := List.mem_filterMap.mp member
  cases col : r.column with
  | none => simp [allowed,col] at h
  | some n =>
    have listed : n ∈ q.cols := List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨r,request,col⟩)
    cases issuer : p.issuers.lookup n with
    | none => simp [allowed,col,issuer] at h
    | some role =>
      have win := p.winners _ _ issuer listed
      have reg := List.mem_filter.mp (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp win).1)
      cases found : holds q.acl n role r.privilege with
      | false => simp [allowed,col,issuer,found,guard,failure] at h
      | true =>
        simp [allowed,col,issuer,found,guard] at h
        subst e
        refine ⟨n,listed,rfl,(full.agrees _ reg.1).trans reg.2,win,?_⟩
        rw [full.preserved q.explicit]
        obtain ⟨g,prior,grant⟩ := List.any_eq_true.mp found
        simp at grant
        exact ⟨g,prior,grant.1.1.1,grant.1.1.2,grant.1.2,grant.2⟩

/-- Even a role missing from the supplied inventory cannot displace the
chosen grantor. A positive score would require an ACL row naming that
role, and every such grantee must be present in the inventory. -/
theorem Plan.maximum (p : Plan q) (full : Completion s.input q.t)
    (used : n ∈ q.cols) (selected : p.issuers.lookup n = some issuer)
    (eligible : full.member role = true) :
    score full.acl q.requests n role ≤ score full.acl q.requests n issuer ∧
    (0 < score full.acl q.requests n role →
      score full.acl q.requests n role = score full.acl q.requests n issuer →
      role = issuer ∨ issuer = s.input.owners.actor) := by
  by_cases has : 0 < score full.acl q.requests n role
  · have present : role ∈ candidates s.input.owners := by
      unfold score at has
      obtain ⟨bit,requested⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos has)
      have held := (Bool.and_eq_true_iff.mp (List.mem_filter.mp requested).2).1
      obtain ⟨g,seen,why⟩ := List.any_eq_true.mp held
      have eq := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp why).1).2
      have listed := full.grantees q.explicit g seen role (by simp [eq])
      exact List.mem_filter.mpr ⟨listed,(full.agrees _ listed).symm.trans eligible⟩
    have max := best.maximum (p.winners _ _ selected used) present
    rw [full.preserved q.explicit]
    exact ⟨max.1,fun _ => max.2⟩
  · omega

/-- Conversely, no requested privilege held with grant option by the
winning issuer can be omitted, even on a multi-grantee command. -/
theorem Plan.retained (p : Plan q) (full : Completion s.input q.t)
    (requested : r ∈ q.requests) (col : r.column = some n)
    (chosen : p.issuers.lookup n = some issuer) (held : holds full.acl n issuer r.privilege = true) :
    {r with grantor := issuer} ∈ p.changes := by
  rw [full.preserved q.explicit] at held
  change holds q.acl n issuer r.privilege = true at held
  exact List.mem_filterMap.mpr ⟨r,requested,by simp [allowed,col,chosen,held,guard]⟩

def Plan.next (p : Plan q) : State := Authority.resulting (q.t.state s.input) cmd p.changes

structure Transition (q : Request s cmd) where
  plan : Plan q
  independentEdit : safe q.t.selected.row.owner q.acl cmd.edit plan.changes = true
  consistent : wellFormed plan.next = true
  stored : Scope.RoundTrip s cmd [q.t.selected] plan.next

def Transition.output (tr : Transition q) : Scope.Snapshot := Scope.write s cmd [q.t.selected] tr.plan.next

inductive Decision (q : Request s cmd) where
  | denied (closed : closedRoles s.input.owners = true) (failure : ∃ n ∈ q.cols, q.access n = false)
  | forbidden (all : q.cols.all q.access = true) (bad : Authority.illegalOption cmd = true)
  | circularity (plan : Plan q) (option : cmd.edit = .grant true)
      (impossible : ∃ e ∈ plan.changes, cycle s.input.owners q.acl e = true)
  | granted (proof : Transition q)

theorem Decision.refusal (q : Request s cmd) (full : Completion s.input q.t)
    (closed : closedRoles s.input.owners = true) (failure : ∃ n ∈ q.cols, q.access n = false) :
    ¬ ∀ n ∈ q.cols, ordinary full.acl full.member n = true := by
  obtain ⟨n,used,denied⟩ := failure
  intro granted
  have h := granted n used
  rw [access_exact full q.explicit closed q.compatible] at h
  exact Bool.noConfusion (denied.symm.trans h)

theorem Plan.permitted (p : Plan q) (full : Completion s.input q.t) (member : n ∈ q.cols) :
    ordinary full.acl full.member n = true := by
  exact access_preserved full q.explicit (List.all_eq_true.mp p.authorized _ member)

/-- A repeated projection has the same relation inventory, and exactly
the entries obtained by applying the per-column restricted requests. -/
theorem Transition.successor (tr : Transition q)
    (observed : Scope.selected? tr.output cmd = some result) :
    Scope.legal tr.output = true ∧ tr.output.input.owners = s.input.owners ∧
    (projection tr.output.input result).acl.Perm tr.plan.next.acl := by
  have same := Option.some.inj (observed.symm.trans tr.stored.observed)
  subst result
  refine ⟨tr.stored.coherent,?_,tr.stored.entries⟩
  have preserve : ∀ r : Row, patchRow cmd [q.t.selected] tr.plan.next r = r := by
    intro r
    unfold patchRow
    split <;> simp [q.columnsOnly]
  have ident : patchRow cmd [q.t.selected] tr.plan.next = id := funext preserve
  simp [output,Scope.write,patch,ident]

def plan? (q : Request s cmd) (access : q.cols.all q.access = true)
    (legal : Authority.illegalOption cmd = false) : Option (Plan q) := do
  let ⟨issuers,selected⟩ ← (choose? s.input.owners q.acl q.requests q.cols).attach
  if good : q.cols.all (fun n =>
      (issuers.lookup n).any (best s.input.owners q.acl q.requests n)) then
    have witnesses : ∀ n ∈ q.cols, ∃ role, issuers.lookup n = some role ∧
        best s.input.owners q.acl q.requests n role = true := by
      intro n seen
      have h := List.all_eq_true.mp good n seen
      cases eq : issuers.lookup n <;> simp [eq] at h ⊢
      exact h
    return ⟨access,legal,issuers,selected,
      fun n role eq used => by
        obtain ⟨r,found,ok⟩ := witnesses n used
        rwa [Option.some.inj (eq.symm.trans found)],
      fun n used => by
        obtain ⟨r,found,_⟩ := witnesses n used
        exact ⟨r,found⟩⟩
  none

/-- For mixed access avoid assuming attribute order. Earlier attribute
edits must not be able to raise a competing error. -/
def noConflict (q : Request s cmd) :=
  q.cols.all (fun n => !q.access n) || match cmd.edit with
    | .grant option => !option
    | .revoke _ cascade => cascade || q.acl.all (fun g =>
        !g.grantable || !(q.requests.any fun r =>
          g.column == r.column && g.grantee == r.grantee && g.privilege == r.privilege) ||
          independent q.acl g)

def decide? (q : Request s cmd) : Option (Decision q) := do
  if access : q.cols.all q.access then
    match opts : Authority.illegalOption cmd with
    | true => return .forbidden access opts
    | false =>
      let plan ← plan? q access opts
      if opt : cmd.edit = .grant true then
        guard (cmd.grantees.length == 1)
        if bad : plan.changes.any (cycle s.input.owners q.acl) then
          return .circularity plan opt (List.any_eq_true.mp bad)
      if yes : safe q.t.selected.row.owner q.acl cmd.edit plan.changes then
        if ok : wellFormed plan.next then
          return .granted ⟨plan,yes,ok,← Scope.roundTrip? s cmd [q.t.selected] plan.next⟩
    none
  else
    guard (noConflict q)
    if closed : closedRoles s.input.owners then
      if bad : q.cols.any (fun n => !q.access n) then
        return .denied closed (by simpa using bad)
    none

inductive Judgment (s : Scope.Snapshot) (cmd : ObjectPrivileges) where
  | field (sel : Selected) (row : Scope.selected? s cmd = some [sel])
      (bad : Scope.FieldFailure s cmd [sel])
  | request (q : Request s cmd) (decision : Decision q)

structure Checked (source : String) (cmd : ObjectPrivileges) where
  before : Scope.Snapshot
  hasScope : Bool
  supplied : read? source = some (before,hasScope)
  judgment : Judgment before cmd

private theorem projection_of_reader {t : Target} (h : Scope.reader? s cmd sel = some t) :
    t.selected = sel := by
  unfold Scope.reader? at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := h
  rfl

def check? (source : String) (cmd : ObjectPrivileges) : Option (Checked source cmd) := do
  let .objects .table [_] := cmd.targets | none
  let ⟨(s,hasScope),supplied⟩ ← (read? source).attach

  match found : Scope.selected? s cmd with
  | some [sel] =>
    guard (sel.row.owner != s.input.owners.actor && (relation s.input sel.row.oid).isSome)
    if columns : relationWrite cmd = false then
      if let some bad := Scope.fieldFailure? s cmd [sel] then
        return ⟨s,hasScope,supplied,.field sel found bad⟩
      let ⟨t,resolved⟩ ← (Scope.reader? s cmd sel).attach
      let ⟨requests,expanded⟩ ← (edits (t.state s.input) cmd).attach
      guard (!requests.isEmpty && requests.all (·.column.isSome))
      have eq := projection_of_reader resolved
      if ex : Authority.expanded s.input t then
        if compat : !Authority.restrictedSchema s.input.owners ||
            !dataRoles.any (inherits s.input.owners) then
          let q : Request s cmd := ⟨t,by rwa [eq],by rwa [eq],columns,ex,
            fun restricted => by simpa [restricted] using compat,requests,expanded⟩
          return ⟨s,hasScope,supplied,.request q (← decide? q)⟩
    none
  | _ => none

def Checked.result (c : Checked source cmd) :
    Except String (Scope.Snapshot × Issuers × List Entry) :=
  match c.judgment with
  | .field _ _ bad => .error bad.code
  | .request _ answer => match answer with
    | .denied .. => .error "42501"
    | .forbidden .. | .circularity .. => .error "0LP01"
    | .granted proof => .ok (proof.output,proof.plan.issuers,proof.plan.changes)

/-- A public success certifies the exact stored ACL and every emitted
edit against each agreeing completion of the role inventory. -/
theorem Checked.successor (answer : Checked source cmd)
    (reported : answer.result = .ok (out,issuers,entries)) :
    Scope.legal out = true ∧ out.input.owners = answer.before.input.owners ∧
    ∃ (q : Request answer.before cmd) (tr : Transition q),
      out = tr.output ∧ issuers = tr.plan.issuers ∧ entries = tr.plan.changes ∧
      (∀ result, Scope.selected? out cmd = some result →
        (projection out.input result).acl.Perm tr.plan.next.acl) ∧
      ∀ full : Completion answer.before.input q.t, ∀ e ∈ entries,
        full.member e.grantor = true := by
  obtain ⟨s,has,seen,answer⟩ := answer
  cases answer with
  | field => contradiction
  | request req decision =>
    cases decision with
    | denied | forbidden | circularity => contradiction
    | granted tr =>
      have same : (tr.output,tr.plan.issuers,tr.plan.changes) = (out,issuers,entries) :=
        Except.ok.inj reported
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl,rfl,rfl⟩ := same
      have stored := tr.successor tr.stored.observed
      refine ⟨stored.1,stored.2.1,req,tr,rfl,rfl,rfl,fun _ h => (tr.successor h).2.2,?_⟩
      intro full e selected
      obtain ⟨_,_,_,member,_⟩ := tr.plan.authority full selected
      exact member

def conditions := Authority.conditions ++ [
  "Every relationAclColumns entry enumerates all live attributes, including system attributes and every column grant. The issuer is selected separately for each attribute. Only column ACLs can change. Warnings and concurrent changes are external."]

end SQLean.PrivilegeContract.ColumnAuthority
