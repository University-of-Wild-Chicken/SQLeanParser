import SQLean.PrivilegeContract.OwnerRevocations

/-! An unreported ACL need not be a default ACL. An owner can still
grant privileges, and can revoke its own or PUBLIC's rights without
invalidating any dependent grant option. Compute the operation on the
unknown expanded ACL, with a validity proof for every direct completion. -/
namespace SQLean.PrivilegeContract.Symbolic
open Advanced OwnerEdits

private def key (a : Entry) := (a.object,a.column,a.privilege,a.grantee,a.grantor)

private theorem slot_of_key (h : key a = key b) : sameSlot a b = true := by
  have obj : (a.object == a.object) = true := by
    cases a.object with
    | mk k n s =>
      change ((k == k && (n == n && s == s)) = true)
      simp
      cases k <;> rfl
  simp [key] at h
  simp [sameSlot,← h.1,← h.2.1,← h.2.2.1,← h.2.2.2.1,← h.2.2.2.2,obj]

/-- A singleton check establishes role and object membership and the
privilege mask, including the prohibition on options for PUBLIC. -/
def safe (s : State) (option : Bool) (r : Entry) :=
  wellFormed {s with acl := [{r with grantable := option}]}

private theorem grant_one (s : State) (option : Bool) (r : Entry)
    (valid : safe s option r = true) (wf : wellFormed s = true) :
    wellFormed {s with acl := applyOne (.grant option) s.acl r} = true := by
  simp only [safe,wellFormed,Bool.and_eq_true,decide_eq_true_eq] at valid wf ⊢
  obtain ⟨⟨rest,attrs⟩,slots⟩ := wf
  have request := List.all_eq_true.mp valid.1.2 _ List.mem_cons_self
  simp only [applyOne]
  split
  · refine ⟨⟨rest,?_⟩,?_⟩
    · simp only [List.all_eq_true,List.mem_map]
      rintro _ ⟨e,prior,rfl⟩
      have ok := List.all_eq_true.mp attrs e prior
      split
      · rename_i same
        simp only [sameSlot,Bool.and_eq_true] at same
        simp only [Bool.and_eq_true] at ok request ⊢
        refine ⟨⟨ok.1.1,?_⟩,ok.2⟩
        have eq := eq_of_beq same.1.2
        rw [← eq]
        cases option
        · simpa [eq] using ok.1.2
        · simpa using request.1.2
      exact ok
    · simp only [List.map_map]
      refine Eq.mpr (congrArg List.Nodup ?_) slots
      apply congrArg (List.map · s.acl)
      funext e
      simp only [Function.comp_apply]
      split <;> rfl
  · rename_i fresh
    refine ⟨⟨rest,by rw [List.all_append,attrs,Bool.true_and]; exact valid.1.2⟩,?_⟩
    rw [List.map_append,List.map_singleton,List.nodup_append]
    refine ⟨slots,by simp,?_⟩
    intro k left j right eq
    subst j
    obtain ⟨e,old,rfl⟩ := List.mem_map.mp left
    apply fresh
    exact List.any_eq_true.mpr ⟨e,old,slot_of_key (List.mem_singleton.mp right).symm⟩

theorem grant_many (s : State) (option : Bool) (requests : List Entry)
    (valid : requests.all (safe s option) = true) (wf : wellFormed s = true) :
    wellFormed {s with acl := requests.foldl (applyOne (.grant option)) s.acl} = true := by
  induction requests generalizing s with
  | nil => exact wf
  | cons r rest ih =>
    simp only [List.all_cons,Bool.and_eq_true] at valid
    obtain ⟨first,tail⟩ := valid
    exact ih {s with acl := applyOne (.grant option) s.acl r} tail (grant_one s option r first wf)

private def kind (row : Row) : Option PrivilegeObjectKind := do
  match row.catalog with
  | "pg_namespace" =>
    guard (!row.name.startsWith "pg_")
    return .schema
  | "pg_database" => return .database
  | "pg_tablespace" => return .tablespace
  | "pg_foreign_data_wrapper" => return .foreignWrapper
  | "pg_foreign_server" => return .foreignServer
  | "pg_type" =>
    guard (!row.implicitArray)
    if row.kind == "d" then return .domain
    guard (["b","c","e","r","m"].contains row.kind)
    return .typeName
  | _ => none

private def select (o : Partial.Inventory) (k : PrivilegeObjectKind)
    (r : ConstraintRef) : Option Selected := do
  let row ← Partial.target o k r
  let actual ← kind row
  guard (actual == k || (actual == .domain && k == .typeName))
  guard (row.owner == o.actor && row.schema.all (fun n => !n.startsWith "pg_"))
  return ⟨row,⟨actual,row.name,row.schema⟩,[]⟩

/-- Build the names and object identities used by the expansion.
No ACL, including the physical default, is assumed in this state. -/
def projection? (inp : Input) (cmd : ObjectPrivileges) : Option State := do
  let o := inp.owners
  let .objects k refs := cmd.targets | none
  guard (!refs.isEmpty)
  guard ((Partial.probes cmd).dropLast.all (fun p => p.inspect o cmd == .pass))
  guard (cmd.edit matches .grant _ || independentRevoke o cmd)
  let rows := (← refs.mapM (select o k)).eraseDups
  guard (rows.all fun s => s.row.acl.isNone)
  return {projection inp rows with acl := []}

def checkedRequests (s : State) (cmd : ObjectPrivileges) (requests : List Entry) :=
  match cmd.edit with
  | .grant option => requests.all (safe s option)
  | .revoke .. => true

structure Action (source : String) (cmd : ObjectPrivileges) where
  input : Input
  supplied : input? source = some input
  base : State
  resolved : projection? input cmd = some base
  witness : State
  valid : Valid base cmd witness
  requests : List Entry
  expanded : edits base cmd = some requests
  safeRequests : checkedRequests base cmd requests = true

def Action.apply (t : Action source cmd) (acl : List Entry) :=
  t.requests.foldl (applyOne cmd.edit) acl

/-- ACL storage order does not affect the grant set. -/
theorem Action.perm (t : Action source cmd) (h : a.Perm b) :
    (t.apply a).Perm (t.apply b) := by
  unfold apply
  induction t.requests generalizing a b with
  | nil => exact h
  | cons r rest ih =>
    simp only [List.foldl_cons]
    apply ih
    cases cmd.edit with
    | revoke opt _ =>
      cases opt <;> simp only [applyOne]
      · exact h.filter _
      · exact h.map _
    | grant _ =>
      simp only [applyOne,h.any_eq (f := sameSlot r)]
      split
      · exact h.map _
      · exact h.append_right _

/-- Preserve other objects, recipients, grantors and privilege bits
even if those grants were absent from the original projection. -/
theorem Action.preserve (t : Action source cmd) (entry : Entry) (old : entry ∈ acl)
    (unaffected : ∀ r ∈ t.requests, affected r entry = false) : entry ∈ t.apply acl := by
  unfold apply
  generalize t.requests = requests at unaffected ⊢
  induction requests generalizing acl with
  | nil => exact old
  | cons r rest ih =>
    have skip := unaffected r List.mem_cons_self
    have other : sameSlot r entry = false := by
      simp only [affected,Bool.or_eq_false_iff] at skip
      exact skip.1
    simp only [List.foldl_cons]
    apply ih _ (fun a mem => unaffected a (List.mem_cons_of_mem _ mem))
    cases cmd.edit with
    | grant _ =>
      simp only [applyOne]
      split
      · exact List.mem_map.mpr ⟨entry,old,by simp [other]⟩
      · exact List.mem_append_left _ old
    | revoke opt _ =>
      cases opt
      · exact List.mem_filter.mpr ⟨old,by simp [skip]⟩
      · exact List.mem_map.mpr ⟨entry,old,by simp [skip]⟩

/-- An arbitrary expanded ACL may supply rights absent from a physical
default. The selected objects and role names are held fixed. -/
structure Completion (base : State) (acl : List Entry) : Prop where
  wf : wellFormed {base with acl} = true
  direct : acl.all (fun e => e.grantor == base.currentUser) = true

theorem Action.complete (t : Action source cmd) (given : Completion t.base acl) :
    Valid {t.base with acl} cmd {t.base with acl := t.apply acl} := by
  obtain ⟨objs,_,found,written,issuer,owned,ok,_⟩ := t.valid.transition
  rw [Option.some.inj (written.symm.trans t.expanded)] at ok
  refine ⟨given.wf,t.valid.maskOK,⟨objs,t.requests,found,t.expanded,issuer,?_,ok,rfl⟩,?_⟩
  · refine List.all_eq_true.mpr fun o mem => ?_
    have eq := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp owned o mem) |>.1
    refine (Bool.and_eq_true _ _).mpr ⟨eq,List.all_eq_true.mpr fun e prior => ?_⟩
    simp [eq_of_beq eq,List.all_eq_true.mp given.direct e prior]
  · have checked := t.safeRequests
    unfold apply
    cases kind : cmd.edit with
    | grant option =>
      simp only [checkedRequests,kind] at checked
      exact grant_many {t.base with acl} option t.requests checked given.wf
    | revoke options cascade =>
      exact ColumnEffect.wellFormed ⟨options,cascade,t.requests⟩ _ given.wf

theorem Action.unique (t : Action source cmd) (given : Completion t.base acl)
    (other : Valid {t.base with acl} cmd out) : out.acl = t.apply acl := by
  rw [deterministic other (t.complete given)]

def check? (source : String) (cmd : ObjectPrivileges) (fuel : Nat) : Option (Action source cmd) := do
  let ⟨inp,supplied⟩ ← (input? source).attach
  let ⟨base,found⟩ ← (projection? inp cmd).attach
  let cert ← (PrivilegeContract.check (some base) cmd fuel).toOption
  let ⟨requests,expanded⟩ ← (edits base cmd).attach
  if safeRequests : checkedRequests base cmd requests then
    have same := Option.some.inj cert.supplied
    return ⟨inp,supplied,base,found,cert.after,by simpa only [← same] using cert.valid,requests,expanded,safeRequests⟩
  none

structure BadOption (source : String) (cmd : ObjectPrivileges) where
  input : Input
  supplied : input? source = some input
  base : State
  resolved : projection? input cmd = some base
  requests : List Entry
  expanded : edits base cmd = some requests
  bad : requests.all (fun e => !(cmd.edit == .grant true) || e.grantee.isSome) = false

theorem BadOption.excludes (h : BadOption source cmd) :
    ¬ Valid {h.base with acl} cmd out := by
  intro valid
  obtain ⟨_,_,_,expanded,_,_,allowed,_⟩ := valid.transition
  have translated : edits {h.base with acl} cmd = some h.requests := h.expanded
  rw [Option.some.inj (expanded.symm.trans translated),h.bad] at allowed
  contradiction

def badOption? (source : String) (cmd : ObjectPrivileges) : Option (BadOption source cmd) := do
  guard (cmd.edit == .grant true && cmd.grantees.contains .publicRole)
  let ⟨inp,supplied⟩ ← (input? source).attach
  let ⟨base,found⟩ ← (projection? inp cmd).attach
  guard (wellFormed base)
  let ⟨requests,expanded⟩ ← (edits base cmd).attach
  if bad : requests.all (fun e => !(cmd.edit == .grant true) || e.grantee.isSome) = false then
    return ⟨inp,supplied,base,found,requests,expanded,bad⟩
  none

def conditions := Partial.conditions ++ [
  "On the selected nonrelation objects, use complete expanded ACLs with direct owner grants over the supplied roles. Apply objectAclAction to those ACLs. An omitted ACL does not denote a physical default. Refresh effective access after applying the edits."]

end SQLean.PrivilegeContract.Symbolic
