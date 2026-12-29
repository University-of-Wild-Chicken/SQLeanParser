import SQLean.RenameContract.Checker
import SQLean.DDLContract.SchemaCreate

/-! A closed pg_class namespace can settle the IF EXISTS branch of a
rename without a role, dependency or member inventory. A present parent
does not establish the existence of any particular column or constraint. -/
namespace SQLean.RenameContract.Lookup
open Advanced

structure Request where
  schema : Option Name
  parent : Name
  relation : Bool
  slot : Slot
  deriving Repr, BEq

def request? (cmd : RenameCommand) : Option Request := do
  let slot ← slot? cmd
  match cmd with
  | .rename (.relation _ _ t m) _ =>
    guard t.database.isNone
    return ⟨t.schema,t.name,m == .relation,slot⟩
  | .rename (.attached _ _ [n] _) _ => return ⟨none,n,false,slot⟩
  | .rename (.attached _ _ [k,n] _) _ => return ⟨some k,n,false,slot⟩
  | _ => none

def path (r : Request) (names : List Name) := (r.schema.map List.singleton).getD names

def inScope (ns : TableNamespace.State) (r : Request) : Bool :=
  [r.parent,r.slot.old,r.slot.fresh].all TableNamespace.idOK &&
    (path r ns.searchPath).all fun k =>
      ns.searchPath.contains k && k != "pg_temp" && !k.startsWith "pg_temp_"

def occupied (ns : TableNamespace.State) (k n : Name) := ns.relations.contains (k,n)

def rows (s : State) (k n : Name) := s.owners.objects.filter fun o =>
  o.catalog == "pg_class" && o.schema == some k && o.name == n

/-- Exactly one pg_class row per occupied name within each visible schema. -/
structure Matches (ns : TableNamespace.State) (s : State) : Prop where
  samePath : s.owners.searchPath = ns.searchPath
  visible : ∀ k ∈ ns.searchPath, s.owners.usableSchemas.contains k = true
  complete : ∀ k ∈ ns.searchPath, ∀ n,
    (rows s k n).length = if occupied ns k n then 1 else 0

def first (ns : TableNamespace.State) (r : Request) :=
  (path r ns.searchPath).find? fun k => occupied ns k r.parent

private theorem visible_of_mem (scope : inScope ns r = true) (mem : k ∈ path r ns.searchPath) :
    k ∈ ns.searchPath := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp scope).2 k mem
  simp only [Bool.and_eq_true,List.contains_iff_mem] at h
  exact h.1.1

/-- The same pg_class lookup used by RenameContract.transition. -/
def lookup (s : State) (r : Request) := ObjectOwnerContract.lookup s.owners "pg_class" true
  (r.schema.toList ++ [r.parent]) (fun _ => true)

private def selectRow (s : State) (n : Name) (names : List Name) :
    Option ObjectOwnerContract.Object := do
  let [o] ← (names.map fun k => rows s k n).find? (!·.isEmpty) | none
  return o

private theorem lookup_eq (same : Matches ns s) (scope : inScope ns r = true) :
    lookup s r = selectRow s r.parent (path r ns.searchPath) := by
  cases e : r.schema with
  | none =>
    simp [lookup, ObjectOwnerContract.lookup, selectRow, e, path, same.samePath, rows,
      Bind.bind, Option.bind, pure]
    rfl
  | some k =>
    have usable := same.visible k (visible_of_mem scope (by simp [path,e,List.singleton]))
    simp [lookup, ObjectOwnerContract.lookup, selectRow, e, path, List.singleton, List.contains_iff_mem.mp usable, rows,
      Bind.bind, Option.bind, pure, guard]
    rfl

private theorem select_agrees (same : Matches ns s) (n : Name) (names : List Name)
    (within : ∀ k ∈ names, k ∈ ns.searchPath) :
    (selectRow s n names).map (·.schema) = (names.find? fun k => occupied ns k n).map some := by
  induction names with
  | nil => rfl
  | cons k ks ih =>
    have tail := ih (fun x mem => within x (by simp [mem]))
    have count := same.complete k (within k (by simp)) n
    cases h : rows s k n with
    | nil =>
      simp [h] at count
      simp [selectRow,h,count] at tail ⊢
      exact tail
    | cons o rest =>
      have id : o.schema = some k := by
        have found : o ∈ rows s k n := by simp [h]
        simp [rows] at found
        exact found.2.1.2
      cases flag : occupied ns k n with
      | false => simp [flag,h] at count
      | true =>
        simp [h,flag] at count
        simp [selectRow, h, flag, count, id]

/-- Name resolution agrees with the full address lookup, including
shadowing. A different schema in the path may contain the destination. -/
theorem first_agrees (same : Matches ns s) (scope : inScope ns r = true) :
    (lookup s r).map (·.schema) = (first ns r).map some := by
  rw [lookup_eq same scope]
  exact select_agrees same _ _ fun _ mem => visible_of_mem scope mem

/-- A write still needs the full catalog to establish authority, the
object's kind, membership, dependencies and the resulting changes. -/
inductive Branch where
  | unchanged (catalog : Output)
  | write (schema : Name)

/-- Once the parent resolves there is no IF EXISTS escape. The occupied
member list is existential, so failure excludes every choice of members.
A relation also needs a free pg_class name in the selected schema. -/
inductive Admits (s : State) (r : Request) : Branch → Prop
  | skip (miss : lookup s r = none)
      (guarded : r.slot.guarded = true) : Admits s r (.unchanged (project s))
  | write (k : Name) (hit : (lookup s r).map (·.schema) = some (some k))
      (allocation : Allocation {r.slot with guarded := false})
      (vacancy : r.relation = true → rows s k r.slot.fresh = []) :
      Admits s r (.write k)

inductive Decision where
  | skipped | missing | collision
  deriving Repr, BEq

def resolve? (ns : TableNamespace.State) (r : Request) : Option Decision :=
  match first ns r with
  | none => some (if r.slot.guarded then .skipped else .missing)
  | some k =>
    if r.slot.old == r.slot.fresh || (r.relation && occupied ns k r.slot.fresh) then
      some .collision
    else none

/-- For a well-scoped request, lookup defers exactly when the name
requirements admit a write. Other prerequisites can still reject it. -/
theorem unresolved_iff (same : Matches ns s) (scope : inScope ns r = true) :
    resolve? ns r = none ↔ ∃ k, Admits s r (.write k) := by
  have agrees := first_agrees same scope
  constructor
  · intro pending
    unfold resolve? at pending
    split at pending
    · contradiction
    · rename_i k hit
      split at pending
      · contradiction
      · rename_i free
        rw [hit] at agrees
        simp at free
        refine ⟨k,.write k agrees ((allocation_iff _).mpr ?_) ?_⟩
        · simp [Slot.conflict,free.1]
        · intro cls
          have visible := visible_of_mem scope (List.mem_of_find?_eq_some hit)
          have count := same.complete k visible r.slot.fresh
          simpa [free.2 cls] using count
  · rintro ⟨k,step⟩
    cases step with
    | write k hit allocation vacancy =>
      rw [agrees] at hit
      have hit : first ns r = some k := by simpa using hit
      have visible := visible_of_mem scope (List.mem_of_find?_eq_some hit)
      have fresh := (allocation_iff _).mp allocation
      simp only [Slot.conflict,Bool.not_false,Bool.true_and] at fresh
      cases e : r.relation with
      | false => simp [resolve?,hit,e,fresh]
      | true =>
        have free : occupied ns k r.slot.fresh = false := by
          have count := same.complete k visible r.slot.fresh
          simpa [vacancy e] using count
        simp [resolve?,hit,free,fresh]

structure Checked (src : String) (cmd : RenameCommand) where
  ns : TableNamespace.State
  supplied : DDLContract.SchemaCreate.namesOnly? src = some ns
  request : Request
  target : request? cmd = some request
  scope : inScope ns request = true
  decision : Decision
  examined : resolve? ns request = some decision

def inspect? (src : String) (cmd : RenameCommand) : Option (Checked src cmd) := do
  match supplied : DDLContract.SchemaCreate.namesOnly? src, target : request? cmd with
  | some n, some r =>
    if scope : inScope n r then
      match examined : resolve? n r with
      | some d => return ⟨n,supplied,r,target,scope,d,examined⟩
      | none => none
    else none
  | _, _ => none

theorem Checked.skipped (c : Checked src cmd) (same : Matches c.ns s)
    (skip : c.decision = .skipped) : Admits s c.request after ↔ after = .unchanged (project s) := by
  have h := c.examined
  rw [skip] at h
  unfold resolve? at h
  have agrees := first_agrees same c.scope
  split at h
  · rename_i absent
    simp [absent] at agrees
    split at h
    · rename_i guarded
      refine ⟨?_,fun eq => eq ▸ .skip agrees guarded⟩
      intro step
      cases step with
      | skip => rfl
      | write _ found => simp [agrees] at found
    · simp at h
  · split at h <;> simp at h

theorem Checked.missing (c : Checked src cmd) (same : Matches c.ns s)
    (miss : c.decision = .missing) :
    lookup s c.request = none ∧ c.request.slot.guarded = false := by
  have h := c.examined
  rw [miss] at h
  unfold resolve? at h
  have agrees := first_agrees same c.scope
  split at h
  · rename_i absent
    simp [absent] at agrees
    rw [agrees]
    split at h
    · simp at h
    · rename_i noGuard
      exact ⟨rfl,Bool.eq_false_iff.mpr noGuard⟩
  · split at h <;> simp at h

theorem Checked.excludes (c : Checked src cmd) (same : Matches c.ns s)
    (failed : c.decision ≠ .skipped) : ¬ ∃ after, Admits s c.request after := by
  rintro ⟨after,step⟩
  have h := c.examined
  have agrees := first_agrees same c.scope
  unfold resolve? at h
  cases step with
  | skip miss guarded =>
    rw [miss] at agrees
    have absent : first c.ns c.request = none := by simpa using agrees.symm
    rw [absent] at h
    simp [guarded,Ne.symm failed] at h
  | write k hit allocation vacancy =>
    have pending := (unresolved_iff same c.scope).mpr ⟨k,.write k hit allocation vacancy⟩
    rw [c.examined] at pending
    contradiction

end SQLean.RenameContract.Lookup
