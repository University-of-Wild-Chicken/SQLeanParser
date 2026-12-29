import SQLean.PrivilegeContract.Spec
import SQLean.ClosedAlter.Spec

/-! Explicit table and sequence grants require *every* named relation,
even on REVOKE when the stored ACL has no matching entry. An expansion
over all relations in a schema can be empty. -/
namespace SQLean.PrivilegeTarget
open Advanced SelectContract PrivilegeContract

def path (s : State) (ref : ConstraintRef) :=
  ClosedAlter.path ref.schema s.searchPath

/-- Only objects in a searched namespace compete for this reference.
TABLE can grant privileges on a sequence through the same name. -/
def Covers (tables : Catalog) (stock : List Name) (s : State) (ref : ConstraintRef) :=
  ∀ o ∈ s.objects, [PrivilegeObjectKind.table,.sequence].contains o.id.kind = true →
    o.id.schema ∈ (path s ref).map some →
    ClosedAlter.Represented tables stock o.id.name

theorem noRelation {ts stock s ref} {k : PrivilegeObjectKind}
    (rel : k = .table ∨ k = .sequence)
    (a : ClosedAlter.Absent ts stock ref.name)
    (complete : Covers ts stock s ref) : resolve s k ref = none := by
  let objects := s.objects.filter fun o => o.id.name == ref.name &&
    [PrivilegeObjectKind.table,.sequence].contains o.id.kind
  have miss : ((path s ref).map some).find? (fun ns => objects.any (fun o => o.id.schema == ns)) = none := by
    apply List.find?_eq_none.mpr
    intro ns mem hit
    obtain ⟨o,hit,nsEq⟩ := List.any_eq_true.mp hit
    obtain ⟨inState,matched⟩ := List.mem_filter.mp hit
    obtain ⟨named,kind⟩ := Bool.and_eq_true_iff.mp matched
    exact a.excludes ((eq_of_beq named) ▸ complete o inState kind ((eq_of_beq nsEq).symm ▸ mem))
  have schemas : (if ref.schema.isSome then [ref.schema] else s.searchPath.map some) =
      (path s ref).map some := by
    cases h : ref.schema <;> simp [path,ClosedAlter.path,h,List.singleton]
  have ns : namespaced k = true := by rcases rel with rfl | rfl <;> rfl
  have shared : (k == .table || k == .sequence) = true := by rcases rel with rfl | rfl <;> rfl
  unfold objects at miss
  simp only [resolve,ns,Bool.not_true,Bool.false_eq_true,↓reduceIte,schemas,shared,miss,guard]
  repeat' first | rfl | split

def Required (cmd : ObjectPrivileges) (ref : ConstraintRef) : Prop :=
  ∃ k refs, cmd.targets = .objects k refs ∧ (k = .table ∨ k = .sequence) ∧ ref ∈ refs

private theorem missingMember {xs : List α} {f : α → Option β}
    (mem : x ∈ xs) (miss : f x = none) : xs.mapM f = none := by
  induction xs with
  | nil => contradiction
  | cons first rest ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · simp [List.mapM_cons,miss]
    · cases e : f first <;> simp [List.mapM_cons,e,ih later]

theorem noTargets {ts stock s cmd ref}
    (a : ClosedAlter.Absent ts stock ref.name) (complete : Covers ts stock s ref)
    (need : Required cmd ref) : targets s cmd.targets = none := by
  obtain ⟨k,refs,h,rel,member⟩ := need
  have miss : grantTarget s k ref = none := by
    have table : resolve s .table ref = none := noRelation (.inl rfl) a complete
    have seq : resolve s .sequence ref = none := noRelation (.inr rfl) a complete
    rcases rel with rfl | rfl <;> simp [grantTarget,table,seq]
  rw [h,targets]
  split
  · rfl
  · exact missingMember member miss

theorem excludes {ts stock s cmd ref}
    (a : ClosedAlter.Absent ts stock ref.name) (complete : Covers ts stock s ref)
    (need : Required cmd ref) : ¬ Nonempty (Certificate (some s) cmd) := by
  rintro ⟨cert⟩
  obtain ⟨_,_,selected,_⟩ := cert.valid.transition
  rw [← Option.some.inj cert.supplied,noTargets a complete need] at selected
  contradiction

end SQLean.PrivilegeTarget
