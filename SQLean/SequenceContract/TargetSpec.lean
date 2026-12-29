import SQLean.SequenceContract.Spec
import SQLean.ClosedAlter.Spec

/-! A sequence and the table owning it both live in pg_class. The
sequence guard can bypass the entire OWNED BY check. -/
namespace SQLean.SequenceContract.Target
open Advanced NominalContract

def Complete (tables : Catalog) (stock : List Name) (s : State) (ref : SequenceName) : Prop :=
  ∀ id ∈ s.types.relations, id.schema ∈ (ref.schema.map List.singleton).getD s.types.searchPath →
    ClosedAlter.Represented tables stock id.name

private theorem sameId (a b : Identity) (eq : (a == b) = true) : a = b := by
  cases a; cases b
  change (_ && _) = true at eq
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  simp [eq]

theorem absent (a : ClosedAlter.Absent tables stock ref.name)
    (cover : Complete tables stock s ref) : findRelation s ref = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro id found
  change findRelation s ref = some id at found
  obtain ⟨_,k,_,visible,hit,_⟩ := List.findSome?_eq_some_iff.mp found
  have key := List.find?_some hit
  have eq := sameId id ⟨k,ref.name⟩ key
  subst id
  exact a.excludes (cover _ (List.mem_of_find?_eq_some hit) (by simp [visible]))

theorem noAlter (miss : findRelation s ref = none) :
    ¬ TransitionWith grants s ts actor ⟨false,false,ref,opts,.permanent⟩ out := by
  intro step
  cases step with
  | alter _ _ bound => rw [miss] at bound; contradiction

theorem skip (miss : findRelation s ⟨none,n⟩ = none)
    (complete : closed s ⟨none,n⟩ = true) (nonempty : opts ≠ []) :
    TransitionWith grants s ts actor ⟨false,true,⟨none,n⟩,opts,.permanent⟩ s :=
  .missing complete rfl miss nonempty

private theorem noOwner {id : Identity} (miss : findRelation s col.table = none)
    (attaches : ownedOption opts = some (some col)) :
    ¬ Ownership s ts id owner old (ownedOption opts) owned := by
  rw [attaches]
  intro h
  cases h with
  | attach _ _ bound => rw [miss] at bound; contradiction

theorem noWrite (miss : findRelation s col.table = none)
    (attaches : ownedOption opts = some (some col)) :
    ¬ TransitionWith grants s ts actor ⟨create,false,ref,opts,kind⟩ out := by
  intro step
  cases step with
  | create _ _ _ _ _ _ _ _ _ _ dep | alter _ _ _ _ _ _ _ _ _ _ dep => exact noOwner miss attaches dep

end SQLean.SequenceContract.Target
