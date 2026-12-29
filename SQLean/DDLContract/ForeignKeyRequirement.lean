import SQLean.DDLContract.TableStorageSpec

namespace SQLean.DDLContract.TableStorage
open Advanced SelectContract TableNamespace

/-- Necessary name and column membership, independent of key eligibility,
comparison operators and which schemas are visible. -/
def ForeignKeyRequest.candidate (r : ForeignKeyRequest) (t : CatalogTable) : Bool :=
  t.name == r.target.name && hasColumns t r.keyNames

theorem ForeignKeyRequest.listed (r : ForeignKeyRequest) {tables : Catalog}
    {owner : ObjectName} {fk : ForeignKeyDetails}
    (linked : r.linked tables owner fk = true) (external : r.target.name ≠ owner.2) :
    ∃ t ∈ tables, r.candidate t = true := by
  simp only [ForeignKeyRequest.linked, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at linked
  obtain ⟨⟨name,keys⟩,source⟩ := linked
  rcases source with same | supplied
  · exact (external (name.symm.trans (congrArg Prod.snd same))).elim
  obtain ⟨t,member,properties⟩ := List.any_eq_true.mp supplied
  simp only [Bool.and_eq_true,beq_iff_eq] at properties
  refine ⟨t, member, Bool.and_eq_true_iff.mpr ⟨by simp [properties.1.2, name], ?_⟩⟩
  rcases keys with none | given
  · simp [hasColumns,List.isEmpty_iff.mp none]
  · rw [← given]
    exact properties.2

theorem Certificate.foreignKeyListed (cert : Certificate p tables ps s st c)
    (r : ForeignKeyRequest) (written : r ∈ foreignKeys c) (fresh : c.ifNotExists = false)
    (external : r.target.name ≠ c.name) : ∃ t ∈ tables, r.candidate t = true := by
  have deps := cert.dependencies
  simp only [foreignKeysInstalled,fresh,Bool.false_and,Bool.false_or] at deps
  obtain ⟨row,_,owned⟩ := List.any_eq_true.mp (List.all_eq_true.mp deps r written)
  obtain ⟨name,found⟩ := Bool.and_eq_true_iff.mp owned
  obtain ⟨ct,_,installed⟩ := List.any_eq_true.mp found
  have linked := (Bool.and_eq_true_iff.mp installed).2
  cases ctFK : ct.foreignKey with
  | none => simp [ctFK] at linked
  | some fk =>
    simp only [ctFK,Option.any_some] at linked
    exact r.listed linked (by rw [eq_of_beq name]; exact external)

structure MissingReference (tables : Catalog) (c : CreateTable) where
  request : ForeignKeyRequest
  written : request ∈ foreignKeys c
  fresh : c.ifNotExists = false
  external : request.target.name ≠ c.name
  unavailable : ¬ ∃ t ∈ tables, request.candidate t = true

/-- The compact catalog lists the name and live attributes of each usable
target. It may omit schema identifiers and non-table objects. -/
def coversTargets (tables completed : Catalog) (name : Name) : Prop :=
  ∀ t ∈ completed, t.name = name → ∃ row ∈ tables, row.name = t.name ∧
    ∀ col ∈ t.columns, ∃ known ∈ row.columns, known.name = col.name

theorem MissingReference.excludesCompletion (w : MissingReference tables c)
    {completed : Catalog} (coverage : coversTargets tables completed w.request.target.name) :
    ¬ Nonempty (Certificate p completed ps s st c) := by
  rintro ⟨cert⟩
  obtain ⟨t,member,available⟩ := cert.foreignKeyListed w.request w.written w.fresh w.external
  obtain ⟨name,fields⟩ := Bool.and_eq_true_iff.mp available
  obtain ⟨row,listed,same,all⟩ := coverage t member (eq_of_beq name)
  refine w.unavailable ⟨row,listed,Bool.and_eq_true_iff.mpr ⟨by rw [same]; exact name, ?_⟩⟩
  apply List.all_eq_true.mpr
  intro key requested
  obtain ⟨col,present,found⟩ := List.any_eq_true.mp (List.all_eq_true.mp fields key requested)
  obtain ⟨known,stored,matching⟩ := all col present
  exact List.any_eq_true.mpr ⟨known,stored,by rw [matching]; exact found⟩

theorem MissingReference.excludes (w : MissingReference tables c) :
    ¬ Nonempty (Certificate p tables ps s st c) :=
  w.excludesCompletion (fun t member _ => ⟨t,member,rfl,fun col mem => ⟨col,mem,rfl⟩⟩)

end SQLean.DDLContract.TableStorage
