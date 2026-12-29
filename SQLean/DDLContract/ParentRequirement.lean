import SQLean.DDLContract.TableStorageSpec

namespace SQLean.DDLContract.TableStorage
open Advanced SelectContract TableNamespace

/-- In any coherent storage, a usable inheritance parent is supplied
directly. A partition root is supplied via its stored properties. -/
theorem Parent.supplied {st : State} {s : TableNamespace.State} {tables : Catalog}
    {id : ObjectName} (r : Parent) (coherent : st.coherent s tables = true)
    (candidate : id ∈ r.candidates st) :
    ∃ t ∈ tables, t.schema = some id.1 ∧ t.name = id.2 := by
  simp only [State.coherent, Bool.and_eq_true] at coherent
  have supplied : tables.any (fun t => t.schema == some id.1 && t.name == id.2) = true := by
    cases r with
    | inherited _ => exact List.all_eq_true.mp coherent.1.1.1.1.1.1.2 id candidate
    | partition _ =>
      obtain ⟨row,stored,matching⟩ :=
        List.any_eq_true.mp (List.all_eq_true.mp coherent.2 id candidate)
      have same : row.id = id := eq_of_beq (Bool.and_eq_true_iff.mp matching).1
      subst id
      have props := List.all_eq_true.mp coherent.1.1.2 row stored
      simp only [Bool.and_eq_true] at props
      exact props.1.1.1.1.1
  simpa using supplied

theorem Certificate.parentListed (cert : Certificate p tables ps s st c)
    (r : Parent) (required : r ∈ parents c) : ∃ t ∈ tables, t.name = r.ref.name := by
  obtain ⟨id,candidate,matching⟩ :=
    List.any_eq_true.mp (List.all_eq_true.mp cert.registered r required)
  obtain ⟨t,member,_,name⟩ := r.supplied cert.input.2.1 candidate
  exact ⟨t,member,name.trans (eq_of_beq matching)⟩

/-- A witness against every completion of the supplied parent names.
Search path, privileges, type names and storage metadata may vary. -/
structure Missing (tables : Catalog) (c : CreateTable) where
  parent : Parent
  required : parent ∈ parents c
  absent : ¬ ∃ t ∈ tables, t.name = parent.ref.name

/-- A compact row may omit its schema. A completion can fill that detail,
alter visibility, supply full storage or add unrelated tables. It cannot
add an unlisted usable parent with the missing name. -/
theorem Missing.excludesCompletion (w : Missing tables c) {completed : Catalog}
    (covers : ∀ t ∈ completed, t.name = w.parent.ref.name → ∃ row ∈ tables, row.name = t.name) :
    ¬ Nonempty (Certificate p completed ps s st c) := by
  rintro ⟨cert⟩
  obtain ⟨t,member,same⟩ := cert.parentListed w.parent w.required
  obtain ⟨row,listed,name⟩ := covers t member same
  exact w.absent ⟨row,listed,name.trans same⟩

theorem Missing.excludes (w : Missing tables c) :
    ¬ Nonempty (Certificate p tables ps s st c) :=
  w.excludesCompletion (fun t member _ => ⟨t,member,rfl⟩)

end SQLean.DDLContract.TableStorage
