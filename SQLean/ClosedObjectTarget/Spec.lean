import SQLean.CatalogObjectContract.Spec
import SQLean.CommentContract.Spec
import SQLean.ClosedAlter.Spec

/-! A compact, complete list of possible relation names suffices to prove
that a richer object catalog cannot resolve an absent pg_class target.
The rename and security label specifications use different lookup algorithms. -/
namespace SQLean.ClosedObjectTarget
open SelectContract Advanced

/-- Only rows of pg_class in the searched schemas need coverage. -/
def Covers {α : Type} (tables : Catalog) (stock : List Name)
    (rows : List α) (kind name : α → Name) (schema : α → Option Name)
    (scopes : List Name) : Prop :=
  ∀ o ∈ rows, kind o = "pg_class" → ∀ k ∈ scopes, schema o = some k →
    ClosedAlter.Represented tables stock (name o)

namespace Renames
open RenameContract

def Complete (tables : Catalog) (stock : List Name) (s : State) (ns : Option Name) :=
  Covers tables stock s.owners.objects (·.catalog) (·.name) (·.schema)
    (ClosedAlter.path ns s.owners.searchPath)

/-- The owner inventory resolves exactly one matching pg_class row in
the first occupied schema. Every candidate list for this name is empty. -/
theorem absent {s : State} {ns : Option Name} (a : ClosedAlter.Absent ts stock n)
    (all : Complete ts stock s ns) :
    ObjectOwnerContract.lookup s.owners "pg_class" true (ns.toList ++ [n]) (fun _ => true) = none := by
  have empty (k : Name) (mem : k ∈ ClosedAlter.path ns s.owners.searchPath) :
      s.owners.objects.filter (fun o => o.catalog == "pg_class" && o.schema == some k && o.name == n) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro o present
    simp only [Bool.and_eq_true,beq_iff_eq]
    rintro ⟨⟨cat,sc⟩,eq⟩
    exact a.excludes (eq ▸ all o present cat k mem sc)
  cases ns with
  | none =>
    have found : (s.owners.searchPath.map (fun k => s.owners.objects.filter (fun o =>
        o.catalog == "pg_class" && o.schema == some k && o.name == n))).find? (!·.isEmpty) = none := by
      apply List.find?_eq_none.mpr
      intro rows present
      obtain ⟨k,mem,rfl⟩ := List.mem_map.mp present
      simp [empty k mem]
    simp [ObjectOwnerContract.lookup, Bind.bind, Option.bind, pure, Function.comp_def, -List.find?_map, found]
  | some k =>
    have vac := empty k (by simp [ClosedAlter.path,List.singleton])
    by_cases ok : k ∈ s.owners.usableSchemas <;>
      simp [ObjectOwnerContract.lookup, Bind.bind, Option.bind, pure, guard, ok, vac] <;> rfl

/-- A guarded relation miss certifies the unchanged projected output. -/
theorem skipped {s : State} {k : RelationCommandKind} {m : RenameMember}
    {name n : Name} {inh : TruncateInheritance}
    (a : ClosedAlter.Absent ts stock name) (all : Complete ts stock s none)
    (closed : covered s "pg_class" name = true) (legalInput : legal s = true)
    (fresh : (!n.isEmpty && n.utf8ByteSize ≤ 63) = true) :
    ∃ c : Certificate (some s) (.rename (.relation k true ⟨name,none,none,inh⟩ m) n),
      c.after = project s := by
  have result := skipMissing (k := k) (m := m) (inh := inh) (absent a all) closed fresh
  exact ⟨⟨s,project s,rfl,legalInput,result,slots_of_no_collision (by rfl)⟩,rfl⟩

end Renames

namespace Labels
open SecurityLabelContract

def Complete (tables : Catalog) (stock : List Name) (s : State) (ns : Option Name) :=
  Covers tables stock s.objects (·.catalog) (·.name) (·.schema) (paths s ns)

/-- Provider selection may fail earlier. Even after it succeeds, no row
of the complete projection can underlie a label address for this name. -/
theorem absent {s : State} {ns : Option Name} (a : ClosedAlter.Absent ts stock n)
    (all : Complete ts stock s ns) : find s "pg_class" ns n = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro obj found
  change find s "pg_class" ns n = some obj at found
  simp only [find, guard, Bind.bind, Option.bind] at found
  split at found
  · contradiction
  obtain ⟨_,k,_,visible,selected,_⟩ := List.findSome?_eq_some_iff.mp found
  have matchKey := List.find?_some selected
  simp only [Bool.and_eq_true,beq_iff_eq] at matchKey
  exact a.excludes (matchKey.2 ▸ all _ (List.mem_of_find?_eq_some selected) matchKey.1.1 k (by simp [visible]) matchKey.1.2)

end Labels

namespace Comments
open CommentContract

def Complete (tables : Catalog) (stock : List Name) (s : State) (r : Ref) :=
  ∀ o ∈ s.objects, o.catalog = .pgClass →
    o.schema ∈ (ClosedAlter.path r.schema s.searchPath).map some →
      ClosedAlter.Represented tables stock o.name

/-- Missing databases give warnings. This proof covers relation-backed
objects only and therefore excludes that alternative. -/
theorem impossible {s : State} {cmd : CommentOn} {ref : Ref}
    (key : split cmd = some ref) (relation : classOf cmd.kind = .pgClass)
    (absent : ClosedAlter.Absent ts stock ref.name)
    (all : Complete ts stock s ref) : ¬ Nonempty (Certificate schema roles (some s) cmd) := by
  rintro ⟨⟨_,_,_,_,supplied,_,_,_,_,_,step,_⟩⟩
  rw [← Option.some.inj supplied] at step
  cases step with
  | missingDatabase db => rw [db] at relation; contradiction
  | write parsed _ _ _ hit _ _ _ _ =>
    rw [key] at parsed
    rw [← Option.some.inj parsed] at hit
    have path : (if classOf cmd.kind != .pgClass then [none]
        else if ref.schema.isSome then [ref.schema] else s.searchPath.map some) =
        (ClosedAlter.path ref.schema s.searchPath).map some := by
      have same : (Class.pgClass != Class.pgClass) = false := rfl
      cases e : ref.schema <;> simp [relation,ClosedAlter.path,List.singleton,same]
    simp only [resolved,path] at hit
    obtain ⟨_,k,_,visible,selected,_⟩ := List.findSome?_eq_some_iff.mp hit
    have matchKey := List.find?_some selected
    simp only [Bool.and_eq_true,beq_iff_eq,relation] at matchKey
    have ident (c : Class) (h : (c == Class.pgClass) = true) : c = Class.pgClass := by
      cases c <;> first | rfl | contradiction
    exact absent.excludes (matchKey.1.1 ▸ all _ (List.mem_of_find?_eq_some selected) (ident _ matchKey.1.2)
      (by simp [matchKey.2,visible]))

end Comments
end SQLean.ClosedObjectTarget
