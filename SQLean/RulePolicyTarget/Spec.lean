import SQLean.RuleContract.Spec
import SQLean.RowPolicyContract.Spec
import SQLean.ClosedAlter.Spec

/-! A rewrite rule and a row policy both require a table at the resolved
name. Missing-target evidence applies to every richer catalog whose
visible names are covered by the supplied relation inventory. -/
namespace SQLean.RulePolicyTarget
open Advanced SelectContract

def Covers (tables : Catalog) (stock : List Name) (ts : Catalog)
    (visible : CatalogTable → Prop) : Prop :=
  ∀ t ∈ ts, visible t → ClosedAlter.Represented tables stock t.name

theorem coversSelf (ts : Catalog) (stock : List Name) (visible) :
    Covers ts stock ts visible :=
  fun t mem _ => .inr ⟨t,mem,.inl rfl⟩

def RuleVisible (s : RuleContract.State) (c : RuleContract.Definition)
    (t : CatalogTable) : Prop :=
  ∃ ns ∈ ClosedAlter.path c.relation.schema s.searchPath, t.schema = some ns

/-- The registration evidence resolves a target on the actual search path.
Legality of the rule inventory links that target to its SQL table descriptor. -/
theorem ruleRequires {p ts state c} (cert : RuleContract.Certificate p ts state c) :
    ∃ t ∈ ts, RuleVisible cert.inventory c t ∧ t.name = c.relation.name := by
  have found := cert.bound
  simp only [RuleContract.resolve,guard,Bind.bind,Option.bind] at found
  split at found
  · contradiction
  · dsimp only at found
    obtain ⟨_,ns,_,visible,selected,_⟩ := List.findSome?_eq_some_iff.mp found
    have matchKey := List.find?_some selected
    simp only [Bool.and_eq_true,beq_iff_eq] at matchKey
    have consistent := cert.consistent
    simp only [RuleContract.legal,Bool.and_eq_true] at consistent
    have linked := List.all_eq_true.mp consistent.1.1.2 _ (List.mem_of_find?_eq_some selected)
    obtain ⟨t,member,info⟩ := List.any_eq_true.mp linked
    simp only [Bool.and_eq_true,beq_iff_eq] at info
    exact ⟨t,member,⟨ns,by simp [ClosedAlter.path,visible],info.1.trans (congrArg some matchKey.1)⟩,info.2.trans matchKey.2⟩

def PolicyVisible (c : PolicyDDL) (t : CatalogTable) : Prop :=
  match c.schema with
  | none => t.exposeUnqualified = true
  | some ns => t.schema = some ns

/-- Policy ownership and predicate typing agree on exactly one resolved
relation. An explicit namespace overrides unqualified exposure. -/
theorem policyRequires {p ts roles policies c composites}
    (cert : RowPolicyContract.Certificate p ts roles policies c composites) :
    ∃ t ∈ ts, PolicyVisible c t ∧ t.name = c.table := by
  have present : (cert.target.schema.getD "public",cert.target.name) ∈
      (ts.filter (fun t => t.matchesReference c.table c.schema)).map
        (fun t => (t.schema.getD "public",t.name)) := by rw [cert.targetIdentity]; simp
  obtain ⟨t,member,_⟩ := List.mem_map.mp present
  obtain ⟨mem,hit⟩ := List.mem_filter.mp member
  refine ⟨t,mem,?_⟩
  cases eq : c.schema <;>
    simp [CatalogTable.matchesReference,eq,PolicyVisible] at hit ⊢ <;>
    exact hit.symm

theorem noRule {p ts s} {c : RuleContract.Definition} (missing : ClosedAlter.Absent tables stock c.relation.name)
    (complete : Covers tables stock ts (RuleVisible s c)) :
    ¬ Nonempty (RuleContract.Certificate p ts (some s) c) := by
  rintro ⟨cert⟩
  rw [Option.some.inj cert.supplied] at complete
  obtain ⟨t,mem,vis,named⟩ := ruleRequires cert
  exact missing.excludes (named ▸ complete t mem vis)

theorem noPolicy {p ts roles policies composites} {c : PolicyDDL}
    (missing : ClosedAlter.Absent tables stock c.table)
    (complete : Covers tables stock ts (PolicyVisible c)) :
    ¬ Nonempty (RowPolicyContract.Certificate p ts roles policies c composites) := by
  rintro ⟨cert⟩
  obtain ⟨t,mem,vis,named⟩ := policyRequires cert
  exact missing.excludes (named ▸ complete t mem vis)

end SQLean.RulePolicyTarget
