import SQLean.CollationDefinitionContract.Spec
import SQLean.CollationVersionContract.Spec

namespace SQLean.CollationDefinitionContract.Prerequisites
open Advanced

/-- The option names are checked before an existing collation can make
IF NOT EXISTS a no-op. Schema resolution can fail before option checks. -/
def optionNames (opts : List DefinitionOption) : Bool :=
  opts.all (fun o => ["from","locale","lc_collate","lc_ctype","provider","deterministic","rules","version"].contains o.name) &&
    (opts.map (·.name)).Nodup

def conflict (cmd : CreateCollation) :=
  match cmd.source with
  | .options os => !optionNames os
  | .copy _ => false

def definition (s : State) (cmd : CreateCollation) : Result Locale :=
  match cmd.source with
  | .copy path => copy s path
  | .options os => options s os

private theorem bound {m : Result α} {f : α → Result β} (ok : (m >>= f) = .ok b) :
    ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error _ => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

private theorem allowed (ok : options s os = .ok locale) : optionNames os = true := by
  unfold options at ok
  obtain ⟨_,head,_⟩ := bound ok
  change need (optionNames os) "42601" = .ok _ at head
  cases h : optionNames os
  · rw [h] at head
    contradiction
  · rfl

def Required (s : State) (cmd : CreateCollation) : Prop :=
  ∃ ns name locale provider, creation s.names cmd.name = .ok (ns,name) ∧
    definition s cmd = .ok locale ∧ host s locale = .ok provider ∧
    provider.encodingCompatible = true ∧ name ∈ s.closedNames

theorem required (cert : Certificate inventory cmd) : Required cert.before cmd := by
  have step := cert.step
  unfold apply at step
  obtain ⟨⟨ns,name⟩,target,rest⟩ := bound step
  cases kind : cmd.source <;> simp only [kind] at rest
  all_goals
    obtain ⟨locale,source,rest⟩ := bound rest
    obtain ⟨provider,found,rest⟩ := bound rest
    obtain ⟨_,compatible,rest⟩ := bound rest
    obtain ⟨_,closed,_⟩ := bound rest
    refine ⟨ns,name,locale,provider,target,?_,found,?_,?_⟩
    · unfold definition
      rw [kind]
      exact source
    · cases h : provider.encodingCompatible
      · rw [h] at compatible
        contradiction
      · rfl
    · apply List.contains_iff_mem.mp
      cases h : cert.before.closedNames.contains name
      · rw [h] at closed
        contradiction
      · rfl

theorem excludes (bad : conflict cmd = true) (cert : Certificate inventory cmd) : False := by
  obtain ⟨_,_,_,_,_,source,_⟩ := required cert
  unfold conflict at bad
  unfold definition at source
  cases h : cmd.source with
  | copy _ => simp [h] at bad
  | options opts =>
    rw [h] at source
    simp [h,allowed source] at bad

end SQLean.CollationDefinitionContract.Prerequisites

namespace SQLean.CollationVersionContract.Prerequisites
open Advanced

/-- An explicit namespace absent from the inventory cannot resolve a legal row. -/
theorem registered (cert : Certificate inventory ref) :
    ref.schema.all cert.before.schemas.contains = true := by
  cases h : ref.schema with
  | none => rfl
  | some ns =>
    change cert.before.schemas.contains ns = true
    apply Classical.byContradiction
    intro absent
    have wf := cert.input
    simp only [legal,Bool.and_eq_true] at wf
    have closed := List.all_eq_true.mp wf.2
    have empty : cert.before.collations.filter (fun r => r.schema == ns && r.name == ref.name) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r mem test
      simp only [Bool.and_eq_true] at test
      have same : r.schema = ns := eq_of_beq test.1
      have row := closed r mem
      simp only [Bool.and_eq_true] at row
      have covered := row.1.1.1.1.2
      exact absent (same ▸ covered)
    have found := cert.resolved
    simp only [resolve,h,Option.map_some,Option.getD_some,List.findSome?_cons,empty] at found
    contradiction

def Required (s : State) (ref : ConstraintRef) (after : State) : Prop :=
  ref.database.all (· == s.database) = true ∧ ref.schema.all s.schemas.contains = true ∧
  ref.schema.all (fun ns => s.superuser || s.usable.contains ns) = true ∧
  ∃ row, resolve s ref = some row ∧ row.oid ≠ 100 ∧ (s.superuser = true ∨ row.owner ∈ s.ownedRoles) ∧
    row.observed = true ∧ row.stored.isSome = row.actual.isSome ∧ after = updated s row

theorem required (cert : Certificate inventory ref) : Required cert.before ref cert.after :=
  ⟨cert.location,registered cert,cert.usage,cert.found,cert.resolved,cert.ordinary,cert.owner,cert.observation,
    cert.compatible,cert.transition⟩

end SQLean.CollationVersionContract.Prerequisites
