import SQLean.RelationAlterContract.Spec
import SQLean.DDLContract.Spec

/-! A table command must open its target before transforming the actions.
The compact snapshot bounds possible names, including key indexes.
A richer catalog may choose arbitrary schemas, privileges and actions. -/
namespace SQLean.ClosedAlter
open Advanced SelectContract

def Represented (ts : Catalog) (stock : List Name) (n : Name) : Prop :=
  n ∈ stock ∨ ∃ t ∈ ts, t.name = n ∨ n ∈ t.namedKeys.map Prod.fst

structure Absent (ts : Catalog) (stock : List Name) (n : Name) : Prop where
  user : n ∉ stock
  free : DDLContract.namespaceAvailable ts n = true

theorem Absent.excludes (a : Absent ts stock n) : ¬ Represented ts stock n := by
  have h := a.free
  simp only [DDLContract.namespaceAvailable,Bool.and_eq_true,Bool.not_eq_true'] at h
  rintro (builtin | ⟨t,mem,hit|index⟩)
  · exact a.user builtin
  · have found : ts.any (fun t => t.name == n) = true := List.any_eq_true.mpr ⟨t,mem,by simp [hit]⟩
    rw [h.1] at found
    contradiction
  · have known := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.2 t mem)).2
    simp [index] at known

/-- Only the searched schemas need a complete projection. -/
def Covers {α : Type} (ts : Catalog) (stock : List Name) (rows : List α)
    (schema name : α → Name) (path : List Name) : Prop :=
  ∀ r ∈ rows, schema r ∈ path → Represented ts stock (name r)

private theorem noRow {α : Type} {rows : List α} {schema name : α → Name}
    {path : List Name} (a : Absent ts stock n)
    (complete : Covers ts stock rows schema name path)
    (lookup : Name → α → Bool)
    (matchKey : ∀ k r, lookup k r = true → schema r = k ∧ name r = n) :
    path.findSome? (fun k => rows.find? (lookup k)) = none := by
  induction path with
  | nil => rfl
  | cons k ks ih =>
    have no : rows.find? (lookup k) = none := by
      apply List.find?_eq_none.mpr
      intro r mem h
      obtain ⟨sc,eq⟩ := matchKey k r h
      exact a.excludes (eq ▸ complete r mem (by simp [sc]))
    simp [no,ih (fun r mem p => complete r mem (List.mem_cons_of_mem _ p))]

def path (ns : Option Name) (search : List Name) := (ns.map List.singleton).getD search

namespace Actions
open RelationAlterContract

def CoversTarget (ts : Catalog) (stock : List Name) (s : State) (ns : Option Name) :=
  Covers ts stock s.relations (·.id.schema) (·.id.name) (path ns s.searchPath)

private theorem missing (a : Absent ts stock n) (complete : CoversTarget ts stock s ns) :
    (path ns s.searchPath).findSome? (fun k => s.relations.find? (·.id == ⟨k,n⟩)) = none := by
  refine noRow a complete _ ?_
  intro k r h
  change (r.id.schema == k && r.id.name == n) = true at h
  simpa using h

/-- A qualified miss can fail even before the relation search. No
assumption about USAGE, presence of the schema or resolution order. -/
theorem excludes {cmd : RelationAlteration} {ns : Option Name} (a : Absent ts stock n)
    (complete : CoversTarget ts stock s ns)
    (target : cmd.target = .relation false inh ⟨ns.toList ++ [n],[]⟩ steps)
    (raw : ConstraintActions.relation cmd = none) :
    ¬ Nonempty (Certificate s cmd) := by
  rintro ⟨c⟩
  have wf := c.valid.1
  have ok := c.valid.2.1
  have miss := missing a complete
  have fail : ∃ e, findRelation s ⟨ns.toList ++ [n],[]⟩ false = .error e := by
    cases ns with
    | none =>
      change s.searchPath.findSome? _ = none at miss
      by_cases closed : n ∈ s.closedNames <;>
        simp [findRelation,closed,miss,Bind.bind,Except.bind,pure,Except.pure] <;> exact ⟨_,rfl⟩
    | some k =>
      change [k].findSome? _ = none at miss
      have single : s.relations.find? (·.id == ⟨k,n⟩) = none := by
        cases eq : s.relations.find? (·.id == ⟨k,n⟩) with
        | none => rfl
        | some r => simp [eq] at miss
      by_cases temp : k = "pg_temp" <;>
        by_cases existsNs : k ∈ s.schemas <;>
        by_cases usable : k ∈ s.usableSchemas <;>
        by_cases closed : n ∈ s.closedNames <;>
        simp [findRelation,List.singleton,temp,existsNs,usable,closed,single,Bind.bind,Except.bind,pure,Except.pure] <;>
        exact ⟨_,rfl⟩
  obtain ⟨e,err⟩ := fail
  simp [evaluate,wf,raw,target,err,Bind.bind,Except.bind] at ok

theorem skip {cmd : RelationAlteration} (a : Absent ts stock n)
    (complete : CoversTarget ts stock s none)
    (target : cmd.target = .relation true inh ⟨[n],[]⟩ steps)
    (raw : ConstraintActions.relation cmd = none) (ok : Prerequisites.Admissible cmd)
    (wf : legal s = true) (closed : n ∈ s.closedNames) : Transition s cmd s := by
  have miss := missing a complete
  change s.searchPath.findSome? _ = none at miss
  have lookup : findRelation s ⟨[n],[]⟩ true = .ok none := by
    simp [findRelation,closed,miss,Bind.bind,Except.bind,pure,Except.pure]
  refine ⟨wf,?_,wf,ok⟩
  simp [evaluate,wf,raw,target,lookup,Bind.bind,Except.bind,pure,Except.pure]

end Actions
namespace Settings
open RelationSettingsContract

def CoversTarget (ts : Catalog) (stock : List Name) (s : State) (ns : Option Name) :=
  Covers ts stock s.relations (·.schema) (·.name) (path ns s.searchPath)

private theorem missing (a : Absent ts stock n) (complete : CoversTarget ts stock s ns) :
    (path ns s.searchPath).findSome? (fun k => s.relations.find? fun r => r.name == n && r.schema == k) = none := by
  refine noRow a complete _ ?_
  intro k r h
  simp at h
  exact h.symm

theorem excludes {cmd : AlterRelationSettings} (a : Absent ts stock cmd.relation.name)
    (complete : CoversTarget ts stock s cmd.relation.schema) (unguarded : cmd.ifExists = false) :
    ¬ Nonempty (Certificate (some s) cmd) := by
  have miss := missing a complete
  unfold path at miss
  rintro ⟨c⟩
  have ok := c.transition
  rw [← Option.some.inj c.supplied] at ok
  simp [change,applySettings,miss,unguarded,Bind.bind,Except.bind] at ok
  split at ok
  · contradiction
  split at ok <;> contradiction

theorem skip {cmd : AlterRelationSettings} (a : Absent ts stock cmd.relation.name)
    (complete : CoversTarget ts stock s cmd.relation.schema) (guarded : cmd.ifExists = true)
    (plain : cmd.relation.schema = none) (localDb : cmd.relation.database = none)
    (closed : cmd.relation.name ∈ s.closedNames) (nonempty : cmd.settings.isEmpty = false)
    (ordinal : invalidOrdinal cmd = false) : change s cmd = .ok s := by
  have miss := missing a complete
  unfold path at miss
  rw [plain] at miss
  change s.searchPath.findSome? _ = none at miss
  simp [change,applySettings,miss,guarded,plain,localDb,closed,nonempty,ordinal,pure,Except.pure]

end Settings
end SQLean.ClosedAlter
