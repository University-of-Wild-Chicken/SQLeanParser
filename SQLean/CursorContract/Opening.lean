import SQLean.CursorContract.Spec

/-! Conditional DECLARE effects. The input catalog fixes the descriptor.
The eventual session supplies the name, transaction and locking premises.
Construct the exact successor for each admissible session, with no choice
of an initial registry on the caller's behalf. -/
namespace SQLean.CursorContract.Opening
open Advanced SelectContract

structure Plan (p : Profile) (tabs : Catalog) (params : SelectContract.ParameterEnv)
    (d : CursorDeclaration) where
  supplied : tabs ≠ []
  closed : params = []
  columns : List OutputColumn
  definition : DefinitionValid p tabs params d columns

structure Admits (s : State) (d : CursorDeclaration) : Prop where
  vacant : named s d.name = []
  block : s.transaction = .active ∨ held d = true
  writable : s.readOnly = false ∨ (topRowLock? d.query = some false ∧ readOnlyShape d.query = true)

private def initial (phase : Phase) (d : CursorDeclaration) (args : SelectContract.ParameterEnv)
    (cols : List OutputColumn) : Entry :=
  ⟨d,args,cols,.before,declaredScroll d,phase == .idle,none,none,none⟩

private theorem ready (h : Admits s d) (params cols) :
    entryStateValid s.transaction (initial s.transaction d params cols) = true := by
  have consistent : (initial s.transaction d params cols).consistent = true := by
    cases upper : (Cardinality.plan d.query).upper <;> simp [Entry.consistent,initial,upper,show (Position.before != Position.onRow) = true by rfl]
  unfold entryStateValid
  rw [consistent]
  cases scroll : declaredScroll d <;> cases phase : s.transaction <;>
    rcases h.block with active | hold <;> simp_all [initial,show (Phase.active == Phase.idle) = false by rfl] <;> decide

namespace Plan
variable (a : Plan p tabs params d)

theorem preserved (before : StateValid p tabs s) (h : Admits s d) :
    StateValid p tabs (opened s d params a.columns) := by
  constructor
  · refine List.nodup_cons.mpr ⟨?_,before.distinct⟩
    intro present
    obtain ⟨e,mem,eq⟩ := List.mem_map.mp present
    have hit : e ∈ named s d.name := List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr eq⟩
    rw [h.vacant] at hit
    contradiction
  · intro e mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨a.definition,ready h params a.columns⟩
    · exact before.cursors e rest

def bind (s : State) (live : s.transaction ≠ .failed) (before : StateValid p tabs s)
    (h : Admits s d) : Certificate p tabs params (some s) (.declare d) :=
  ⟨s,rfl,opened s d params a.columns,[],live,before,
    .declare a.definition h.vacant h.block h.writable,a.preserved before h⟩

include a in
theorem exact (live : s.transaction ≠ .failed) (before : StateValid p tabs s) :
    Admits s d ↔ Nonempty (Certificate p tabs params (some s) (.declare d)) := by
  refine ⟨fun h => ⟨a.bind s live before h⟩,?_⟩
  rintro ⟨⟨_,eq,_,_,_,_,step,_⟩⟩
  cases eq
  cases step with
  | declare _ fresh tx lock => exact ⟨fresh,tx,lock⟩

theorem frame (h : Admits s d) :
    named (opened s d params a.columns) d.name =
      [initial s.transaction d params a.columns] ∧
    (opened s d params a.columns).cursors.tail = s.cursors := by
  exact ⟨by simpa [named,opened,initial] using h.vacant,rfl⟩

/-- An opening is feasible, but replaying the identical command in the
resulting session cannot succeed while the portal remains bound. -/
def witness : Certificate p tabs params (some ⟨.active,false,[]⟩) (.declare d) :=
  a.bind _ (by decide) ⟨by simp,by simp⟩ ⟨rfl,.inl rfl,.inl rfl⟩

theorem duplicate :
    ¬ Nonempty (Certificate p tabs params (some a.witness.after) (.declare d)) := by
  intro possible
  have h := ((a.exact (s := a.witness.after) (by intro eq; cases eq) a.witness.validAfter).mpr possible).vacant
  simp [witness,bind,opened,named] at h

/-- Commit materializes the new WITH HOLD portal. A rollback or an
ordinary non-holdable cursor leaves just the prior transaction's survivors. -/
theorem finish (active : s.transaction = .active) (commit ro : Bool) :
    (finishTransaction (opened s d params a.columns) commit ro).cursors =
      (if commit && held d then [initial .idle d params a.columns] else []) ++
        (finishTransaction s commit ro).cursors := by
  cases commit <;> cases h : held d <;>
    simp [finishTransaction,opened,initial,active,h,show (Phase.idle == Phase.idle) = true by rfl,
      show (Phase.active == Phase.idle) = false by rfl,show (Phase.active == Phase.active) = true by rfl]

end Plan
end SQLean.CursorContract.Opening
