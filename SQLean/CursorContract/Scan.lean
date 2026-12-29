import SQLean.CursorContract.Spec

/-! A conditional effect for a named SQL cursor. The target's declaration,
descriptor and position come from the later binding. A name alone supplies
none of them. -/
namespace SQLean.CursorContract.Scan
open Advanced SelectContract

inductive Action where
  | scan (move : Bool) (direction : CursorDirection)
  | close
  deriving BEq, Repr

def Action.command (name : Name) : Action → CursorCommand
  | .scan move d => .fetch move d name
  | .close => .close (some name)

def Action.permits (e : Entry) : Action → Prop
  | .scan move d => countValid d = true ∧ (e.scan move d = .no ∨ e.scrollable = some true)
  | .close => True

def Action.result (e : Entry) : Action → List OutputColumn
  | .scan false _ => e.output
  | _ => []

def Action.successor (s : State) (e : Entry) : Action → State
  | .scan move d => advanced s e move d
  | .close => closed s (some e.declaration.name)

theorem target (bound : named s n = [e]) : e.declaration.name = n := by
  have mem : e ∈ named s n := by rw [bound]; simp
  exact beq_iff_eq.mp (List.mem_filter.mp mem).2

theorem transition_iff (a : Action) :
    Transition p tabs params s (a.command n) after out ↔
      ∃ e, named s n = [e] ∧ a.permits e ∧ after = a.successor s e ∧ out = a.result e := by
  cases a with
  | scan move d =>
    constructor
    · intro h
      cases h with
      | fetch bound count permission =>
        exact ⟨_,bound,⟨count,permission⟩,rfl,by cases move <;> rfl⟩
    · rintro ⟨e,bound,⟨count,permission⟩,rfl,rfl⟩
      cases move <;> exact .fetch bound count permission
  | close =>
    constructor
    · intro h
      cases h with
      | close bound => exact ⟨_,bound,trivial,by simp only [Action.successor,target bound],rfl⟩
    · rintro ⟨e,bound,_,rfl,rfl⟩
      simp only [Action.successor,target bound]
      exact .close bound

theorem deterministic {a : Action}
    (x : Transition p tabs params s (a.command n) s₁ out₁)
    (y : Transition p tabs params s (a.command n) s₂ out₂) :
    s₁ = s₂ ∧ out₁ = out₂ := by
  obtain ⟨e,h,_,rfl,rfl⟩ := (transition_iff a).mp x
  obtain ⟨f,k,_,rfl,rfl⟩ := (transition_iff a).mp y
  have eq : e = f := (List.cons.inj (h.symm.trans k)).1
  rw [eq]
  exact ⟨rfl,rfl⟩

private theorem sameName (e : Entry) (move : Bool) (dir : CursorDirection) :
    (e.advance move dir).declaration.name = e.declaration.name := by
  simp only [Entry.advance,Id.run,Entry.atOrdinal]
  split <;> repeat' first | rfl | split

/-- A command on one portal cannot remove, move or change the descriptor
of any other portal. The result retains the order in the supplied registry. -/
theorem other_bindings (a : Action) (bound : named s n = [e]) (other : k ≠ n) :
    named (a.successor s e) k = named s k := by
  have targetName := target bound
  have ne : k ≠ e.declaration.name := by rwa [targetName]
  cases a with
  | scan move d =>
    simp only [Action.successor,advanced,named]
    induction s.cursors with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.filter_cons,ih]
      by_cases h : x.declaration.name = e.declaration.name
      · simp [h,sameName,Ne.symm ne]
      · simp [h]
  | close =>
    simp only [Action.successor,closed,named,List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases h : x.declaration.name = e.declaration.name
    · simp [h,Ne.symm ne]
    · simp [h]

/-- The complete registry, including any saved cardinality evidence, must
validate on both sides. An unknown position is not a proof of forward motion. -/
def Preconditions (p : Profile) (tabs : Catalog) (s : State) (n : Name) (a : Action) :=
  s.transaction ≠ .failed ∧ StateValid p tabs s ∧
    ∃ e, named s n = [e] ∧ a.permits e ∧ StateValid p tabs (a.successor s e)

theorem possible_iff (a : Action) :
    Nonempty (Certificate p tabs params (some s) (a.command n)) ↔ Preconditions p tabs s n a := by
  constructor
  · rintro ⟨⟨before,given,after,out,live,valid,step,checked⟩⟩
    cases given
    obtain ⟨e,bound,allowed,rfl,_⟩ := (transition_iff a).mp step
    exact ⟨live,valid,e,bound,allowed,checked⟩
  · rintro ⟨live,valid,e,bound,allowed,checked⟩
    exact ⟨⟨s,rfl,_,_,live,valid,(transition_iff a).mpr ⟨e,bound,allowed,rfl,rfl⟩,checked⟩⟩

structure Plan (p : Profile) (tabs : Catalog) (params : SelectContract.ParameterEnv)
    (cmd : CursorCommand) where
  name : Name
  action : Action
  written : cmd = action.command name
  possible : ∃ s, Nonempty (Certificate p tabs params (some s) cmd)

theorem Plan.exact (plan : Plan p tabs params cmd) (s : State) :
    Nonempty (Certificate p tabs params (some s) cmd) ↔
      Preconditions p tabs s plan.name plan.action := by
  rcases plan with ⟨n,a,rfl,_⟩
  exact possible_iff _

theorem Plan.missing (plan : Plan p tabs params cmd) (absent : named s plan.name = []) :
    ¬ Nonempty (Certificate p tabs params (some s) cmd) := by
  intro h
  obtain ⟨_,_,e,bound,_⟩ := (plan.exact s).mp h
  rw [absent] at bound
  contradiction

theorem Plan.canFail (plan : Plan p tabs params cmd) :
    ∃ s, StateValid p tabs s ∧ s.transaction ≠ .failed ∧
      ¬ Nonempty (Certificate p tabs params (some s) cmd) :=
  ⟨⟨.active,false,[]⟩,⟨by simp,by simp⟩,by decide,plan.missing rfl⟩

end SQLean.CursorContract.Scan
