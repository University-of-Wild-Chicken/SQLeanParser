import SQLean.ObjectDropContract.Spec

/-! Conditional effects of nonconcurrent object removal.
The whole target list binds against a single projection of the original
inventory. A guarded miss contributes no root. Dependencies are processed
jointly for the surviving roots before namespace and role changes. -/
namespace SQLean.ObjectDropContract.Effect
open Advanced
open RoutineDropContract (Address RemovalBounds Survivors)

/-- Describe success without executing the outer statement. When no
target survives, even CASCADE leaves the entire snapshot unchanged. -/
structure Execution (s : State) (cmd : ObjectRemoval) (out : Output) : Prop where
  clear : arrayRoot cmd = false
  resolved : lookupTargets (nameSlice s cmd) cmd = .ok out.targets
  effect : if out.targets.reduceOption.isEmpty then out.after = s ∧ out.removed = []
    else ∃ graph names,
      RoutineDropContract.deleteAddresses s.graph out.targets.reduceOption cmd.cascade =
        .ok (graph,out.removed) ∧
      deletionNames s.graph out.removed = .ok names ∧
      out.after = updateMetadata s graph out.removed names

theorem transition_iff (ordinary : concurrent? cmd = none) :
    transition s cmd = .ok out ↔ Execution s cmd out := by
  simp only [transition,checkMode,ordinary,bind,Except.bind,pure,Except.pure]
  constructor
  · intro h
    split at h
    · contradiction
    next result selected =>
      cases a : arrayRoot cmd <;> simp only [a] at h
      · cases h
        simp only [removeTargets,bind,Except.bind,pure,Except.pure] at selected
        split at selected
        · contradiction
        next hits bound =>
          split at selected
          next skipped =>
            cases selected
            refine ⟨a,bound,?_⟩
            simp [skipped]
          next live =>
            split at selected
            · contradiction
            next pair del =>
              obtain ⟨g,removed⟩ := pair
              split at selected
              · contradiction
              next names cleared =>
                cases selected
                refine ⟨a,bound,?_⟩
                simp only [live,Bool.false_eq_true,↓reduceIte]
                exact ⟨g,names,del,cleared,rfl⟩
      · contradiction
  · obtain ⟨after,targets,removed⟩ := out
    rintro ⟨clear,resolved,effect⟩
    dsimp only at resolved effect
    simp only [removeTargets,resolved,clear,bind,Except.bind,pure,Except.pure]
    split at effect
    next empty =>
      rcases effect with ⟨rfl,rfl⟩
      simp only [empty,Bool.false_eq_true,↓reduceIte]
    next live =>
      obtain ⟨g,names,del,checked,rfl⟩ := effect
      simp only [live,Bool.false_eq_true,↓reduceIte,del,checked]

def Preconditions (s : State) (cmd : ObjectRemoval) : Prop :=
  legal s = true ∧ ∃ out, Execution s cmd out ∧ legal out.after = true

theorem possible_iff (ordinary : concurrent? cmd = none) :
    Nonempty (Certificate (some s) cmd) ↔ Preconditions s cmd := by
  constructor
  · rintro ⟨⟨_,given,input,out,step,post⟩⟩
    cases given
    exact ⟨input,out,(transition_iff ordinary).mp step,post⟩
  · rintro ⟨input,out,run,post⟩
    exact ⟨⟨s,rfl,input,out,(transition_iff ordinary).mpr run,post⟩⟩

theorem deterministic (ordinary : concurrent? cmd = none)
    (x : Execution s cmd a) (y : Execution s cmd b) : a = b :=
  Except.ok.inj (((transition_iff ordinary).mpr x).symm.trans ((transition_iff ordinary).mpr y))

theorem refused (ordinary : concurrent? cmd = none)
    (failed : lookupTargets (nameSlice s cmd) cmd = .error issue) :
    ¬ Nonempty (Certificate (some s) cmd) := by
  intro cert
  obtain ⟨_,_,exec,_⟩ := (possible_iff ordinary).mp cert
  have impossible := failed.symm.trans exec.resolved
  contradiction

theorem Execution.skipped (run : Execution s cmd out)
    (missing : out.targets.reduceOption = []) : out.after = s ∧ out.removed = [] := by
  simpa [missing] using run.effect

theorem Execution.deleted (run : Execution s cmd out) (live : out.targets.reduceOption ≠ []) :
    RemovalBounds s.graph out.targets.reduceOption cmd.cascade out.removed ∧
    Survivors s.graph out.after.graph out.removed := by
  have eff := run.effect
  simp only [List.isEmpty_iff,live,↓reduceIte] at eff
  obtain ⟨g,names,del,_,same⟩ := eff
  rw [same]
  refine ⟨RoutineDropContract.removal_bounds del,?_⟩
  have frame := RoutineDropContract.removal_survivors del
  exact ⟨frame.objects,frame.members,frame.relations,frame.signatures,frame.columns,
    frame.additional,frame.edges,frame.observed,frame.pins⟩

private theorem ordered {xs : List (Result Address)}
    (ok : xs.mapM (resolve guarded) = .ok ys) :
    xs.map (resolve guarded) = ys.map Except.ok := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · contradiction
    next a hit =>
      split at ok
      · contradiction
      next rest selected =>
        cases ok
        rw [List.map_cons,List.map_cons,hit,ih selected]

private theorem resolved_map
    (ok : lookupTargets s cmd = .ok ys) :
    (targetLookups s cmd).mapM (resolve cmd.ifExists) = .ok ys ∧ targetLookups s cmd ≠ [] := by
  simp only [lookupTargets,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  next _ required =>
    have nonempty : targetLookups s cmd ≠ [] := by
      intro empty
      rw [empty] at required
      contradiction
    split at ok
    · contradiction
    next hits eq =>
      repeat' first | contradiction | split at ok | (cases ok; exact ⟨eq,nonempty⟩)

/-- The same number of entries, in the same order, even for duplicates
or guarded misses. This identity precedes deduplication by traversal. -/
theorem Execution.orderedTargets (run : Execution s cmd out) :
    (targetLookups (nameSlice s cmd) cmd).map (resolve cmd.ifExists) = out.targets.map Except.ok :=
  ordered (resolved_map run.resolved).1

def targetCount (cmd : ObjectRemoval) : Nat :=
  match cmd.targets with
  | .types _ ts => ts.length
  | .extensions ns => ns.length
  | .named _ ps | .relations _ _ ps => ps.length
  | .attached .. => 1

theorem Execution.arity (run : Execution s cmd out) : out.targets.length = targetCount cmd := by
  have same := congrArg List.length run.orderedTargets
  simp only [List.length_map] at same
  rw [← same]
  unfold targetCount targetLookups
  cases cmd.targets <;> simp

theorem Execution.guarded (run : Execution s cmd out) (miss : none ∈ out.targets) :
    cmd.ifExists = true := by
  have mem := List.mem_map_of_mem (f := Except.ok (ε := RenameContract.Issue)) miss
  rw [← run.orderedTargets] at mem
  obtain ⟨result,_,h⟩ := List.mem_map.mp mem
  cases guard : cmd.ifExists
  · rw [guard] at h
    cases result with
    | ok a => exact False.elim (Option.some_ne_none a (Except.ok.inj h))
    | error e => cases e <;> contradiction
  rfl

theorem Execution.skipped_iff (run : Execution s cmd out) :
    out.removed = [] ↔ out.targets.reduceOption = [] := by
  constructor
  · intro empty
    by_cases live : out.targets.reduceOption = []
    · exact live
    have subset := (run.deleted live).1.targets
    rw [empty] at subset
    exact List.eq_nil_of_subset_nil subset
  · intro missing
    exact (run.skipped missing).2

theorem Execution.skip_requires_guard (run : Execution s cmd out) (empty : out.removed = []) :
    cmd.ifExists = true := by
  have miss := run.skipped_iff.mp empty
  apply run.guarded
  cases h : out.targets with
  | nil =>
    have order := run.orderedTargets
    have nonempty := (resolved_map run.resolved).2
    simp [h,nonempty] at order
  | cons n ns =>
    cases n with
    | none => exact List.mem_cons_self
    | some a => simp [h,List.reduceOption] at miss

/-- The witnesses must show both a successful deletion with a live root
and a SQL error in legal states. An unsupported lookup or incomplete graph
is insufficient for either witness. -/
structure Plan (cmd : ObjectRemoval) : Type where
  ordinary : concurrent? cmd = none
  possible : ∃ (s : State) (proof : Certificate (some s) cmd), proof.output.targets.reduceOption ≠ []
  refusal : ∃ (s : State) (code : String), legal s = true ∧ transition s cmd = .error (.sql code)

theorem Plan.exact (plan : Plan cmd) (s : State) :
    Nonempty (Certificate (some s) cmd) ↔ Preconditions s cmd :=
  possible_iff plan.ordinary

theorem Plan.canFail (plan : Plan cmd) :
    ∃ s, legal s = true ∧ ¬ Nonempty (Certificate (some s) cmd) := by
  obtain ⟨s,_,wf,fail⟩ := plan.refusal
  exact ⟨s,wf,noCertificate fail⟩

theorem Plan.canDelete (plan : Plan cmd) :
    ∃ (s : State) (proof : Certificate (some s) cmd), proof.output.removed ≠ [] := by
  obtain ⟨s,proof,hits⟩ := plan.possible
  refine ⟨s,proof,?_⟩
  obtain ⟨_,given,_,out,step,_⟩ := proof
  cases given
  have run := (transition_iff plan.ordinary).mp step
  exact fun empty => hits (run.skipped_iff.mp empty)

end SQLean.ObjectDropContract.Effect
