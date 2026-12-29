import SQLean.CursorContract.Report

/-! Partial evaluation of the cursor transition relation. No session is
invented if the caller supplies only tables. An open requirement characterizes
the remaining premises for every well-formed, live cursor state. -/
namespace SQLean.CursorContract.Requirements
open Advanced SelectContract
open Lean (Json toJson)

inductive Requirement where
  | impossible (state : String)
  | opening (name : Name) (hold readOnly : Bool) (columns : List OutputColumn)
  | scan (name : Name) (move : Bool) (direction : CursorDirection)
  | close (name : Option Name)

def Requirement.allows (s : State) : Requirement → Prop
  | .impossible _ => False
  | .opening n hold readOnly _ =>
    named s n = [] ∧ (s.transaction = .active ∨ hold = true) ∧ (s.readOnly = false ∨ readOnly = true)
  | .scan n move dir => ∃ e, named s n = [e] ∧ (e.scan move dir = .no ∨ e.scrollable = some true)
  | .close (some n) => ∃ e, named s n = [e]
  | .close none => True

/-- Preserve the identity of the output descriptor, including FETCH vs MOVE. -/
def Requirement.describes (s : State) (after : State) (out : List OutputColumn) : Requirement → Prop
  | .impossible _ => False
  | .opening n _ _ cols => out = [] ∧ ∃ e, named after n = [e] ∧ e.output = cols
  | .scan n move _ => ∃ e, named s n = [e] ∧ out = (if move then [] else e.output)
  | .close _ => out = []

structure Exact (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (cmd : CursorCommand) (r : Requirement) : Prop where
  realize : ∀ s, r.allows s → ∃ after out, Transition p catalog params s cmd after out ∧ r.describes s after out
  necessary : ∀ s after out, Transition p catalog params s cmd after out → r.allows s

abbrev Contract (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (cmd : CursorCommand) := {r // Exact p catalog params cmd r}

theorem Exact.iff_transition (h : Exact p catalog params cmd r) (s : State) :
    r.allows s ↔ ∃ after out, Transition p catalog params s cmd after out := by
  constructor
  · intro inputs
    obtain ⟨a,o,step,_⟩ := h.realize s inputs
    exact ⟨a,o,step⟩
  · rintro ⟨a,o,step⟩
    exact h.necessary s a o step

def conflict (d : CursorDeclaration) :=
  (d.options.contains .scroll && d.options.contains .noScroll) ||
  (d.options.contains .insensitive && d.options.contains .asensitive)

theorem conflict_excludes (bad : conflict d = true) :
    ¬ DefinitionValid p catalog params d out := by
  intro valid
  have opts := valid.options
  simp only [optionsValid, Bool.and_eq_true, Bool.not_eq_true'] at opts
  simp [conflict,opts.1.1,opts.1.2] at bad

def reject (code : String) (bad : ∀ out, ¬ DefinitionValid p catalog params d out) :
    Contract p catalog params (.declare d) :=
  ⟨.impossible code, by
    constructor
    · intro _ no; exact False.elim no
    · intro _ _ _ step
      cases step with
      | declare q _ _ _ => exact (bad _ q).elim⟩

def opening (q : DefinitionValid p catalog params d output) :
    Contract p catalog params (.declare d) :=
  ⟨.opening d.name (held d) (topRowLock? d.query == some false && readOnlyShape d.query) output, by
    constructor
    · intro s facts
      simp only [Requirement.allows, Bool.and_eq_true, beq_iff_eq] at facts
      obtain ⟨fresh,tx,lock⟩ := facts
      refine ⟨_,_,.declare q fresh tx lock,rfl,⟨d, params, output, .before, declaredScroll d, s.transaction == .idle, none, none, none⟩,?_,rfl⟩
      simpa [named,opened] using fresh
    · intro _ _ _ step
      cases step with
      | declare _ fresh tx lock =>
        simp only [Requirement.allows, Bool.and_eq_true, beq_iff_eq]
        exact ⟨fresh,tx,lock⟩⟩

def derive? (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (fuel : Nat) : (cmd : CursorCommand) → Option (Contract p catalog params cmd)
  | .declare d => do
    guard (nameValid d.name)
    if bad : conflict d = true then return reject "42P11" fun _ => conflict_excludes bad
    match h : d.into with
    | some _ => return reject "42601" fun _ => selectIntoExcluded h
    | none =>
      let query ← (checkDefinition p catalog params d fuel).toOption
      return opening query.property
  | .fetch move dir n => do
    guard (nameValid n)
    if count : countValid dir = true then
      return ⟨.scan n move dir, by
        constructor
        · rintro s ⟨e,binding,scroll⟩
          exact ⟨_,_,.fetch binding count scroll,e,binding,rfl⟩
        · intro _ _ _ step
          cases step with
          | fetch binding _ scroll => exact ⟨_,binding,scroll⟩⟩
    none
  | .close none => some ⟨.close none, by
      constructor
      · exact fun _ _ => ⟨_,_,.closeAll,rfl⟩
      · exact fun _ _ _ _ => trivial⟩
  | .close (some n) => do
    guard (nameValid n)
    return ⟨.close (some n), by
      constructor
      · rintro _ ⟨_,binding⟩
        exact ⟨_,_,.close binding,rfl⟩
      · intro _ _ _ step
        cases step with
        | close binding => exact ⟨_,binding⟩⟩

private def scanLabel : BackwardScan → String
  | .no => "forward"
  | .yes => "scrollable"
  | .positionDependent => "position-dependent"

def Requirement.report (column : OutputColumn → Json) (r : Requirement) : Json :=
  let facts : List (String × Json) := match r with
    | .impossible code => [("command","declare"),("excluded",toJson ("postgresql." ++ code))]
    | .opening n hold readOnly cols =>
      [("command","declare"),("unusedName",toJson n),("needsActiveTransaction",toJson (!hold)),
       ("readOnlyAdmitted",toJson readOnly),("portalColumns",toJson (cols.map column)),
       ("portalCollations",toJson (cols.map fun c => c.collation.map CollationId.label))]
    | .scan n move dir =>
      [("command",toJson (if move then "move" else "fetch")),("requiresPortal",toJson n),
       ("returnsPortalColumns",toJson (!move)),("scan",Json.mkObj
          ([Position.before,.onRow,.after,.unknown].map fun pos => (pos.label,toJson (scanLabel (backwardScan move pos dir)))))] ++
      (match dir with
       | .absolute n => if n > 1 then [("forwardIfOrdinalBelow",toJson n)] else []
       | _ => [])
    | .close (some n) => [("command","close"),("requiresPortal",toJson n)]
    | .close none => [("command","close-all")]
  Json.mkObj ([("kind",toJson "cursor-transition"),("requiresLiveSession",toJson true),
    ("conditions",toJson ["A well-formed named SQL cursor registry in a nonfailed session, with stable catalog and parameter declarations.",
      "A position-dependent scan needs scrollability or a more precise position with a forward scan. Execution and row counts remain external."])] ++ facts)

end SQLean.CursorContract.Requirements
