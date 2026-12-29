import SQLean.PLpgSQL.DynamicObligation
import SQLean.PLpgSQL.PreparedParameters

/-! Discharge a symbolic PREPARE or temporary-view frame at a supplied
command. The session checker parses the concatenated SQL and verifies the
session transitions. Recover the definition, arity and descriptor premises
of the frame from those transitions. -/
namespace SQLean.PLpgSQL.SessionEntry
open Advanced SelectContract DynamicObligation

/-- A plan installed in the empty session has a checked definition.
Only an EXECUTE without operands forces an empty parameter list. -/
private theorem definition {d : PreparedQuery} {run : Bool} {out : List OutputColumn}
    (steps : SessionCommand.Cycle .basicV37 d run out) :
    PreparedContract.DefinitionValid .basicV37 [] d out ∧ (run = true → d.types = []) := by
  constructor
  · cases steps.installed with
    | prepare _ valid => exact valid
  · intro active
    by_cases h : d.types = []
    · exact h
    exact False.elim (PreparedParameters.noBlindExecute h (steps.invoked active))

private def prepared? (r : Routine) (plan : Prepared) (schema : String) :
    Option (PreparedCall r plan schema) := do
  let c ← SessionCommand.check? .basicV37 r schema 1024
  if same : c.plan.definition.name = plan.name ∧ c.plan.executes = plan.executes ∧
      c.plan.explains = plan.explains then
    have checked := definition c.steps
    return {
      input := c.input
      supplied := c.binding
      definition := c.plan.definition
      sameName := same.1
      resolved := by rw [← same.2.1, ← same.2.2]; exact c.routine
      query := c.query
      body := c.shape
      output := c.output
      valid := checked.1
      arity := fun active => checked.2 (same.2.1.trans active)
      explained := fun active => c.explained (same.2.2.trans active) }
  none

/-- In the prepared variant the symbolic site stores just the name.
The concrete site also retains the entire parsed statement. -/
private def sameSite : Inspection → SessionCommand.Inspection → Bool
  | .prepared n, .prepared d => n == d.name
  | .records a, .records b => a == b
  | .typeName, .typeName | .firstRow, .firstRow | .orderedValues, .orderedValues => true
  | _, _ => false

private def queryPlan : SessionCommand.Inspection → Bool
  | .prepared d => (d.body matches .query _)
  | _ => true

private def view? (r : Routine) (head : ViewHead) (mode : Inspection) (schema : String) :
    Option (ViewCall r head mode schema) := do
  let c ← SessionCommand.checkView? .basicV37 r schema 1024
  if h : head.name = c.view.name ∧ head.aliases = c.view.aliases ∧
      sameSite mode c.site = true ∧ queryPlan c.site = true then
    return {
      view := c.view
      site := c.site
      sameHead := by rw [← h.1, ← h.2.1]
      sameMode := by
        have aligned := h.2.2.1
        generalize c.site = site at aligned ⊢
        cases mode <;> cases site <;> simp [sameSite] at aligned
        all_goals first
          | rfl
          | exact congrArg SessionCommand.Inspection.prepared aligned
          | exact congrArg SessionCommand.Inspection.records aligned
      resolved := c.program
      created := c.created
      address := c.address
      fresh := c.fresh
      readable := c.reads
      prepared := by
        intro d atSite
        obtain ⟨out, steps⟩ := c.plan d atSite
        have checked := definition steps
        have isQuery := h.2.2.2
        rw [atSite] at isQuery
        cases shape : d.body with
        | query q => exact ⟨out,q,checked.1,rfl,checked.2 rfl⟩
        | _ => simp [queryPlan,shape] at isQuery }
  none

def check? {r : Routine} (frame : Frame r) (schema : String) :
    Option (PLift (frame.Residual schema)) :=
  match frame with
  | .prepare plan _ => (prepared? r plan schema).map fun call => ⟨⟨call⟩⟩
  | .view head mode _ => (view? r head mode schema).map fun call => ⟨⟨call⟩⟩
  | _ => none

end SQLean.PLpgSQL.SessionEntry
