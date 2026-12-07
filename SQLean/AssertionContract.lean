import SQLean.ConstraintActions

/-! PostgreSQL 16.15 gram.y, ConstraintAttributeSpec and CreateAssertionStmt.
If the constituent syntax and its actions complete, these productions still
reject every CREATE ASSERTION. This rule precedes catalog and expression
analysis, so it needs neither a table lookup nor an expression type. -/
namespace SQLean.AssertionContract
open Advanced

def profileName := "sqlean-pg16-create-assertion-v0.1"

inductive ActionResult where
  | syntaxError | featureNotSupported
  deriving Repr, BEq, DecidableEq

def action (a : CreateAssertion) : ActionResult :=
  let attrs := a.attributes
  if ConstraintActions.conflicts attrs then .syntaxError
  else .featureNotSupported

def ActionResult.sqlstate : ActionResult → String
  | .syntaxError => "42601" | .featureNotSupported => "0A000"

/-- The pinned reduction has no successful outcome with either attribute disposition. -/
def ActionResult.accepts : ActionResult → Bool
  | .syntaxError | .featureNotSupported => false

theorem rejected (stmt : CreateAssertion) : (action stmt).accepts = false := by
  cases action stmt <;> rfl

end SQLean.AssertionContract
