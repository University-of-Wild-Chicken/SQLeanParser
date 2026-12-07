import SQLean.AdvancedParser
import SQLean.AdvancedPretty

namespace SQLean.TransactionRendering
open Advanced

theorem postgres_eq_identity (command : TransactionStatement) :
    renderPostgres (.transaction command) = render (.transaction command) := by
  cases command <;> rfl

structure Certificate (command : TransactionStatement) where
  sql : String
  canonical : sql = render (.transaction command)
  roundTrip : Advanced.parse sql = .ok (.transaction command)

def check (command : TransactionStatement) : Except String (Certificate command) := do
  let sql := render (.transaction command)
  match h : Advanced.parse sql with
  | .ok (.transaction reconstructed) =>
    if same : reconstructed = command then return ⟨sql, rfl, by simpa only [same] using h⟩
    throw "canonical SQL changes the transaction operands"
  | _ => throw "transaction operands cannot be serialized to canonical PostgreSQL SQL"

namespace TwoPhase

theorem postgres_eq_identity (command : TwoPhaseCommand) :
    renderPostgres (.twoPhase command) = render (.twoPhase command) := by
  cases command <;> rfl

structure Certificate (command : TwoPhaseCommand) where
  sql : String
  canonical : sql = render (.twoPhase command)
  roundTrip : Advanced.parse sql = .ok (.twoPhase command)

def check (command : TwoPhaseCommand) : Except String (Certificate command) := do
  let sql := render (.twoPhase command)
  match h : Advanced.parse sql with
  | .ok (.twoPhase reconstructed) =>
    if same : reconstructed = command then return ⟨sql,rfl,by simpa only [same] using h⟩
    throw "canonical SQL changes the prepared transaction identifier"
  | _ => throw "cannot serialize this prepared transaction identifier"

end TwoPhase
end SQLean.TransactionRendering
