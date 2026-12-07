import SQLean.AdvancedParser
import SQLean.AdvancedPretty

namespace SQLean.UtilityRendering
open Advanced

/-- Both render targets use identical spelling: no utility constructor can
contain a parameter. The equality also holds for manually constructed ASTs. -/
theorem postgres_eq_identity (command : UtilityStatement) :
    renderPostgres (.utility command) = render (.utility command) := by
  cases command <;> rfl

structure Certificate (command : UtilityStatement) where
  sql : String
  canonical : sql = render (.utility command)
  roundTrip : Advanced.parse sql = .ok (.utility command)

def check (command : UtilityStatement) : Except String (Certificate command) := do
  let sql := render (.utility command)
  match h : Advanced.parse sql with
  | .ok (.utility reconstructed) =>
      if same : reconstructed = command then return ⟨sql, rfl, by simpa only [same] using h⟩
      throw "canonical SQL changes the utility operands"
  | _ => throw "utility operands cannot be serialized to canonical PostgreSQL SQL"

end SQLean.UtilityRendering
