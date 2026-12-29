import SQLean.InitialCatalog.Session

/-! A standalone DECLARE starts idle. Analyze its options and query before
requiring an explicit transaction, even for WITHOUT HOLD. FETCH, MOVE and
CLOSE are deliberately excluded because they need a prior portal binding. -/
namespace SQLean.CursorContract.Standalone
open Advanced SelectContract
open Lean (Json toJson)
open InitialCatalog

abbrev Opened (d : CursorDeclaration) :=
  Certificate .basicV37 [] [] (some Session.portals) (.declare d)

theorem hold_required {d} (c : Opened d) : held d = true := by
  have t := c.transition
  rw [← Option.some.inj c.supplied] at t
  exact Session.must_hold t

theorem nonholdable {d} (h : held d = false) : ¬ Nonempty (Opened d) :=
  fun ⟨c⟩ => Bool.false_ne_true (h.symm.trans (hold_required c))

structure Result (d : CursorDeclaration) (source : String) (column : OutputColumn → Json) where
  response : Session.Result
  analysis : Session.check (.cursor (.declare d)) source column = some response
  success : response.failure = none → Nonempty (Opened d)

def inspect? (d : CursorDeclaration) (source : String) (column : OutputColumn → Json) :
    Option (Result d source column) := do
  match analysis : Session.check (.cursor (.declare d)) source column with
  | none => none
  | some response =>
    if success : response.failure = none then
      let c ← (CursorContract.check .basicV37 [] [] (some Session.portals) (.declare d)).toOption
      return ⟨response,analysis,fun _ => ⟨c⟩⟩
    else return ⟨response,analysis,fun h => False.elim (success h)⟩

def fields {d source column} (r : Result d source column) :=
  ("cursorDeclaration",Json.mkObj [
    ("name",toJson d.name),("hold",toJson (held d)),("initialPhase","idle"),
    ("opened",toJson r.response.failure.isNone)]) :: r.response.fields

def assumptions := [
  "One standalone DECLARE on an idle connection with no portals, parameters or application routines, stock PostgreSQL 16.15 catalogs and empty public schema. The transaction check follows query analysis."]

end SQLean.CursorContract.Standalone
