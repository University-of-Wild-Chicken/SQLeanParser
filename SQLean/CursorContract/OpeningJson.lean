import SQLean.CursorContract.Opening
import SQLean.CursorContract.Requirements

namespace SQLean.CursorContract.Opening
open Advanced SelectContract
open Lean (Json toJson)

def plan? (p : Profile) (tabs : Catalog) (params : SelectContract.ParameterEnv)
    (fuel : Nat) (d : CursorDeclaration) : Option (Plan p tabs params d) := do
  guard (fuel > 0)
  if supplied : tabs ≠ [] then
    if closed : params = [] then
      let query ← (checkDefinition p tabs params d fuel).toOption
      return ⟨supplied,closed,query.val,query.property⟩
  none

/-- Tie the displayed premises to both directions of the certificate
construction, including validity of the successor's other cursors. -/
theorem Plan.report_exact (plan : Plan p tabs params d) (live : s.transaction ≠ .failed)
    (before : StateValid p tabs s) :
    (Requirements.opening plan.definition).val.allows s ↔
      Nonempty (Certificate p tabs params (some s) (.declare d)) := by
  rw [← plan.exact live before]
  simp only [Requirements.opening,Requirements.Requirement.allows,Bool.and_eq_true,beq_iff_eq]
  exact ⟨fun ⟨fresh,tx,lock⟩ => ⟨fresh,tx,lock⟩,fun h => ⟨h.vacant,h.block,h.writable⟩⟩

/-- Only table snapshots, optionally with a vacant public routine registry,
leave session binding to the caller. A partial session cannot be discarded. -/
def tableInput (src : String) : Bool := Id.run do
  let .ok obj := (Json.parse src).bind Json.getObj? | return false
  let empty := Json.mkObj [("searchPath",toJson ["public"]),("definitions",.arr #[])]
  return obj.contains "tables" && obj.toList.all fun (k,v) =>
    k == "tables" || (k == "rawModeVariables" && v == Json.arr #[]) ||
    (k == "routineRegistry" && v == empty)

def profileName := "sqlean-pg16-cursor-opening-v0.1"

def conditions := [
  "A well-formed live PostgreSQL 16.15 session with ready named portals, unchanged table descriptors, stock functions and operators, and permission to run the query.",
  "The name must be unused. WITHOUT HOLD requires an active transaction. A read-only session requires readOnlyAdmitted. The effect describes a successful opening under those conditions.",
  "The query determines the portal columns. Planning, execution, row values, materialization and any unspecified scrollability are external."]

def effect (d : CursorDeclaration) : Json :=
  Json.mkObj [("kind","conditional-cursor-opening"),("command","declare"),("name",toJson d.name),
    ("position","before"),("hold",toJson (held d)),("scrollable",toJson (declaredScroll d)),
    ("commit",toJson (if held d then "hold" else "close")),("otherPortals","preserve-order")]

end SQLean.CursorContract.Opening
