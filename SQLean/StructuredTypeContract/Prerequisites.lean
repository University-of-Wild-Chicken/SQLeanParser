import SQLean.StructuredTypeContract.Spec
import SQLean.ObjectPrerequisites

namespace SQLean.StructuredTypeContract
open Advanced
open Lean (Json toJson)

structure Inspection (source : String) (cmd : StructuredTypeDDL) where
  context : ObjectPrerequisites.Compact source
  possible : Bool
  checked : decide (WellShaped cmd) = possible

def inspect? (source : String) (cmd : StructuredTypeDDL) : Option (Inspection source cmd) := do
  return ⟨← ObjectPrerequisites.compact? source,_,rfl⟩

theorem Inspection.refutes (r : Inspection source cmd) (h : r.possible = false) :
    ¬ Nonempty (Certificate input cmd) := by
  rintro ⟨c⟩
  exact of_decide_eq_false (r.checked.trans h) c.shape

def Inspection.json (r : Inspection source cmd) : Json :=
  let (action,path,count) := match cmd with
    | .range ns keys => ("range",ns,keys.length)
    | .alterComposite ns cmds => ("alter",ns,cmds.length)
    | .composite ns fields => ("composite",ns,fields.length)
  Json.mkObj [("kind",toJson "structured-type-prerequisites"),("stage",toJson "catalog-check"),
    ("status",toJson (if r.possible then "unsupported" else "invalid")),
    ("resolution",toJson (if r.possible then "lookup" else "type-definition")),
    ("target",toJson path),("action",toJson action),("count",toJson count),
    ("obligations",Json.arr #[Json.mkObj [
      ("field",toJson "structuredTypeState"),("type",toJson "StructuredTypeContract.State")]])]

end SQLean.StructuredTypeContract
