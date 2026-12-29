import SQLean.EnumContract.Spec
import SQLean.ObjectPrerequisites

namespace SQLean.EnumContract
open Advanced
open Lean (Json toJson)

structure Inspection (source : String) (cmd : EnumDDL) where
  context : ObjectPrerequisites.Compact source
  possible : Bool
  checked : possibleEdit cmd.edit = possible

def inspect? (source : String) (cmd : EnumDDL) : Option (Inspection source cmd) := do
  return ⟨← ObjectPrerequisites.compact? source,_,rfl⟩

theorem Inspection.refutes (r : Inspection source cmd) (h : r.possible = false) :
    ¬ Nonempty (Certificate input cmd) := by
  rintro ⟨c⟩
  have good := c.transition.possible
  rw [r.checked,h] at good
  contradiction

def Inspection.json (r : Inspection source cmd) : Json :=
  let action := match cmd.edit with
    | .create _ => "create"
    | .add _ true _ => "add-if-absent"
    | .add .. => "add"
    | .rename .. => "rename"
  Json.mkObj [("kind",toJson "enum-prerequisites"), ("stage",toJson "catalog-check"),
    ("status",toJson (if r.possible then "unsupported" else "invalid")),
    ("resolution",toJson (if r.possible then "lookup" else "labels")),
    ("target",toJson (cmd.database.toList ++ cmd.schema.toList ++ [cmd.name])),
    ("action",toJson action), ("obligations",Json.arr #[Json.mkObj [
      ("field",toJson "typeCatalog"), ("type",toJson "NominalContract.Snapshot")]])]

end SQLean.EnumContract
