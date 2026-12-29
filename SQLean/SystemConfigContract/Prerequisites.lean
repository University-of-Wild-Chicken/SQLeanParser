import SQLean.SystemConfigContract.Spec
import SQLean.ObjectPrerequisites

namespace SQLean.SystemConfigContract
open Advanced TransactionControlContract
open Lean (Json toJson)

/-- A registered parameter cannot authorize a statement inside a transaction. -/
theorem Certificate.idle (c : Certificate state phase cmd) : phase = .idle := by
  have h := c.step
  cases phase with
  | idle => rfl
  | active | failed => contradiction

structure Inspection (source : String) (phase : Phase) (cmd : SystemConfig) where
  context : ObjectPrerequisites.Compact source
  possible : Bool
  checked : decide (phase = .idle) = possible

def inspect? (source : String) (phase : Phase) (cmd : SystemConfig) :
    Option (Inspection source phase cmd) := do
  return ⟨← ObjectPrerequisites.compact? source,_,rfl⟩

theorem Inspection.refutes (r : Inspection source phase cmd) (h : r.possible = false) :
    ¬ Nonempty (Certificate state phase cmd) := by
  rintro ⟨c⟩
  exact of_decide_eq_false (r.checked.trans h) c.idle

def Inspection.json (r : Inspection source phase cmd) : Json :=
  let (action,target) := match cmd with
    | .resetAll => ("reset-all",[])
    | .reset ns => ("reset",ns)
    | .set ns none => ("default",ns)
    | .set ns (some _) => ("set",ns)
  let needs := if target.isEmpty then ["superuser"] else
    ["parameter", "file-eligibility", "alter-system-privilege"] ++
    (if action == "set" then ["value-domain"] else [])
  Json.mkObj [("kind",toJson "system-config-prerequisites"), ("stage",toJson "catalog-check"),
    ("status",toJson (if r.possible then "unsupported" else "invalid")),
    ("resolution",toJson (if r.possible then "registration" else "transaction")),
    ("target",toJson target), ("action",toJson action),
    ("obligations",toJson (["systemConfigState","idle-transaction","file-entries"] ++ needs))]

end SQLean.SystemConfigContract
