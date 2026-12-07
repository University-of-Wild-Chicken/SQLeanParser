import SQLean.TransactionContract
import Lean.Data.Json

namespace SQLean.TransactionContract
open Lean (Json toJson fromJson?)
open Advanced

deriving instance Lean.FromJson, Lean.ToJson for IsolationLevel
deriving instance Lean.FromJson, Lean.ToJson for Characteristics
deriving instance Lean.ToJson for Savepoint

structure Environment where
  defaults : Characteristics := {}
  state : State := .idle
  deriving Inhabited

def Environment.toJson (env : Environment) : Json := Id.run do
  let common := [("defaults", Lean.toJson env.defaults)]
  let some (phase, b) := (match env.state with
    | .idle => none
    | .active b => some ("active", b)
    | .failed b => some ("failed", b)) | return Json.mkObj (("phase", "idle") :: common)
  return Json.mkObj (common ++ [("phase", Lean.toJson phase), ("current", Lean.toJson b.current),
    ("snapshotTaken", Lean.toJson b.snapshotTaken), ("savepoints", Lean.toJson b.savepoints)])

private def exactFields (json : Json) (fields : List String) : Except String Unit := do
  let obj ← json.getObj?
  unless obj.size == fields.length && fields.all obj.contains do
    throw s!"expected transaction metadata fields {String.intercalate ", " fields}"

private def settings (json : Json) : Except String Characteristics := do
  exactFields json ["isolation", "readOnly", "deferrable"]
  fromJson? json

private def savepoint (json : Json) : Except String Savepoint := do
  exactFields json ["name", "entry"]
  let name ← (← json.getObjVal? "name").getStr?
  unless decide (NameValid name) do throw "invalid savepoint name in input state"
  return ⟨name, ← settings (← json.getObjVal? "entry")⟩

def Environment.decode (source : String) : Except String Environment := do
  let json ← Json.parse source
  let obj ← json.getObj?
  let defaults : Characteristics ← match obj.get? "defaults" with
    | none => pure {} | some value => settings value
  let phase ← (← json.getObjVal? "phase").getStr?
  let allowed := if phase == "idle" then ["defaults", "phase"]
    else ["defaults", "phase", "current", "snapshotTaken", "savepoints"]
  for (key, _) in obj.toList do
    unless allowed.contains key do throw s!"unexpected transaction state field {key}"
  if phase == "idle" then return ⟨defaults, .idle⟩
  unless phase == "active" || phase == "failed" do throw "expected idle, active or failed phase"
  let current ← match obj.get? "current" with
    | none => pure defaults | some value => settings value
  let snapshot ← match obj.get? "snapshotTaken" with
    | none => pure false | some value => value.getBool?
  let points : List Savepoint ← match obj.get? "savepoints" with
    | none => pure [] | some value => (← value.getArr?).toList.mapM savepoint
  let block : Block := ⟨current, snapshot, points⟩
  return ⟨defaults, if phase == "active" then .active block else .failed block⟩

end SQLean.TransactionContract
