import SQLean.SequenceContract.Spec
import Lean.Data.Json
namespace SQLean.SequenceContract
open Advanced
open Lean (Json toJson)
deriving instance Lean.ToJson, Lean.FromJson for NominalContract.Identity
instance : Lean.ToJson SequenceType := ⟨fun t => toJson t.sql⟩
instance : Lean.FromJson SequenceType := ⟨fun j => do
  match ← j.getStr? with
  | "smallint" => pure .smallint | "integer" => pure .integer | "bigint" => pure .bigint
  | _ => throw "unknown sequence type"⟩
instance : Lean.ToJson TablePersistence := ⟨fun t => toJson (match t with
  | .temporary => "t" | .unlogged => "u" | .permanent => "p")⟩
instance : Lean.FromJson TablePersistence := ⟨fun j => do
  match ← j.getStr? with
  | "p" => pure .permanent | "t" => pure .temporary | "u" => pure .unlogged
  | _ => throw "unknown sequence persistence"⟩
deriving instance Lean.ToJson, Lean.FromJson for OwnedColumn
deriving instance Lean.ToJson, Lean.FromJson for TableOwner
deriving instance Lean.ToJson, Lean.FromJson for Parameters
deriving instance Lean.ToJson, Lean.FromJson for Row
deriving instance Lean.ToJson, Lean.FromJson for Inventory

private def removeField (j : Json) (key : String) : Json :=
  match j with | .obj fields => .obj (fields.erase key) | _ => j

/-- Preserve the original permanent-sequence snapshot format. Record physical
persistence and the active backend namespace when they affect the state. -/
def inventoryJson (s : Inventory) : Json := Id.run do
  let rows := s.entries.map (fun r => if r.persistence == .permanent then removeField (toJson r) "persistence" else toJson r)
  let j := (toJson s).setObjVal! "entries" (toJson rows)
  let j := if s.closedTypeNames.isEmpty then removeField j "closedTypeNames" else j
  return if s.tempNamespace.isNone && !s.tempPrivilege then removeField (removeField j "tempNamespace") "tempPrivilege" else j

def readInventory (source : String) : Except String Inventory := do
  let j ← Json.parse source
  let exact := fun (v : Json) (names : List String) => do
    for (key,_) in (← v.getObj?).toList do unless names.contains key do throw s!"unknown sequence field {key}"
    for name in names do let _ ← v.getObjVal? name; pure ()
  let optional := fun (v : Json) (ks : List String) => ks.filter fun k => (v.getObjVal? k).isOk
  exact j (["actor","closedNames","createSchemas","usageSchemas","defaultAclSchemas","tables","entries"] ++ optional j ["tempNamespace","tempPrivilege","closedTypeNames"])
  for t in ← (← j.getObjVal? "tables").getArr? do
    exact t ["id","owner"]
    exact (← t.getObjVal? "id") ["schema","name"]
  for r in ← (← j.getObjVal? "entries").getArr? do
    exact r (["id","owner","params","ownedBy","identity"] ++ optional r ["persistence"])
    exact (← r.getObjVal? "id") ["schema","name"]
    exact (← r.getObjVal? "params") ["type","increment","min","max","start","last","called","cache","cycle"]
    let owned ← r.getObjVal? "ownedBy"
    unless owned == Json.null do
      exact owned ["id","column"]
      exact (← owned.getObjVal? "id") ["schema","name"]
  let withDefault := fun (obj : Json) (key : String) (fallback : Json) =>
    if (obj.getObjVal? key).isOk then obj else obj.setObjVal! key fallback
  let rows := (← (← j.getObjVal? "entries").getArr?).map fun row => withDefault row "persistence" "p"
  let j := withDefault (withDefault j "tempNamespace" Json.null) "tempPrivilege" (toJson false)
  let j := withDefault j "closedTypeNames" (.arr #[])
  Lean.fromJson? (j.setObjVal! "entries" (.arr rows))

/-- The same inventory can travel in a typed statement context or a file.
Two sources would make both the input and the successor ambiguous. -/
def readState (source : String) (file : Option String) : Except String (Option Inventory) := do
  match (← (← Json.parse source).getObj?).get? "sequenceState",file with
  | none,none => return none
  | none,some text => return some (← readInventory text)
  | some obj,none => return some (← readInventory obj.compress)
  | some _,some _ => throw "Supply sequenceState or --sequence-state only once"

def updateState (doc : Json) (inv : Inventory) : Json :=
  if (doc.getObjVal? "sequenceState").isOk then doc.setObjVal! "sequenceState" (inventoryJson inv)
  else doc

end SQLean.SequenceContract
