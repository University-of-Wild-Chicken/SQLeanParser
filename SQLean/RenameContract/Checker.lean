import SQLean.RenameContract.Spec
import SQLean.ObjectOwnerContract.Checker

namespace SQLean.RenameContract
open Advanced SelectContract
open Lean (Json FromJson ToJson fromJson? toJson)
deriving instance FromJson, ToJson for Relation
deriving instance FromJson, ToJson for Member
deriving instance FromJson, ToJson for RoutineSignature
deriving instance FromJson, ToJson for State
deriving instance ToJson for Output

def decode (source : String) : Except String (Option State) := do
  let some j := (← (← Json.parse source).getObj?).get? "renameState" | return none
  let s ← fromJson? j
  unless toJson (s : State) == j do throw "Unexpected rename catalog fields"
  return some s

def slotConditions := [
  "Stable PostgreSQL 16.15 names, search path and ownership. Both names refer to the same signature or parent scope.",
  "A collision rules out success. Lookup or permission checks can determine the first SQLSTATE."]

def slotRequirements (cmd : RenameCommand) (s : Slot) : Lean.Json :=
  let resolution := if collision cmd then "catalog-independent-refutation"
    else if s.old == s.fresh then "absence-only" else "lookup"
  Lean.Json.mkObj [
    ("kind",toJson "rename-prerequisites"), ("stage",toJson "catalog-check"),
    ("resolution",toJson resolution), ("status",toJson (if collision cmd then "invalid" else "unsupported")),
    ("oldName",toJson s.old), ("newName",toJson s.fresh), ("ifRelationExists",toJson s.guarded),
    ("conditions",toJson slotConditions),
    ("obligations",Lean.Json.arr #[Lean.Json.mkObj [("field",toJson "renameState"),
      ("type",toJson "RenameContract.State")]])]

def check (state : Option State) (cmd : RenameCommand) (fuel : Nat)
    (explicitSnapshot : Bool := true) : Except Failure (Certificate state cmd) := do
  if fuel == 0 then throw exhausted
  if let some code := actionError cmd then throw (invalid ("postgresql." ++ code) "PostgreSQL rejects this name or argument mode during its parse action")
  match hs : state with
  | none =>
    if explicitSnapshot then
      if h : collision cmd then
        have _blocked := no_certificate_of_collision h
        throw (invalid "rename.collision" "The original and requested name occupy the same slot")
    throw (unsupported "rename.catalog" "Supply the object, role, relation and member catalog")
  | some s =>
    if wf : legal s = true then
      match h : transition s cmd with
      | .ok result =>
        if clear : collision cmd = false then
          return ⟨s,result,hs,wf,h,slots_of_no_collision clear⟩
        throw (unsupported "rename.scope" "The inventory does not establish a free destination")
      | .error .outside => throw (unsupported "rename.scope" "Additional PostgreSQL catalog lookup or dependency rules are required")
      | .error (.sql code) => throw (invalid ("postgresql." ++ code) "PostgreSQL rename precondition failed")
    else throw (invalid "rename.catalog" "Inconsistent rename catalog identity or dependency")
end SQLean.RenameContract
