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

def check (state : Option State) (cmd : RenameCommand) (fuel : Nat) : Except Failure (Certificate state cmd) := do
  if fuel == 0 then throw exhausted
  if let some code := actionError cmd then throw (invalid ("postgresql." ++ code) "PostgreSQL rejects this name or argument mode during its parse action")
  match hs : state with
  | none => throw (unsupported "rename.catalog" "Supply the object, role, relation and member catalog")
  | some s =>
    if wf : legal s = true then
      match h : transition s cmd with
      | .ok result => return ⟨s,result,hs,wf,h⟩
      | .error .outside => throw (unsupported "rename.scope" "Additional PostgreSQL catalog lookup or dependency rules are required")
      | .error (.sql code) => throw (invalid ("postgresql." ++ code) "PostgreSQL rename precondition failed")
    else throw (invalid "rename.catalog" "Inconsistent rename catalog identity or dependency")
end SQLean.RenameContract
