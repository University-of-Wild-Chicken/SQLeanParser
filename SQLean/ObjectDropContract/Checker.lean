import SQLean.ObjectDropContract.Spec
import SQLean.RoutineDropContract.Checker

namespace SQLean.ObjectDropContract
open Advanced SelectContract
open Lean (fromJson? toJson FromJson ToJson)
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some obj := (← (← Lean.Json.parse source).getObj?).get? "objectDropState" | return none
  let mut normalized := obj
  for (key,value) in [("inTransactionBlock", Lean.Json.null),("databaseEncoding",.null),("collationEncodings",.arr #[])] do
    unless (← normalized.getObj?).contains key do normalized := normalized.setObjVal! key value
  let s ← fromJson? normalized
  unless toJson (s : State) == normalized do throw "Unexpected objectDropState fields"
  return some s

def check (snapshot : Option State) (cmd : ObjectRemoval) (fuel := 1024) : Except Failure (Certificate snapshot cmd) := do
  if fuel == 0 then throw exhausted
  match supplied : snapshot with
  | none => throw (unsupported "object_drop.catalog" "Supply closed object names, identities, ownership and pg_depend edges")
  | some s =>
    if input : legal s then
      match step : transition s cmd with
      | .ok out =>
        if post : legal out.after then return ⟨s,supplied,input,out,step,post⟩
        throw (unsupported "object_drop.successor" "The remaining metadata requires an additional catalog transition")
      | .error (.sql code) => throw (invalid ("postgresql." ++ code) "PostgreSQL object lookup, ownership or deletion precondition failed")
      | .error .outside => throw (unsupported "object_drop.catalog" "The name, type or dependency observation is incomplete")
    throw (invalid "object_drop.catalog" "Inconsistent object drop inventory")

end SQLean.ObjectDropContract
