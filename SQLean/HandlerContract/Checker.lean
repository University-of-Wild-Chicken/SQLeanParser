import SQLean.HandlerContract.Spec
import SQLean.ConversionContract.Json
import SQLean.SelectContract.ExpressionChecker
namespace SQLean.HandlerContract
open Advanced SelectContract
open Lean (Json FromJson ToJson fromJson? toJson)

deriving instance FromJson, ToJson for Language
deriving instance FromJson, ToJson for AccessMethod
deriving instance FromJson, ToJson for Conversion
deriving instance FromJson, ToJson for State

def reportState (s : State) : Json :=
  let j := toJson s
  if s.catalogSchemas.isEmpty then
    match j with
    | .obj fields => .obj (fields.erase "catalogSchemas")
    | _ => j
  else j

def decode (source : String) : Except String (Option State) := do
  let some j := (← (← Json.parse source).getObj?).get? "handlerState" | return none
  let fields ← j.getObj?
  let normalized := if fields.contains "catalogSchemas" then j else j.setObjVal! "catalogSchemas" (.arr #[])
  let s : State ← fromJson? normalized
  unless reportState s == j do throw "Unexpected handler catalog fields"
  return some s

private def failure : Error → Failure
  | .privilege => invalid "postgresql.42501" "Insufficient privilege for this declaration"
  | .missingFunction => invalid "postgresql.42883" "No function has the required argument types"
  | .kind => invalid "postgresql.42809" "Handler function has the wrong result type"
  | .definition => invalid "postgresql.42P17" "Invalid encoding conversion definition"
  | .duplicate => invalid "postgresql.42710" "Duplicate object or default conversion"
  | .encoding => invalid "postgresql.42704" "Unknown encoding"
  | .crossDatabase => invalid "postgresql.0A000" "Cross-database references are unavailable"
  | .missingSchema => invalid "postgresql.3F000" "The requested schema is absent"
  | .scope => unsupported "handler.scope" "This declaration requires additional name resolution or handler implementation rules"

def check (state : Option State) (cmd : HandlerDDL) (fuel : Nat) : Except Failure (Certificate state cmd) := do
  if fuel == 0 then throw exhausted
  match hs : state with
  | none => throw (unsupported "handler.catalog" "Supply exact handler signatures and the registered catalogs")
  | some s =>
    if hi : legal s = true then
      match h : edit s cmd with
      | .error e => throw (failure e)
      | .ok after =>
        if ho : legal after = true then return ⟨s,after,hs,hi,h,ho⟩
        else throw (invalid "handler.catalog" "Invalid resulting handler catalog")
    else throw (invalid "handler.catalog" "Invalid supplied handler catalog")

end SQLean.HandlerContract
