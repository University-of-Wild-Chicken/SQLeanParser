import SQLean.ForeignContract.Spec
import SQLean.SelectContract.Checker
import Lean.Data.Json

namespace SQLean.ForeignContract
open Advanced SelectContract
open Lean (FromJson ToJson Json fromJson? toJson)

deriving instance FromJson, ToJson for Wrapper
deriving instance FromJson, ToJson for Server
deriving instance FromJson, ToJson for Mapping
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some doc := (← (← Json.parse source).getObj?).get? "foreignState" | return none
  let s : State ← fromJson? doc
  unless toJson s == doc do throw "Unexpected foreignState fields"
  return some s

private def failure : Error → Failure
  | .function => unsupported "foreign.function" "A named handler or validator requires a catalog routine binding"
  | .validator => unsupported "foreign.validator" "This wrapper invokes an external options validator"
  | .permission => invalid "postgresql.42501" "Current role lacks the required owner, USAGE or superuser privilege"
  | .missing => invalid "postgresql.42704" "Required foreign object, role or option is absent"
  | .duplicate => invalid "postgresql.42710" "Foreign object or option already exists"
  | .conflict => invalid "postgresql.42601" "Conflicting or redundant handler or validator clauses"
  | .encoding => invalid "postgresql.22023" "Option names must be representable in the PostgreSQL options array"

def check (state : Option State) (cmd : ForeignDDL) (fuel : Nat) : Except Failure (Certificate state cmd) := do
  if fuel == 0 then throw exhausted
  match hs : state with
  | none => throw (unsupported "foreign.catalog" "Provide the foreign catalog and the actor's effective privileges")
  | some s =>
    if wf : wellFormed s then
      match step : transition s cmd with
      | .error e => throw (failure e)
      | .ok next =>
        if output : wellFormed next then return ⟨s,next,hs,wf,step,output⟩
        else throw (invalid "foreign.catalog_output" "Inconsistent foreign catalog successor")
    else throw (invalid "foreign.catalog" "Inconsistent foreign catalog")

end SQLean.ForeignContract
