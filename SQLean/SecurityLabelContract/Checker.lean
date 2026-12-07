import Lean.Data.Json
import SQLean.SecurityLabelContract.Spec
import SQLean.SelectContract.ExpressionChecker
namespace SQLean.SecurityLabelContract
open Advanced SelectContract
open Lean (Json FromJson ToJson fromJson? toJson)
deriving instance FromJson, ToJson for Address
deriving instance FromJson, ToJson for Object
deriving instance FromJson, ToJson for Entry
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some j := (← (← Json.parse source).getObj?).get? "securityLabelState" | return none
  let s ← fromJson? j
  unless toJson (s : State) == j do throw "Unexpected security label state fields"
  return some s

private def failure : Error → Failure
  | .sql code => invalid ("postgresql." ++ code) "Invalid object identifier"
  | .provider => invalid "postgresql.22023" "Label provider is missing or ambiguous"
  | .kind => invalid "postgresql.42809" "Security labels cannot be applied to this kind of object"
  | .privilege => invalid "postgresql.42501" "Insufficient privilege to assign this label"
  | .invalidName => invalid "postgresql.42602" "Invalid provider label"
  | .outside => unsupported "security_label.scope" "Additional catalog or provider-specific labeling rules are required"

def check (state : Option State) (cmd : SecurityLabel) (fuel : Nat) : Except Failure (Certificate state cmd) := do
  if fuel == 0 then throw exhausted
  match hs : state with
  | none => throw (unsupported "security_label.catalog" "Supply the loaded providers and object addresses")
  | some s =>
    if wf : legal s = true then
      match h : applyLabel s cmd with
      | .error e => throw (failure e)
      | .ok (a,rows) =>
        if out : legal {s with labels := rows} = true then return ⟨s,a,rows,hs,wf,h,out⟩
        else throw (invalid "security_label.catalog" "Inconsistent resulting labels")
    else throw (invalid "security_label.catalog" "Inconsistent object or provider inventory")
end SQLean.SecurityLabelContract
