import SQLean.ObjectOwnerContract.Spec
import SQLean.SelectContract.ExpressionChecker
import Lean.Data.Json
namespace SQLean.ObjectOwnerContract
open Advanced SelectContract
open Lean (Json FromJson ToJson fromJson? toJson)
deriving instance FromJson, ToJson for Grant
deriving instance FromJson, ToJson for Role
deriving instance FromJson, ToJson for Object
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some j := (← (← Json.parse source).getObj?).get? "objectOwners" | return none
  let s ← fromJson? j
  unless toJson (s : State) == j do throw "Unexpected object owner snapshot fields"
  return some s

private def failure : Error → Failure
  | .privilege => invalid "postgresql.42501" "Insufficient ownership, role membership or required creation privilege"
  | .sql code => invalid ("postgresql." ++ code) "Invalid object identifier"
  | .role => invalid "postgresql.42704" "Recipient role does not exist"
  | .kind => invalid "postgresql.42809" "The object kind does not support this ownership command"
  | .outside => unsupported "object_owner.scope" "Additional object resolution or dependent ownership rules are required"

def check (state : Option State) (cmd : AlterOwner) (fuel : Nat) : Except Failure (Certificate state cmd) := do
  if fuel == 0 then throw exhausted
  match hs : state with
  | none => throw (unsupported "object_owner.catalog" "Supply owner, role privileges, namespace and ACL metadata")
  | some s =>
    if wf : legal s = true then
      match h : applyOwner s cmd with
      | .error e => throw (failure e)
      | .ok (o,result) =>
        if out : legal {s with objects := result} = true then return ⟨s,o,result,hs,wf,h,out⟩
        else throw (invalid "object_owner.catalog" "Inconsistent ownership successor")
    else throw (invalid "object_owner.catalog" "Inconsistent ownership inventory")
end SQLean.ObjectOwnerContract
