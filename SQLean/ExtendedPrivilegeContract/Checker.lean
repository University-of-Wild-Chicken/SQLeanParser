import SQLean.ExtendedPrivilegeContract.Spec
import SQLean.RoutineDropContract.Checker

namespace SQLean.ExtendedPrivilegeContract
open Advanced SelectContract
open Lean (FromJson ToJson fromJson? toJson Json)
deriving instance FromJson, ToJson for ParameterAcl
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let doc ← (← Json.parse source).getObj?
  let some j := doc.get? "extendedPrivilegeState" | return none
  return some (← fromJson? j)

def check (st : Option State) (cat : Option Catalog) (cmd : ExtendedPrivileges) (fuel : Nat)
    (early : Bool := true) :
    Except Failure (Certificate st cat cmd) := do
  if fuel == 0 then throw exhausted
  match hs : st,hc : cat with
  | some s,some c =>
    if wf : legal s c = true then
      match h : apply s c cmd with
      | .ok (after,catalog) =>
        if out : legal after catalog = true then return ⟨s,c,⟨hs,hc⟩,wf,after,catalog,h,out⟩
        else throw (unsupported "extended_privilege.output" "Successor ACL inventory is incomplete")
      | .error (.sql code) => throw (invalid ("postgresql." ++ code) "PostgreSQL rejected the grant or revoke")
      | .error .outside => throw (unsupported "extended_privilege.scope" "Missing object identity, grant-chain or parameter data")
    else throw (unsupported "extended_privilege.catalog" "Inconsistent role, ACL, or object inventory")
  | _,_ =>
    if early && st.isNone && cat.isNone then
      if let some code := firstOidError cmd then
        throw (invalid ("postgresql." ++ code) "Invalid first large object identifier")
    throw (unsupported "extended_privilege.catalog" "Supply routineDropState and extendedPrivilegeState")

end SQLean.ExtendedPrivilegeContract
