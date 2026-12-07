import SQLean.SystemConfigContract.Spec
import SQLean.SelectContract.ExpressionChecker
import Lean.Data.Json

namespace SQLean.SystemConfigContract
open Advanced SelectContract
open Lean (Json FromJson ToJson fromJson? toJson)

deriving instance FromJson, ToJson for Domain
deriving instance FromJson, ToJson for SystemConfigContract.Parameter
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some j := (← (← Json.parse source).getObj?).get? "systemConfigState" | return none
  let s : State ← fromJson? j
  unless toJson s == j do throw "Unexpected systemConfigState fields"
  return some s

private def failure : Error → Failure
  | .lookup => unsupported "alter_system.parameter" "The setting is absent from the supplied PostgreSQL registry"
  | .uncertain => unsupported "alter_system.domain" "This setting value needs another validation or unit-conversion rule"
  | .permission => invalid "postgresql.42501" "ALTER SYSTEM requires the parameter privilege or a superuser"
  | .value => invalid "postgresql.22023" "Invalid value for configuration parameter"
  | .fixed => invalid "postgresql.55P02" "Parameter cannot be changed in postgresql.auto.conf"
  | .active => invalid "postgresql.25001" "ALTER SYSTEM cannot run inside a transaction block"
  | .failed => invalid "postgresql.25P02" "The current transaction is aborted"

def check (state : Option State) (phase : TransactionControlContract.Phase) (cmd : SystemConfig) (fuel : Nat) :
    Except Failure (Certificate state phase cmd) := do
  if fuel == 0 then throw exhausted
  match hs : state with
  | none => throw (unsupported "alter_system.catalog" "Supply effective parameter privileges and auto-configuration file entries")
  | some s =>
    if wf : wellFormed s then
      match ht : transition s phase cmd with
      | .error e => throw (failure e)
      | .ok out =>
        if h : wellFormed out then return ⟨s,out,hs,wf,ht,h⟩
        else throw (invalid "alter_system.output" "Inconsistent resulting configuration state")
    else throw (invalid "alter_system.catalog" "Inconsistent parameter or configuration file metadata")

end SQLean.SystemConfigContract
