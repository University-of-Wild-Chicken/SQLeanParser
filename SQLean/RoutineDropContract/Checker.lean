import SQLean.RoutineDropContract.Spec
import SQLean.RenameContract.Checker
import SQLean.SecurityLabelContract.Checker

namespace SQLean.RoutineDropContract
open Advanced SelectContract
open Lean (Json FromJson ToJson fromJson? toJson)
deriving instance FromJson, ToJson for Dependency
deriving instance FromJson, ToJson for Column
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some j := (← (← Json.parse source).getObj?).get? "routineDropState" | return none
  let s ← fromJson? j
  unless toJson (s : State) == j do throw "Unexpected routine deletion catalog fields"
  return some s

def check (s : State) (cmd : RoutineRemoval) (fuel : Nat := 1024) : Except Failure (Certificate s cmd) := do
  if fuel == 0 then throw exhausted
  if wf : legal s = true then
    match h : transition s cmd with
    | .ok o =>
      if after : legal o.after = true then return ⟨o,wf,h,after⟩
      else throw (unsupported "routine_drop.successor" "Additional dependent catalog transitions are required")
    | .error (.sql code) =>
      have _blocked := noCertificate h
      throw (invalid ("postgresql." ++ code) "PostgreSQL routine lookup, ownership or deletion precondition failed")
    | .error .outside => throw (unsupported "routine_drop.catalog" "The routine, type or dependency inventory requires additional evidence")
  else throw (invalid "routine_drop.catalog" "The supplied catalog contains inconsistent object identities or dependency records")

structure Registered (env : Option State) (cmd : RoutineRemoval) where
  before : State
  supplied : env = some before
  certificate : Certificate before cmd

def checkRegistered (env : Option State) (cmd : RoutineRemoval) (fuel : Nat) :
    Except Failure (Registered env cmd) := do
  if fuel == 0 then throw exhausted
  if malformedName cmd then throw (invalid "postgresql.42601" "A routine name may contain only identifier components")
  match h : env with
  | none => throw (unsupported "routine_drop.catalog" "Supply PostgreSQL routine and dependency addresses")
  | some s => return ⟨s,h,← check s cmd fuel⟩

end SQLean.RoutineDropContract
