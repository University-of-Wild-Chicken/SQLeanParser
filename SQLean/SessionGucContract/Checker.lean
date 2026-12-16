import SQLean.SessionGucContract.Spec
import SQLean.GucContract.Checker
import Lean.Data.Json

namespace SQLean.SessionGucContract
open Advanced SelectContract
open Lean (Json FromJson ToJson fromJson? toJson)

deriving instance FromJson, ToJson for Value
deriving instance FromJson, ToJson for Entry
deriving instance FromJson, ToJson for Role
deriving instance FromJson, ToJson for LocaleFact
deriving instance FromJson, ToJson for HookCatalog
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some j := (← (← Json.parse source).getObj?).get? "sessionSettings" | return none
  let s ← fromJson? j
  unless toJson (s : State) == j do throw "Unexpected session settings fields"
  return some s

def check (s : State) (cmd : GucCommand) (fuel : Nat := 1024) (site : Site := .supplied) :
    Except Failure (Certificate s cmd site) := do
  if fuel == 0 then throw exhausted
  if wf : legal s = true then
    match h : transition s cmd site with
    | .ok result =>
      if hw : legal result.state = true then return ⟨result,wf,h,hw⟩
      else throw (unsupported "guc.successor" "Missing or inconsistent session state after SET")
    | .error .outside => throw (unsupported "guc.scope" "This command requires additional setting metadata or a PostgreSQL check hook")
    | .error (.sql code) => throw (invalid ("postgresql." ++ code) "PostgreSQL session setting precondition failed")
  else throw (invalid "guc.catalog" "Inconsistent session settings or role registry")

def Certificate.descriptor (c : Certificate s cmd site) : List SelectContract.OutputColumn :=
  c.output.columns.map fun (n,nullable) => ⟨n,⟨.text,nullable⟩,some .databaseDefault⟩

end SQLean.SessionGucContract
