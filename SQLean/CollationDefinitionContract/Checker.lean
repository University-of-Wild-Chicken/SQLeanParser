import SQLean.CollationDefinitionContract.Spec
import SQLean.SelectContract.Checker
import Lean.Data.Json

namespace SQLean.CollationDefinitionContract
open Advanced SelectContract
open Lean (FromJson ToJson fromJson? toJson)
deriving instance FromJson, ToJson for Names, Locale, Row, ProviderFact, State

def decode (src : String) : Except String (Option State) := do
  let some doc := (← (← Lean.Json.parse src).getObj?).get? "collationDefinitionState" | return none
  let s ← fromJson? doc
  unless toJson (s : State) == doc do throw "Unexpected collation definition fields"
  return some s

def check (input : Option State) (cmd : CreateCollation) (fuel : Nat) : Except Failure (Certificate input cmd) := do
  if fuel == 0 then throw exhausted
  match h : input with
  | none => throw (unsupported "create_collation.catalog" "Supply collationDefinitionState")
  | some before =>
    if wf : legal before then
      match step : apply before cmd with
      | .error (.sql code) => throw (invalid ("postgresql." ++ code) "Collation creation precondition failed")
      | .error (.outside msg) => throw (unsupported "create_collation.coverage" msg)
      | .ok out => if output : legal out then return ⟨before,h,wf,out,step,output⟩
    throw (unsupported "create_collation.catalog" "Inconsistent collation inventory")

end SQLean.CollationDefinitionContract
