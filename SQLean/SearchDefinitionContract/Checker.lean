import SQLean.SearchDefinitionContract.Spec
import SQLean.CollationDefinitionContract.Checker
import SQLean.BaseTypeContract.Checker
import SQLean.SelectContract.Checker
import Lean.Data.Json

namespace SQLean.SearchDefinitionContract
open Advanced SelectContract
open Lean (FromJson ToJson fromJson? toJson)
deriving instance FromJson, ToJson for SearchDefinitionKind, OptionValue, Row, State

def decode (src : String) : Except String (Option State) := do
  let some doc := (← (← Lean.Json.parse src).getObj?).get? "searchDefinitionState" | return none
  let s ← fromJson? doc
  unless toJson (s : State) == doc do throw "Unexpected text search definition fields"
  return some s

def check (input : Option State) (cmd : SearchDefinition) (fuel : Nat) : Except Failure (Certificate input cmd) := do
  if fuel == 0 then throw exhausted
  match h : input with
  | none => throw (unsupported "create_text_search.catalog" "Supply searchDefinitionState")
  | some before =>
    if wf : legal before then
      match step : apply before cmd with
      | .error (.sql code) => throw (invalid ("postgresql." ++ code) "Text search creation precondition failed")
      | .error (.outside msg) => throw (unsupported "create_text_search.coverage" msg)
      | .ok out => if output : legal out then return ⟨before,h,wf,out,step,output⟩
    throw (unsupported "create_text_search.catalog" "Inconsistent text search inventory")

end SQLean.SearchDefinitionContract
