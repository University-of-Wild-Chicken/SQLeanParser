import SQLean.TextSearchContract.Spec
import SQLean.SelectContract.Checker
import Lean.Data.Json

namespace SQLean.TextSearchContract
open Advanced SelectContract
open Lean (Json FromJson ToJson fromJson? toJson)

deriving instance FromJson, ToJson for MaintenanceValue
deriving instance FromJson, ToJson for Template
deriving instance FromJson, ToJson for Dictionary
deriving instance FromJson, ToJson for Configuration
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some j := (← (← Json.parse source).getObj?).get? "textSearchState" | return none
  let s ← fromJson? j
  unless toJson (s : State) == j do throw "Unexpected text search catalog fields"
  return some s

private def failure : Error → Failure
  | .namespace => invalid "postgresql.3F000" "Unknown schema"
  | .missing => invalid "postgresql.42704" "Missing text search object or token mapping"
  | .denied => invalid "postgresql.42501" "Dictionary or configuration ownership required"
  | .token => invalid "postgresql.22023" "Unknown token type for this parser"
  | .mapped => invalid "postgresql.23505" "Token already has a dictionary mapping"
  | .value => invalid "postgresql.22023" "Invalid dictionary option"
  | .syntax => invalid "postgresql.42601" "Malformed dictionary options"
  | .scope => unsupported "textsearch.scope" "This template, file, or object reference requires additional catalog rules"

private def resolveIn (s : State) (entries : List α) (key : α → Id) (r : ConstraintRef)
    (diagnose : Error → Failure := failure) :
    Except Failure {e // e ∈ entries ∧ resolve s (entries.map key) r = .ok (key e)} := do
  match h : resolve s (entries.map key) r with
  | .error err => throw (diagnose err)
  | .ok id =>
    match hb : entries.find? (fun e => decide (key e = id)) with
    | some e =>
      have eq := of_decide_eq_true (List.find?_some (p := fun x => decide (key x = id)) hb)
      return ⟨e,List.mem_of_find?_eq_some hb,eq.symm ▸ h⟩
    | none => throw (failure .missing)

private def step (s : State) : (cmd : TextSearchEdit) → Except Failure {after // Step s cmd after}
  | .dictionary r changes => do
    let ⟨d,member,found⟩ ← resolveIn s s.dictionaries Dictionary.id r
    if owned : d.owned = true then
      match h : changeOptions s d changes with
      | .ok _ => return ⟨_,.dictionary found member owned h⟩
      | .error e => throw (failure e)
    else throw (failure .denied)
  | .configuration r cmd => do
    -- Missing schemas count as missing configurations during target
    -- lookup only. Later dictionary references use ordinary resolution.
    let ⟨c,member,found⟩ ← resolveIn s s.configurations Configuration.id r
      (fun | .namespace => failure .missing | err => failure err)
    if owned : c.owned = true then
      match h : changeMapping s c cmd with
      | .ok _ => return ⟨_,.configuration found member owned h⟩
      | .error e => throw (failure e)
    else throw (failure .denied)

def check (state : Option State) (cmd : TextSearchEdit) (fuel : Nat) : Except Failure (Certificate state cmd) := do
  if fuel == 0 then throw exhausted
  match hs : state with
  | none => throw (unsupported "textsearch.catalog" "Supply text search parsers, dictionaries and token mappings")
  | some s =>
    if hi : legal s = true then
      let ⟨after,proof⟩ ← step s cmd
      if ho : legal after = true then return ⟨s,after,hs,hi,proof,ho⟩
      else throw (invalid "textsearch.output" "Invalid resulting text search catalog")
    else throw (invalid "textsearch.catalog" "Inconsistent text search catalog")

end SQLean.TextSearchContract
