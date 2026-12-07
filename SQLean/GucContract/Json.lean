import SQLean.GucContract.Spec
import Lean.Data.Json

namespace SQLean.GucContract
open Lean (Json toJson)

def valuesJson (v : Values) : Json :=
  Json.mkObj [(Key.seqscan.name, toJson v.seqscan), (Key.indexscan.name, toJson v.indexscan),
    (Key.hashjoin.name, toJson v.hashjoin)]

def encode (s : State) : Json :=
  Json.mkObj [("autocommit", toJson s.autocommit), ("current", valuesJson s.current), ("reset", valuesJson s.reset)]

def values (j : Json) : Except String Values := do
  let flag := fun k : Key => (j.getObjVal? k.name).bind Json.getBool?
  return ⟨← flag .seqscan, ← flag .indexscan, ← flag .hashjoin⟩

def decode (source : String) : Except String State := do
  let j ← Json.parse source
  let state : State := ⟨← (j.getObjVal? "autocommit").bind Json.getBool?,
    ← values (← j.getObjVal? "current"), ← values (← j.getObjVal? "reset")⟩
  unless j == encode state do throw "Unexpected keys in the Boolean GUC state"
  return state

end SQLean.GucContract
