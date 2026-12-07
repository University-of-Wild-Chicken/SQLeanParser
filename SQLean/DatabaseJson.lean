import SQLean.DatabaseState
import Lean.Data.Json

namespace SQLean
open Lean (Json)

deriving instance Lean.FromJson, Lean.ToJson for DatabaseLayout
deriving instance Lean.FromJson, Lean.ToJson for DatabaseEntry
deriving instance Lean.FromJson, Lean.ToJson for DatabaseInventory

def decodeDatabaseInventory (j : Json) : Except String DatabaseInventory := do
  let keys := fun (v : Json) (names : List String) => do
    for (k,_) in (← v.getObj?).toList do unless names.contains k do throw s!"unknown database catalog field {k}"
  keys j ["current","entries"]
  for e in ← (← j.getObjVal? "entries").getArr? do
    keys e ["name","owner","isTemplate","allowConnections","connectionLimit","defaultAcl","layout","quiet","dropReady","cloneReady"]
    keys (← e.getObjVal? "layout") ["encoding","tablespace","provider","collate","ctype","icuLocale","icuRules","collationVersion","actualVersion"]
  Lean.fromJson? j

end SQLean
