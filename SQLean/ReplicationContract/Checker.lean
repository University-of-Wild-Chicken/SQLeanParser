import SQLean.ReplicationContract.Spec
import SQLean.SelectContract.Checker
import Lean.Data.Json

namespace SQLean.ReplicationContract
open Advanced SelectContract
open Lean (FromJson ToJson Json fromJson? toJson)

deriving instance FromJson, ToJson for PublicationFilter
deriving instance FromJson, ToJson for RelId
deriving instance FromJson for Column
instance : ToJson Column where
  toJson c := Json.mkObj ([("name",toJson c.name),("boolean",toJson c.boolean),("filterSafe",toJson c.filterSafe),
    ("generated",toJson c.generated)] ++ c.xml.toList.map (fun b => ("xml",toJson b)))
deriving instance FromJson, ToJson for Relation
deriving instance FromJson, ToJson for Member
deriving instance FromJson, ToJson for Publication
deriving instance FromJson, ToJson for WalPositions
deriving instance FromJson, ToJson for LocalOptions
deriving instance FromJson for Subscription
instance : ToJson Subscription where
  toJson s := Json.mkObj ([("name",toJson s.name),("owner",toJson s.owner),
    ("connection",toJson s.connection),("publications",toJson s.publications),
    ("slotName",toJson s.slotName),("enabled",toJson s.enabled),("binary",toJson s.binary),
    ("syncing",toJson s.syncing),("passwordRequired",toJson s.passwordRequired),("wal",toJson s.wal)] ++
    s.localOptions.toList.map (fun o => ("localOptions",toJson o)))
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some doc := (← (← Json.parse source).getObj?).get? "replicationState" | return none
  let rows ← (← doc.getObjVal? "subscriptions").getArr?
  let rows ← rows.mapM fun row => do
    let obj ← row.getObj?
    return if obj.contains "wal" then row else row.setObjVal! "wal" .null
  let doc := doc.setObjVal! "subscriptions" (.arr rows)
  let state : State ← fromJson? doc
  unless toJson state == doc do throw "Unexpected replicationState fields"
  return some state

def check (state : Option State) (cmd : ReplicationDDL) (fuel : Nat) : Except Failure (Certificate state cmd) := do
  if fuel == 0 then throw exhausted
  if invalidObjectList cmd then throw (invalid "postgresql.42601" "Invalid publication object continuation")
  match hs : state with
  | none => throw (unsupported "replication.catalog" "Supply the local publication and subscription catalog")
  | some s =>
    if wf : wellFormed s then
      match h : transition s cmd with
      | .error (.invalid code) => throw (invalid ("postgresql." ++ code) "A PostgreSQL replication precondition fails")
      | .error (.outside why) => throw (unsupported "replication.scope" why)
      | .ok after =>
        if w : wellFormed after then return ⟨s,after,hs,wf,h,w⟩
        else throw (unsupported "replication.successor" "The changed replication catalog exceeds the represented state")
    else throw (invalid "replication.catalog" "Malformed local replication inventory")

end SQLean.ReplicationContract
