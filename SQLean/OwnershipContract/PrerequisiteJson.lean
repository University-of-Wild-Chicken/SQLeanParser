import SQLean.OwnershipContract.Prerequisites
import SQLean.ClusterPrerequisiteJson

namespace SQLean.OwnershipContract.Prerequisites
open Advanced ClusterPrerequisites
open Lean (Json toJson)

structure Report (source : String) (cmd : OwnedCommand) : Prop where
  compact : ClusterPrerequisites.Projection source
  required : ∀ {state} (cert : Certificate state cmd), Required cert.before cmd cert.after

def inspect? (source : String) (cmd : OwnedCommand) : Option (PLift (Report source cmd)) := do
  let ⟨compact⟩ ← projection? source
  return ⟨⟨compact,fun cert => Prerequisites.required cert⟩⟩

def Report.json (_r : Report source cmd) : Json :=
  let recipient := match cmd.edit with
    | .drop _ => Json.null
    | .reassign ref => ClusterPrerequisites.role ref
  Json.mkObj [
    ("kind",toJson "bulk-ownership-prerequisites"),("stage",toJson "catalog-check"),
    ("operation",toJson (if cmd.edit matches .drop _ then "drop" else "reassign")),
    ("sources",toJson (cmd.sources.map ClusterPrerequisites.role)),("recipient",recipient),
    ("cascade",toJson (cmd.edit matches .drop true)),
    ("conditions",toJson [
      "Bind every role in order. Check effective privileges, pinning and clearance for all affected dependencies.",
      "Reassignment checks the recipient and class rules. Deletion checks containment and surviving ACLs."]),
    ("obligations",toJson [obligation "ownershipState" "OwnershipContract.State"]),
    ("status",toJson "unsupported"),("resolution",toJson "registration")]

end SQLean.OwnershipContract.Prerequisites
