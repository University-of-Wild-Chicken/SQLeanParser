import SQLean.SchemaMoveContract.Spec
import SQLean.ClusterPrerequisiteJson
import SQLean.ObjectPrerequisites

namespace SQLean.SchemaMoveContract.Prerequisites
open Advanced ClusterPrerequisites
open Lean (Json toJson)

structure Report (source : String) (cmd : SchemaMove) : Prop where
  compact : ClusterPrerequisites.Projection source
  required : ∀ {state} (cert : Certificate state cmd),
    resolve cert.before cmd.target = .ok cert.target ∧ Destination cert.before cmd cert.destination ∧
    cert.after = relocate cert.before cert.destination cert.moved

def inspect? (source : String) (cmd : SchemaMove) : Option (PLift (Report source cmd)) := do
  let ⟨compact⟩ ← projection? source
  return ⟨⟨compact,fun cert => ⟨cert.resolved,destination_required cert,cert.transition⟩⟩⟩

def Report.json (_r : Report source cmd) : Json :=
  let target := match cmd.target with
    | .catalog ref => ObjectPrerequisites.reference ref
    | .typePath domain path => Json.mkObj [
        ("catalog","pg_type"),("domain",toJson domain),("path",toJson path)]
  Json.mkObj [
    ("kind",toJson "schema-move-prerequisites"),("stage",toJson "catalog-check"),
    ("target",target),("destination",toJson cmd.destination),
    ("conditions",toJson [
      "Resolve the source address and verify CREATE on the destination namespace in a stable catalog.",
      "Check collisions, dependent objects, stored namespace locations and normal dependencies."]),
    ("obligations",toJson [obligation "schemaMoveState" "SchemaMoveContract.State"]),
    ("status",toJson "unsupported"),("resolution",toJson "registration")]

end SQLean.SchemaMoveContract.Prerequisites
