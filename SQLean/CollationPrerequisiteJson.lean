import SQLean.CollationPrerequisites
import SQLean.ClusterPrerequisiteJson

namespace SQLean.CollationDefinitionContract.Prerequisites
open Advanced ClusterPrerequisites
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 with stable namespace privileges, encoding and locale provider observations.",
  "Schema resolution can fail before option checks. A conflicting option list leaves the first SQLSTATE open."]

structure Report (source : String) (cmd : CreateCollation) where
  compact : ClusterPrerequisites.Projection source
  failed : Bool
  inspected : conflict cmd = failed

def inspect? (source : String) (cmd : CreateCollation) : Option (Report source cmd) := do
  let ⟨compact⟩ ← projection? source
  return ⟨compact,conflict cmd,rfl⟩

theorem Report.required (_r : Report source cmd) (cert : Certificate state cmd) :
    Required cert.before cmd := Prerequisites.required cert

theorem Report.excludes (r : Report source cmd) (bad : r.failed = true) (cert : Certificate state cmd) : False :=
  Prerequisites.excludes (r.inspected.trans bad) cert

def Report.json (r : Report source cmd) : Json :=
  let fields := match cmd.source with | .options os => os.map (fun (o : DefinitionOption) => o.name) | _ => []
  let fromPath := match cmd.source with | .copy names => toJson names | _ => Json.null
  Json.mkObj [
    ("kind",toJson "collation-definition-prerequisites"),("stage",toJson "catalog-check"),
    ("target",toJson cmd.name),("guarded",toJson cmd.ifNotExists),("source",fromPath),
    ("optionNames",toJson fields),("conditions",toJson conditions),
    ("obligations",toJson [obligation "collationDefinitionState" "CollationDefinitionContract.State"]),
    ("status",toJson (if r.failed then "invalid" else "unsupported")),
    ("resolution",toJson (if r.failed then "declaration-refutation" else "registration"))]

end SQLean.CollationDefinitionContract.Prerequisites

namespace SQLean.CollationVersionContract.Prerequisites
open Advanced ClusterPrerequisites
open Lean (Json toJson)

structure Report (source : String) (ref : ConstraintRef) : Prop where
  compact : ClusterPrerequisites.Projection source
  required : ∀ {state} (cert : Certificate state ref), Required cert.before ref cert.after

def inspect? (source : String) (ref : ConstraintRef) : Option (PLift (Report source ref)) := do
  let ⟨compact⟩ ← projection? source
  return ⟨⟨compact,fun cert => Prerequisites.required cert⟩⟩

def Report.json (_r : Report source ref) : Json :=
  Json.mkObj [
    ("kind",toJson "collation-version-prerequisites"),("stage",toJson "catalog-check"),
    ("target",toJson (ref.database.toList ++ ref.schema.toList ++ [ref.name])),
    ("conditions",toJson [
      "Resolve an owned collation for the database encoding with a stable actual provider version.",
      "An ordinary refresh preserves whether the collation has a version."]),
    ("obligations",toJson [obligation "collationVersionState" "CollationVersionContract.State"]),
    ("status",toJson "unsupported"),("resolution",toJson "registration")]

end SQLean.CollationVersionContract.Prerequisites
