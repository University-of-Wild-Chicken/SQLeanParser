import SQLean.ExtensionContract.Prerequisites
import SQLean.ClusterPrerequisiteJson

namespace SQLean.ExtensionContract.Prerequisites
open Advanced ClusterPrerequisites
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 with stable installed extensions, packages, script contents, roles and membership dependencies.",
  "An installed extension can skip a guarded create. The first error depends on lookup and authorization order."]

structure Report (source : String) (cmd : ExtensionDDL) where
  compact : ClusterPrerequisites.Projection source
  failed : Bool
  inspected : conflict cmd = failed

def inspect? (source : String) (cmd : ExtensionDDL) : Option (Report source cmd) := do
  let ⟨compact⟩ ← projection? source
  return ⟨compact,conflict cmd,rfl⟩

theorem Report.excludes (r : Report source cmd) (bad : r.failed = true) (cert : Certificate s cmd) : False :=
  Prerequisites.excludes (r.inspected.trans bad) cert

theorem Report.required (_r : Report source cmd) (cert : Certificate s cmd) : Required s cmd cert.after :=
  Prerequisites.required cert

def Report.json (r : Report source cmd) : Json :=
  let operation := match cmd.edit with
    | .create .. => "create"
    | .update _ => "update"
    | .member add .. => if add then "add" else "drop"
  let opts := match cmd.edit with | .create _ os => os | _ => []
  let vs := match cmd.edit with | .update names => names | _ => versions opts
  let target := match cmd.edit with
    | .member _ k ref => Json.mkObj [("kind",toJson k.sql),
        ("path",toJson (ref.database.toList ++ ref.schema.toList ++ [ref.name]))]
    | _ => Json.null
  Json.mkObj [
    ("kind",toJson "extension-prerequisites"),("stage",toJson "catalog-check"),
    ("operation",toJson operation),("name",toJson cmd.name),("target",target),
    ("guarded",toJson (cmd.edit matches .create true _)),("schemas",toJson (schemas opts)),
    ("versions",toJson vs),("cascadeCount",toJson (opts.count .cascade)),
    ("conditions",toJson conditions),
    ("obligations",toJson [obligation "extensionState" "ExtensionContract.State"]),
    ("status",toJson (if r.failed then "invalid" else "unsupported")),
    ("resolution",toJson (if r.failed then "declaration-refutation" else "registration"))]

end SQLean.ExtensionContract.Prerequisites
