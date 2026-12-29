import SQLean.TablespaceContract.Prerequisites
import SQLean.ClusterPrerequisiteJson

namespace SQLean.TablespaceContract.Prerequisites
open Advanced ClusterPrerequisites
open Lean (Json toJson)

def Defect.code : Defect → String
  | .sameName => "tablespace.same_name"
  | .relative => "tablespace.relative_location"
  | .fields => "tablespace.option_shape"

def Defect.message : Defect → String
  | .sameName => "A tablespace rename needs a new name."
  | .relative => "A tablespace location must be an absolute POSIX path."
  | .fields => "These options cannot be set or reset under either supported I/O concurrency limit."

def conditions := [
  "PostgreSQL 16.15 on POSIX with stock tablespace options, I/O concurrency limits of 0 or 1000 and no interfering DDL or event triggers.",
  "The actor, object or owner may fail to resolve before these checks. A structural rejection leaves the first SQLSTATE open."]

structure Report (source : String) (cmd : TablespaceDDL) where
  compact : ClusterPrerequisites.Projection source
  result : Option Defect
  inspected : defect cmd = result

def inspect? (source : String) (cmd : TablespaceDDL) : Option (Report source cmd) := do
  let ⟨compact⟩ ← projection? source
  return ⟨compact,defect cmd,rfl⟩

theorem Report.excludes (r : Report source cmd) (bad : r.result = some why)
    (cert : Certificate sc rc state cmd) : False :=
  Prerequisites.excludes (r.inspected.trans bad) cert

theorem Report.required (_r : Report source cmd) (cert : Certificate sc rc state cmd) :
    Required cert.before cert.ctx cert.actor cmd cert.after :=
  Prerequisites.required cert

private def action : TablespaceEdit → String
  | .create .. => "create"
  | .options reset _ => if reset then "reset" else "set"
  | .rename _ => "rename"
  | .owner _ => "owner"
  | .drop _ => "drop"

private def owner : TablespaceEdit → Option SchemaRole
  | .create who _ _ => some (who.getD .currentUser)
  | .owner r => some r
  | _ => none

def Report.json (r : Report source cmd) : Json :=
  let failed := r.result.isSome
  let fields := match cmd.edit with
    | .create _ _ os | .options _ os => os.map fun (o : TablespaceOption) => o.optionNamespace.toList ++ [o.name]
    | _ => []
  Json.mkObj [
    ("kind",toJson "tablespace-prerequisites"),("stage",toJson "catalog-check"),
    ("target",toJson cmd.name),("operation",toJson (action cmd.edit)),
    ("guarded",toJson (cmd.edit matches .drop true)),("optionNames",toJson fields),
    ("owner",toJson ((owner cmd.edit).map role)),
    ("location",match cmd.edit with | .create _ loc _ => toJson loc | _ => Json.null),
    ("renameTarget",match cmd.edit with | .rename fresh => toJson fresh | _ => Json.null),
    ("conditions",toJson conditions),
    ("obligations",toJson (roles ++ [obligation "tablespaceState" "TablespaceContract.State"])),
    ("status",toJson (if failed then "invalid" else "unsupported")),
    ("resolution",toJson (if failed then "declaration-refutation" else "registration"))]

end SQLean.TablespaceContract.Prerequisites
