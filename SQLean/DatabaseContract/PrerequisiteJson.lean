import SQLean.DatabaseContract.Prerequisites
import SQLean.ClusterPrerequisiteJson

namespace SQLean.DatabaseContract.Prerequisites
open Advanced ClusterPrerequisites
open Lean (Json toJson)

def Defect.code : Defect → String
  | .sameName => "database.same_name"
  | .globalDestination => "database.global_destination"
  | .mixedMove => "database.mixed_move"

def Defect.message : Defect → String
  | .sameName => "A database rename needs a new name."
  | .globalDestination => "pg_global cannot be a database's default tablespace."
  | .mixedMove => "A tablespace move cannot be combined with database attributes."

def conditions := [
  "PostgreSQL 16.15 standalone statement with stable roles, databases, tablespaces and activity. The built-in pg_global tablespace retains its stock name. No concurrent DDL or event triggers.",
  "Target, authority and layout checks can fail before or during the operation. Structural rejections do not select the first SQLSTATE."]

structure Report (source : String) (raw : DatabaseDDL) where
  compact : ClusterPrerequisites.Projection source
  cmd : DatabaseDDL
  decoded : decodeCommand raw = .ok cmd
  result : Option Defect
  inspected : defect cmd = result

def inspect? (source : String) (raw : DatabaseDDL) : Option (Report source raw) := do
  let ⟨compact⟩ ← projection? source
  match decoded : decodeCommand raw with
  | .error _ => none
  | .ok cmd => return ⟨compact,cmd,decoded,defect cmd,rfl⟩

theorem Report.excludes (r : Report source raw) (bad : r.result = some why)
    (cert : Certificate sc rc raw site) : False :=
  Prerequisites.excludes r.decoded (r.inspected.trans bad) cert

theorem Report.required (r : Report source raw) (cert : Certificate sc rc raw site) :
    Required cert.before cert.actor cert.settings cert.inventory site r.cmd cert.output :=
  Prerequisites.required r.decoded cert

private def action : DatabaseEdit → String
  | .create _ => "create"
  | .alter _ => "attributes"
  | .settings _ => "settings"
  | .refreshVersion => "refresh-version"
  | .move _ => "move"
  | .rename _ => "rename"
  | .owner _ => "owner"
  | .drop .. => "drop"

private def owner : DatabaseEdit → Option SchemaRole
  | .create os => some ((os.findSome? fun | .owner r => some r | _ => none).getD .currentUser)
  | .owner r => some r
  | _ => none

def Report.json (r : Report source raw) : Json :=
  let edit := r.cmd.edit
  let failed := r.result.isSome
  let extra := if edit matches .move _ then [obligation "databaseMove" "DatabaseContract.MoveSite"] else []
  let inputs := roles ++ [obligation "roleCatalog.settings.databaseInfo" "DatabaseInventory"] ++ extra
  Json.mkObj [
    ("kind",toJson "database-prerequisites"),("stage",toJson "catalog-check"),
    ("target",toJson r.cmd.name),("operation",toJson (action edit)),
    ("guarded",toJson (edit matches .drop true _)),("force",toJson (edit matches .drop _ true)),
    ("owner",toJson ((owner edit).map role)),
    ("template",match edit with | .create os => toJson (templateName os) | _ => Json.null),
    ("destination",match edit with | .move space => toJson space | _ => Json.null),
    ("renameTarget",match edit with | .rename fresh => toJson fresh | _ => Json.null),
    ("conditions",toJson conditions),("obligations",toJson inputs),
    ("status",toJson (if failed then "invalid" else "unsupported")),
    ("resolution",toJson (if failed then "declaration-refutation" else "registration"))]

end SQLean.DatabaseContract.Prerequisites
