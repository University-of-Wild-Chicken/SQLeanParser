import SQLean.CommentContract.Prerequisites
import SQLean.CommentContract.Json
import SQLean.ClusterPrerequisiteJson

namespace SQLean.CommentContract.Prerequisites
open Advanced ClusterPrerequisites
open Lean (Json toJson)

structure Report (source : String) (cmd : CommentOn) where
  compact : ClusterPrerequisites.Projection source
  ref : Ref
  parsed : split cmd = some ref

def inspect? (source : String) (cmd : CommentOn) : Option (Report source cmd) := do
  let ⟨compact⟩ ← projection? source
  match h : split cmd with
  | some r => return ⟨compact,r,h⟩
  | none => none

theorem Report.required (r : Report source cmd) (cert : Certificate schema roleCatalog state cmd) :
    Required cert.before cert.ctx cert.actor cmd r.ref cert.address cert.after :=
  Prerequisites.required r.parsed cert

def Report.json (r : Report source cmd) : Json :=
  let cl := classOf cmd.kind
  let store := if classShared cl then "pg_shdescription" else "pg_description"
  Json.mkObj [
    ("kind",toJson "comment-prerequisites"),("stage",toJson "catalog-check"),
    ("objectKind",toJson cmd.kind.sql),("catalog",toJson cl),("store",toJson store),
    ("database",toJson r.ref.database),("schema",toJson r.ref.schema),("name",toJson r.ref.name),
    ("column",toJson r.ref.column),("remove",toJson (cmd.text.all String.isEmpty)),
    ("warnIfAbsent",toJson (cmd.kind == .database)),
    ("conditions",toJson [
      "Resolve a complete name inventory with the effective search path, schema access and physical column numbers.",
      "A missing database yields a warning. Writes require authority over the resolved object."]),
    ("obligations",toJson (roles ++ [obligation "commentState" "CommentContract.State"])),
    ("status",toJson "unsupported"),("resolution",toJson "registration")]

end SQLean.CommentContract.Prerequisites
