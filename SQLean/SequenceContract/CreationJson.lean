import SQLean.SequenceContract.Creation
import SQLean.SequenceContract.Json
import SQLean.SequenceContract.PrerequisiteJson
import SQLean.IndexContract.Lookup

namespace SQLean.SequenceContract.Creation
open Advanced
open Lean (Json toJson)

/-- Only an explicit empty table list selects the symbolic profile.
Never replace an incomplete or conflicting concrete inventory with it. -/
structure Checked (source : String) (cmd : SequenceDDL) where
  compact : IndexContract.Lookup.compact source = true
  empty : decodeCatalogJson source = .ok []
  plan : Plan cmd

def check? (source : String) (cmd : SequenceDDL) : Option (Checked source cmd) := do
  if compact : IndexContract.Lookup.compact source then
    match empty : decodeCatalogJson source with
    | .ok [] => return ⟨compact, empty, ← inspect? cmd⟩
    | _ => none
  else none

def conditions := [
  "PostgreSQL 16.15 standalone CREATE SEQUENCE in a writable session, stock integer types, stable bindings, no event triggers, extension scripts or concurrent DDL.",
  "Resolve the creation schema or this backend's temporary namespace. Require CREATE on the destination or database TEMP permission before skipping a guarded collision.",
  "A fresh sequence requires a vacant relation and type name, stable visibility and applicable default privileges. Its owner is the current user. The plan describes the first value before any nextval call.",
  "No concrete skip, ACL or catalog successor is asserted without the supplied inventories."]

def Checked.json {source cmd} (_ : Checked source cmd) (base : Prerequisites.Report source cmd) : Json :=
  let temp := storage cmd == .temporary
  let effect := Json.mkObj [
    ("kind",toJson "createSequence"),("persistence",toJson (storage cmd)),
    ("owner",toJson "current-user"),("ownedBy",Json.null),("identity",toJson false),
    ("params",toJson (parameters none cmd.options)),
    ("permission",toJson (if temp then "database-temp" else "schema-create")),
    ("denied",toJson "42501"),("occupied",toJson (if cmd.conditional then "skip" else "42P07"))]
  let fields := [
    ("status",toJson "valid"),("resolution",toJson "conditional-creation"),
    ("lookup",toJson (if temp then "temporary-namespace" else "creation-namespace")),
    ("action",effect),("conditions",toJson conditions)]
  fields.foldl (fun j p => j.setObjVal! p.1 p.2) base.json

end SQLean.SequenceContract.Creation
