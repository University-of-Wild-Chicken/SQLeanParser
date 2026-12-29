import SQLean.SequenceContract.Prerequisites
import SQLean.DefinitionPrerequisiteJson

namespace SQLean.SequenceContract.Prerequisites
open Advanced
open Lean (Json toJson)

def Defect.code : Defect → String
  | .repeated => "sequence.repeated_option"
  | .literal => "sequence.literal"
  | .identity => "sequence.identity_option"
  | .owner => "sequence.owned_column"
  | .selfOwnership => "sequence.self_ownership"
  | .increment => "sequence.increment"
  | .cache => "sequence.cache"
  | .sequenceType => "sequence.integer_type"

def Defect.message : Defect → String
  | .repeated => "A sequence option is specified more than once."
  | .literal => "A sequence parameter requires a bigint literal."
  | .identity => "The option is unavailable on a standalone sequence."
  | .owner => "OWNED BY requires a table column or NONE."
  | .selfOwnership => "An existing sequence cannot own itself."
  | .increment => "The increment must be a nonzero bigint."
  | .cache => "The cache size must be a positive bigint."
  | .sequenceType => "A sequence requires smallint, integer or bigint. The first error depends on type and target lookup."

def conditions := [
  "Standalone PostgreSQL 16.15 sequences with stock pg_catalog identities, a stable search path and no concurrent changes or event triggers.",
  "Namespace, privilege or target checks can fail before parameter validation. A structural rejection does not identify the first SQLSTATE."]

structure Report (source : String) (cmd : SequenceDDL) where
  input : DefinitionPrerequisites.Input
  decoded : DefinitionPrerequisites.decode source = some input
  consistent : input.coherent = true
  compact : input.data = .unspecified
  result : Option Defect
  inspected : defect cmd = result

def inspect? (source : String) (cmd : SequenceDDL) : Option (Report source cmd) := do
  match decoded : DefinitionPrerequisites.decode source with
  | none => none
  | some input =>
    match compact : input.data with
    | .unspecified =>
      if consistent : input.coherent then return ⟨input,decoded,consistent,compact,defect cmd,rfl⟩
      none
    | _ => none

theorem Report.excludes (r : Report source cmd) (bad : r.result = some problem)
    (cert : Certificate tables schemas roles types sequences cmd grants) : False :=
  Prerequisites.excludes (r.inspected.trans bad) cert

private def obligation (field type : String) :=
  Json.mkObj [("field",toJson field),("type",toJson type)]

def Report.json (r : Report source cmd) : Json :=
  let failed := r.result.isSome
  let lookup := if cmd.create then
    if cmd.persistence == .temporary then "temporary-namespace" else "creation-namespace"
    else "visible-sequence"
  let skip := if cmd.create then "occupied" else "missing"
  let column := (ownedOption cmd.options).join.map fun ref =>
    ref.table.schema.toList ++ [ref.table.name,ref.column]
  Json.mkObj [
    ("kind",toJson "sequence-prerequisites"),("stage",toJson "catalog-check"),
    ("target",toJson (cmd.target.schema.toList ++ [cmd.target.name])),
    ("operation",toJson (if cmd.create then "create" else "alter")),
    ("lookup",toJson lookup),("guarded",toJson cmd.conditional),
    ("skipWhen",if cmd.conditional then toJson skip else Json.null),
    ("ownedColumn",toJson column),
    ("typeNames",toJson (cmd.options.filterMap fun | .asNamed ns => some ns | .asInterval _ => some ["pg_catalog","interval"] | _ => none)),
    ("conditions",toJson conditions),
    ("obligations",toJson [
      obligation "schemaState" "SchemaContract.Context",obligation "roleCatalog" "RoleContract.Catalog",
      obligation "typeCatalog" "NominalContract.Snapshot",obligation "sequenceState" "SequenceContract.Inventory"]),
    ("status",toJson (if failed then "invalid" else "unsupported")),
    ("resolution",toJson (if failed then "declaration-refutation" else "registration"))]

end SQLean.SequenceContract.Prerequisites
