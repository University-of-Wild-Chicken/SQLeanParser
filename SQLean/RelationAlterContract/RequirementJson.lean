import SQLean.RelationAlterContract.Prerequisites
import SQLean.DefinitionPrerequisiteJson

namespace SQLean.RelationAlterContract.Prerequisites
open Advanced
open Lean (Json toJson)

def Defect.code : Defect → String
  | .selfReference => "relation_alter.same_object"
  | .incompatibleKinds => "relation_alter.target_kind"
  | .expression => "relation_alter.expression"
  | .collation => "relation_alter.collation"
  | .storage => "relation_alter.storage"
  | .options => "relation_alter.option"
  | .identity => "relation_alter.identity"

def Defect.message : Defect → String
  | .selfReference => "The alteration requires distinct objects at the same relation name."
  | .incompatibleKinds => "A foreign table cannot be made logged."
  | .expression => "This expression cannot be used in the indicated CHECK or type conversion."
  | .collation => "The integer target type does not accept a collation."
  | .storage => "The requested storage or compression mode is unavailable on an integer column."
  | .options => "The named option cannot be set on this PostgreSQL 16 target."
  | .identity => "The identity sequence alteration has an invalid option or argument."

def conditions := [
  "PostgreSQL 16.15 with stock relation options, access methods and scalar casts, stable lookup and no intervening DDL or hooks.",
  "Object lookup, privileges and dependencies may fail first. A prerequisite failure does not select the first SQLSTATE."]

structure Report (source : String) (cmd : RelationAlteration) where
  input : DefinitionPrerequisites.Input
  decoded : DefinitionPrerequisites.decode source = some input
  consistent : input.coherent = true
  compact : input.data = .unspecified
  result : Option Defect
  inspected : defect cmd = result

def inspect? (source : String) (cmd : RelationAlteration) : Option (Report source cmd) := do
  match decoded : DefinitionPrerequisites.decode source with
  | none => none
  | some input =>
    match compact : input.data with
    | .unspecified =>
      if consistent : input.coherent then return ⟨input,decoded,consistent,compact,defect cmd,rfl⟩
      none
    | _ => none

theorem Report.excludes (r : Report source cmd) (bad : r.result = some issue) :
    ¬ Nonempty (Certificate s cmd) :=
  excludesCertificate (r.inspected.trans bad)

private def kindName : RelationCommandKind → String
  | .table => "table" | .index => "index" | .materializedView => "materialized-view"
  | .sequence => "sequence" | .view => "view" | .foreignTable => "foreign-table"

private def actionName : RelationAlterStep → String
  | .logged enabled | .setting (.logged enabled) => if enabled then "set-logged" else "set-unlogged"
  | .cluster .. => "cluster"
  | .inherit add _ => if add then "inherit" else "no-inherit"
  | .ofType ty => if ty.isSome then "of" else "not-of"
  | .column .. => "add-column"
  | .changeType .. | .legacy (.setType ..) => "change-type"
  | .dropExpression .. => "drop-expression"
  | .addIdentity .. => "add-identity"
  | .changeIdentity .. => "change-identity"
  | .dropIdentity .. => "drop-identity"
  | .statistics .. | .setting (.statistics ..) => "set-statistics"
  | .setting (.storage ..) => "set-storage"
  | .setting (.compression ..) => "set-compression"
  | .setting (.rowSecurity ..) => "row-security"
  | .setting (.replicaIdentity ..) => "replica-identity"
  | .setting (.withoutOids) => "without-oids"
  | .setting (.trigger ..) => "trigger"
  | .setting (.rule ..) => "rule"
  | .reloptions _ reset _ => if reset then "reset-options" else "set-options"
  | .foreignOptions .. => "foreign-options"
  | .constraint .. => "add-constraint"
  | .alterConstraint .. => "alter-constraint"
  | .validateConstraint .. => "validate-constraint"
  | .dropConstraint .. => "drop-constraint"
  | .attach .. => "attach"
  | .detach .. => "detach"
  | .owner .. => "owner"
  | .accessMethod .. => "access-method"
  | .tablespace .. => "tablespace"
  | .legacy (.addColumn ..) => "add-column"
  | .legacy (.dropColumn ..) => "drop-column"
  | .legacy (.renameColumn ..) => "rename-column"
  | .legacy (.renameTable ..) => "rename-table"
  | .legacy (.setNotNull ..) => "set-not-null"
  | .legacy (.dropNotNull ..) => "drop-not-null"
  | .legacy (.setDefault ..) => "set-default"
  | .legacy (.dropDefault ..) => "drop-default"

private def targetFields : RelationAlterTarget → List (String × Json)
  | .relation guarded scope name steps =>
    [("target",toJson name.path),("guarded",toJson guarded),("only",toJson (scope == .only)),
     ("actions",toJson (steps.map actionName))]
  | .allInTablespace src owners dest nowait =>
    [("sourceTablespace",toJson src),("destinationTablespace",toJson dest),
     ("ownerCount",toJson owners.length),("nowait",toJson nowait),("actions",toJson ["move-all"])]

def Report.json (r : Report source cmd) : Json :=
  let failed := r.result.isSome
  Json.mkObj <| [
    ("kind",toJson "relation-alter-prerequisites"),("stage",toJson "catalog-check"),
    ("relationKind",toJson (kindName cmd.kind)),("conditions",toJson conditions),
    ("obligations",toJson [Json.mkObj [("field",toJson "relationAlterState"),("type",toJson "RelationAlterContract.State")]]),
    ("status",toJson (if failed then "invalid" else "unsupported")),
    ("resolution",toJson (if failed then "action-refutation" else "registration"))] ++ targetFields cmd.target

end SQLean.RelationAlterContract.Prerequisites
