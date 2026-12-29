import SQLean.ObjectPrerequisites
import SQLean.SchemaElementContract.Spec

/-! Compact CREATE SCHEMA descriptors preserve the written authorization
and the stable family order of the children. A child shape can disallow
success even when the header determines an earlier SQLSTATE. -/
namespace SQLean.SchemaPrerequisites
open Advanced SchemaElementContract
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 with effective role and namespace inventories, database CREATE, SET ROLE and no event triggers or concurrent changes.",
  "A successful header installs a fresh namespace before the child commands. Earlier role, privilege or namespace errors may preempt a child diagnostic."]

structure Report (source : String) (header : CreateSchema) (es : List SchemaElement) where
  context : ObjectPrerequisites.Compact source
  issue : Option Defect
  inspected : defect? es = issue
  order : List SchemaElement
  ordered : scheduled es = order

def inspect? (source : String) (header : CreateSchema) (es : List SchemaElement) :
    Option (Report source header es) := do
  return ⟨← ObjectPrerequisites.compact? source,_,rfl,_,rfl⟩

theorem Report.excludes (r : Report source cmd es) (bad : r.issue = some problem) :
    ¬ Nonempty (Certificate p env scope cmd es layout) := by
  rintro ⟨cert⟩
  exact defect_excludes_certificate (r.inspected.trans bad) cert

private def element (kind : String) (name : Name) (schema : Option Name)
    (extra : List (String × Json) := []) :=
  Json.mkObj ([("kind",toJson kind),("name",toJson name),("schema",toJson schema)] ++ extra)

private def child : SchemaElement → Json
  | .sequence c => element "sequence" c.target.name c.target.schema
  | .table c =>
    let extra := match c.options.origin with
      | .ordinary => []
      | .typed t => [("type",toJson (t.schema.toList ++ [t.name]))]
      | .partition t _ => [("parent",toJson (t.schema.toList ++ [t.name]))]
    element "table" c.name c.schema extra
  | .index c => element "index" c.table c.schema
  | .indexDefinition c => element "index" c.target.name c.target.schema
  | .trigger c => element "trigger" c.relation.name c.relation.schema [("trigger",toJson c.name)]
  | .view c => element "view" c.name c.schema [("recursive",toJson c.recursive),("aliases",toJson c.aliases)]
  | .grant c =>
    let targets : List (List Name) := match c.targets with
      | .objects _ refs => refs.map (fun (r : ConstraintRef) => r.database.toList ++ r.schema.toList ++ [r.name])
      | .inSchemas _ ns => ns.map (fun n => [n])
    Json.mkObj [("kind",toJson "grant"),("targets",toJson targets)]
  | .extendedGrant _ => Json.mkObj [("kind",toJson "extendedGrant")]

private def obligation (field ty : String) :=
  Json.mkObj [("field",toJson field),("type",toJson ty)]

private def needs (es : List SchemaElement) : List Json :=
  let tables := es.any fun e => match e with
    | .table c => !(c.options.origin matches .ordinary)
    | _ => false
  let grants := es.any (fun e => e matches .grant _)
  [obligation "schemaState" "SchemaContract.Context"] ++
    (if tables then [obligation "tableNamespace" "TableNamespace.State",
      obligation "tableStorage" "DDLContract.TableStorage.State"] else []) ++
    (if grants then [obligation "privilegeState" "PrivilegeContract.State"] else [])

def Report.json (r : Report source cmd es) : Json :=
  let (name,role) := match cmd.target with
    | .named n role => (some n,role)
    | .authorization role => (none,some role)
  Json.mkObj [("kind",toJson "schema-prerequisites"),("stage",toJson "catalog-check"),
    ("status",toJson (if r.issue.isSome then "invalid" else "unsupported")),
    ("resolution",toJson (if r.issue.isSome then "schema-refutation" else "registration")),
    ("obligations",toJson (needs es)),("conditions",toJson conditions),
    ("name",toJson name),("authorization",toJson (role.map ObjectPrerequisites.recipient)),
    ("ifNotExists",toJson cmd.ifNotExists),("executionOrder",toJson (r.order.map child))]

end SQLean.SchemaPrerequisites
