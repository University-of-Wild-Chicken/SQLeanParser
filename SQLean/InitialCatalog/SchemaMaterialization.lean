import SQLean.InitialCatalog.SchemaChildren
import SQLean.InitialCatalog.StandaloneUtility
import SQLean.InitialCatalog.Transfer
import SQLean.InitialCatalog.MaterializationRegistration
import SQLean.InitialCatalog.DescribedTable
import SQLean.MaterializationContract.Json

/-!
Conditional creation with an explicit empty table list. The reported role,
namespace, catalog and session assumptions are additional hypotheses.
Inventories supplied for any of these dependencies retain priority.
-/
namespace SQLean.InitialCatalog.SchemaMaterialization
open Advanced
open Lean (Json toJson)

structure Report where
  issue : Option String
  json : Json
  conditions : List String
  unchanged : Bool

private def conditions : List String := roleConditions ++
  ["Empty public and session namespaces. Stock PostgreSQL 16.15 relations, types, signatures and casts, no extensions or prepared statements. No event triggers, concurrent DDL or changes to default privileges."]

private def result (kind : String) (fields : List (String × Json)) (assumes : List String)
    (unchanged := false) : Report :=
  ⟨none, Json.mkObj (("kind",toJson kind) :: ("sqlstate",toJson "00000") :: fields),
   conditions ++ assumes, unchanged⟩

private def reject (kind code : String) (assumes : List String := []) : Report :=
  ⟨some code, Json.mkObj [("kind",toJson kind),("sqlstate",toJson code)], conditions ++ assumes, true⟩

/-- In both the ordinary and physical projections, checking the scheduled
children entails that the owner was authorized and the namespace is new. -/
theorem installed {cmd : CreateSchema} {es : List SchemaElement}
    (c : SchemaElementContract.Certificate .basicV37 (some roleSchema)
      (some (tableNamespace false)) cmd es) :
    c.header.after =
      ⟨SchemaContract.schemaName cmd c.header.requestedOwner,c.header.requestedOwner⟩ ::
        roleSchema.namespaces := by
  have h := c.header.valid
  rw [c.created, ← Option.some.inj c.header.supplied] at h
  generalize c.header.after = after at h ⊢
  cases h
  rfl

private def objects {cmd : CreateSchema} {es : List SchemaElement}
    (c : SchemaElementContract.Certificate .basicV37 (some roleSchema)
      (some (tableNamespace false)) cmd es)
    (physical : List SchemaChildren.Relation := []) : Report :=
  let tables := c.after.tables.map fun t => (t.name,t.columns.map (·.name))
  let views := c.after.views.views.map fun v => (v.name,v.columns.map (·.name))
  let indexes := (c.after.indexes.map (·.name) ++ c.after.writtenIndexes.map (·.name)).eraseDups
  result "schema" [
    ("name",toJson (SchemaContract.schemaName cmd c.header.requestedOwner)),
    ("owner",toJson c.header.requestedOwner),("tables",toJson tables),
    ("views",toJson views),("indexes",toJson indexes),
    ("sequences",toJson (c.after.sequences.map (·.1))),
    ("registration",toJson physical)] SchemaChildren.conditions

/-- A well-formed header installs the schema before resolving any local
dependencies. If ordinary local checking is insufficient, the physical
projection checks the original keys, references and partition bounds. -/
def children? (source : String) (cmd : CreateSchema) (es : List SchemaElement) :
    Option Report := do
  guard (StandaloneUtility.accepts source)
  match SchemaElementContract.check .basicV37 (some roleSchema)
      (some (tableNamespace false)) cmd es 1024 with
  | .ok c => return objects c
  | .error (.invalid d) =>
    match d.code with
    | "schema.role" | "schema.authorization" => return reject "schema-header" "42704"
    | "schema.reserved" => return reject "schema-header" "42939"
    | "schema.duplicate" => return reject "schema-header" "42P06"
    | "postgresql.42P15" => return reject "schema-namespace" "42P15"
    | "postgresql.42P16" => return reject "schema-child" "42P16"
    | _ => pure ()
  | .error (.unsupported _) => pure ()
  | .error (.inconclusive _) => return ← none
  if let some miss := SchemaChildren.refute? cmd es then
    return reject "schema-child" miss.code SchemaChildren.conditions
  let c ← SchemaChildren.check cmd es
  return objects c.checked c.physical.tables

private def placed (state : MaterializationContract.State)
    (placement : PreparedMaterialization.Placement) : Report :=
  result "storage" [("state",MaterializationContract.encode state),
    ("placement",toJson placement)] Transfer.conditions

/-- Planning is distinct from execution. In particular, EXPLAIN without
ANALYZE must never be presented as registering a destination table. -/
private def explain? (opts : List ExplainOption) (child : ExplainChild) : Option Report := do
  let ⟨_,c⟩ ← Transfer.explainProjection? opts child
  let state := c.after.map MaterializationContract.encode
  return result "explain" [("state",toJson state),("placement",toJson c.placement?)]
    (Transfer.conditions ++ ["Plan shape and instrumentation are external. Only EXPLAIN ANALYZE performs the creation."])
    c.after.isNone

/-- EXECUTE requires its named prepared statement, even with IF NOT EXISTS
on an unoccupied target. Query transformation precedes storage selection.
A descriptor-only certificate never advertises a population successor. -/
def destination? (source : String) (stmt : Advanced.Statement) : Option Report := do
  guard (StandaloneUtility.accepts source)
  match stmt with
  | .executeInto _ =>
    let some (.rejected code _ _) := analyze stmt | none
    return reject "prepared" code
  | .explainCommand opts child => return ← explain? opts child
  | .queryInto _ | .selectInto .. => pure ()
  | _ => return ← none
  if let some c := QueryChild.refute? stmt then return reject "query" c.error.code
  if let some c := Transfer.decide? stmt then
    match c.result with
    | .ok (state,placement) => return placed state placement
    | .error d =>
      guard (d.code.startsWith "postgresql.")
      return reject "storage" (d.code.dropPrefix "postgresql.").toString Transfer.conditions
  if let some c := MaterializationRegistration.check stmt then
    return result "descriptor" [("relation",toJson c.registration)] MaterializationRegistration.conditions
  let c ← DescribedTable.check stmt
  guard (c.val.temporary && c.val.columns.any (fun col => col.2 == "regclass"))
  return result "source" [("descriptor",toJson c.val)] DescribedTable.conditions

end SQLean.InitialCatalog.SchemaMaterialization
