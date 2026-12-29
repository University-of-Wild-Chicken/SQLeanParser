import SQLean.InitialCatalog.SystemProtection
import SQLean.QueryMaterialization.Spec
import SQLean.MaintenanceContract.IndexSpec

/-!
Planning a query and executing its table destination have different
premises. For a CREATE TABLE AS input, report the first failed source
transformation before considering destination properties.
-/
namespace SQLean.InitialCatalog.ControlQueries
open Advanced
open Lean (toJson Json)

def relevant : Advanced.Statement → Bool
  | .explainCommand _ (.queryInto _) | .materialization _ | .indexMaintenance _ | .createIndex _ => true
  | _ => false

def profileName := "sqlean-pg16-control-query-utility-v0.1"

inductive Stage where
  | plan | heapFlag | onCommit | relation | illegalDefault | column | duplicateCTE | aliasCount
  | indexOption | systemCatalog
  deriving BEq

def Stage.code : Stage → Option String
  | .plan => none
  | .heapFlag => some "22023"
  | .onCommit => some "42P16"
  | .relation => some "42P01"
  | .illegalDefault | .indexOption => some "42601"
  | .column => some "42703"
  | .duplicateCTE => some "42712"
  | .aliasCount => some "42P10"
  | .systemCatalog => some "42501"

def Stage.label : Stage → String
  | .plan => "plan-only"
  | .heapFlag => "heap-option"
  | .onCommit => "on-commit"
  | .relation => "source-relation"
  | .illegalDefault => "where-default"
  | .column => "target-column"
  | .duplicateCTE => "duplicate-cte"
  | .aliasCount => "cte-alias-count"
  | .indexOption => "reindex-option"
  | .systemCatalog => "system-catalog"

theorem plan_only (s : Stage) : s.code = none ↔ s = .plan := by
  cases s <;> simp [Stage.code]

private def emptySelect : Advanced.Query := {body := .select {items := []}}

private def explain (opts : List ExplainOption) (c : QueryInto) : Option Stage := do
  let d := c.destination
  guard (!c.materialized && c.withData && c.query == emptySelect && c.innerInto.isNone &&
    d.target.database.isNone && d.target.schema.all (· == "public") && TableNamespace.idOK d.target.name &&
    d.persistence == .permanent && d.aliases.isEmpty && d.accessMethod.isNone &&
    d.tablespace.isNone && !d.withoutOids && (d.storage.isEmpty || d.onCommit.isNone && d.storage.length == 1))
  let issue ← QueryMaterialization.obstruction d
  if opts.isEmpty then return .plan
  guard (opts == [.setting "analyze" .omitted])
  match issue with
  | .onCommit => return .onCommit
  | .heapFlag => return .heapFlag

private def source (q : Advanced.Query) : Option Stage := do
  if !q.ctes.isEmpty then
    guard (!q.recursive && q.ctes.all (fun cte =>
      TableNamespace.idOK cte.name && cte.query == emptySelect && cte.options == {}))
    if !(q.ctes.map (·.name)).Nodup then return .duplicateCTE
    guard (q.ctes.any (fun cte => !cte.columns.isEmpty && cte.columns.all TableNamespace.idOK))
    return .aliasCount
  match q.body with
  | .select ⟨[.all none none],some (.table "pg_class" none [] (some "pg_catalog")),
              some .setToDefault,[],none,false,[]⟩ => return .illegalDefault
  | .select ⟨[.expression (.column none name none) none],none,none,[.setToDefault],none,false,[]⟩ =>
    guard (TableNamespace.idOK name)
    return .column
  | .set .union true left right =>
    let .select ⟨[.expression (.literal (.int n)) _],none,none,[],none,false,[]⟩ := left.body | none
    let .select ⟨_,some (.table table none [] none),_,_,_,_,_⟩ := right.body | none
    guard (n ≤ 2147483647 && left == {body := left.body : Advanced.Query} && right.ctes.isEmpty &&
      TableNamespace.idOK table && !relationNames.contains table)
    return .relation
  | _ => none

/-- REINDEX collects its options before looking up the named tablespace or
target. A single table-space name is safe to cross when inspecting a later
syntax error, even if the name will fail at lookup. -/
private def indexError (opts : List MaintenanceOption) : Bool :=
  let remaining := match opts with
    | ⟨"tablespace",.text space⟩ :: tail => if TableNamespace.idOK space then tail else opts
    | _ => opts
  MaintenanceContract.Indexes.flags false remaining matches .error .syntax

private def derive (reason : String) (stmt : Advanced.Statement) : Option Stage := do
  match reason,stmt with
  | "query_materialization.coverage",.explainCommand opts (.queryInto c) => explain opts c
  | "materialization.catalog",.materialization (.create false false ns n [] q true) =>
    guard (ns.all (· == "public") && TableNamespace.idOK n)
    source q
  | "index_maintenance.state",.indexMaintenance (.reindex opts _) =>
    guard (indexError opts)
    return .indexOption
  | "index_environment",.createIndex _ =>
    let _ ← CreateTable.protectedCatalog? (tableNamespace false) Administration.heaps stmt
    return .systemCatalog
  | _,_ => none

structure Certificate (reason : String) (stmt : Advanced.Statement) where
  stage : Stage
  verified : derive reason stmt = some stage

def check? (reason : String) (stmt : Advanced.Statement) : Option (Certificate reason stmt) := do
  let ⟨s,h⟩ ← (derive reason stmt).attach
  return ⟨s,h⟩

def Certificate.json {r stmt} (c : Certificate r stmt) : Json :=
  Json.mkObj [("rule",toJson c.stage.label),("sqlstate",toJson c.stage.code)]

def conditions :=
  ["PostgreSQL 16.15 bootstrap catalog and empty public schema with the default search path. System table modifications are disabled. Standalone invocation outside a transaction block.",
   "Ordinary EXPLAIN plans without constructing table storage. EXPLAIN ANALYZE executes the destination."]

end SQLean.InitialCatalog.ControlQueries
