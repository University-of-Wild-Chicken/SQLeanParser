import SQLean.InitialCatalog.DescribedLiterals
import SQLean.InitialCatalog.Query
import SQLean.RenderContract.Admissibility
import SQLean.PgCatalogContract.Spec
import Lean.Data.Json

/-! Parse/Describe for CREATE TABLE AS over closed casts or catalog functions. In particular,
describing pg_logical_slot_get_changes is independent of the existence, output
plugin, state or contents of any replication slot. This profile does not
execute the statement or infer a post-execution table or slot state. -/
namespace SQLean.InitialCatalog.DescribedTable
open Advanced SelectContract

def profileName := "sqlean-pg16-initial-described-table-v0.1"

def conditions := ["UTF8, ISO dates, PostgreSQL interval style, the C monetary locale and stock information_schema domains. For zone-free timestamptz bounds, each civil offset must be less than 24 hours in magnitude.",
  "Fresh public and temporary namespaces with bootstrap access to the stock PostgreSQL 16.15 catalog and range functions. Only parse analysis and the source row descriptor are covered. Table creation, storage, permissions at execution, row production, replication slots and their state are external."]

structure Source where
  name : Name
  temporary : Bool
  columns : List (Name × String)
  attributes : Option (List DescribedLiterals.Attribute)
  deriving Lean.ToJson

private def slotChanges (s : Advanced.Select) : Option (List (Name × String)) := do
  let some (.rangeFunction (.call path (.literal (.text slot) :: .null :: .null :: opts))
      alias [] _ false) := s.source | none
  guard (s.whereClause.isNone && alias.all TableNamespace.idOK &&
    builtinName path == some "pg_logical_slot_get_changes" && TableNamespace.idOK slot &&
    !opts.isEmpty && opts.length ≤ 96 && opts.length % 2 == 0 &&
    opts.all (· matches .literal (.text _)))
  s.items.mapM fun item => do
    let .expression (.column none n none) label := item | none
    let ty ← match n with
      | "lsn" => some "pg_lsn"
      | "xid" => some "xid"
      | "data" => some "text"
      | _ => none
    return (label.getD n,ty)

private def settings (s : Advanced.Select) : Option (List (Name × String)) := do
  let some (.join .cross (.rangeFunction (.call showAll []) (some r) [] _ false)
      (.rangeFunction (.call flags [.column (some ref) "name" none]) (some f) [] _ false) sep) :=
    s.source | none
  guard (sep matches .none | .comma)
  guard (s.whereClause.isNone && builtinName showAll == some "pg_show_all_settings" &&
    builtinName flags == some "pg_settings_get_flags" && ref == r && r != f &&
    [r,f].all TableNamespace.idOK &&
    !["name","setting","unit","category","short_desc","extra_desc","context","vartype","source",
      "min_val","max_val","enumvals","boot_val","reset_val","sourcefile","sourceline","pending_restart"].contains f)
  s.items.mapM fun item => do
    match item with
    | .expression (.column none n none) label =>
      guard (n == "name" || n == "category")
      return (label.getD n,"text")
    | .expression (.quantifiedComparison .eq .any (.literal (.text _))
          (.column none col none)) (some label) =>
      guard (col == f)
      return (label,"boolean")
    | _ => none

private def internalChar : Advanced.Expr → Bool
  | .literal (.text s) => s.utf8ByteSize == 1
  | _ => false

private def filenodes (s : Advanced.Select) : Option (List (Name × String)) := do
  let some (.join .cross (.table "pg_class" none [] ns)
      (.rangeFunction (.call fn [.column none "reltablespace" none,
        .call get [.column none "oid" none]]) (some alias) [] _ false) sep) := s.source | none
  guard (sep matches .none | .comma)
  guard (ns.all (· == "pg_catalog") && builtinName fn == some "pg_filenode_relation" &&
    builtinName get == some "pg_relation_filenode" && TableNamespace.idOK alias && alias != "pg_class" &&
    !PgCatalogContract.Relation.pgClass.fields.any (·.name == alias) &&
    !["ctid","xmin","xmax","cmin","cmax","tableoid"].contains alias)
  let some (.binary .and (.binary .and (.inList (.column none "relkind" none) kinds)
      (.binary .ne (.column none "relpersistence" none) persistence))
      (.distinctFrom (.column none mapped none) (.column none "oid" none) false)) := s.whereClause | none
  guard (mapped == alias && !kinds.isEmpty && kinds.all internalChar && internalChar persistence)
  s.items.mapM fun item => do
    let .expression (.column none n none) label := item | none
    let ty ← match n with
      | "oid" | "reltablespace" | "relfilenode" => some "oid"
      | "relname" => some "name"
      | _ => if n == alias then some "regclass" else none
    return (label.getD n,ty)

private def describe (stmt : Advanced.Statement) : Option Source := do
  let (name,temporary,q) ← match stmt with
    | .materialization (.create false false none n [] q true) => pure (n,false,q)
    | .queryInto c => do
      let d := c.destination
      guard (c.withData && !c.materialized && c.innerInto.isNone && d.persistence == .temporary &&
        d.target.database.isNone && d.target.schema.isNone && d.aliases.isEmpty && !d.guarded &&
        !d.withoutOids && d.onCommit.isNone && d.tablespace.isNone && d.storage.isEmpty && d.accessMethod.isNone)
      pure (d.target.name,true,c.query)
    | _ => none
  guard (TableNamespace.idOK name && TableNamespace.idOK ("_" ++ name) && !relationNames.contains name &&
    !catalogNames.contains name && !catalogNames.contains ("_" ++ name))
  let ⟨.select s,[],false,[],none,none,[],false⟩ := q | none
  guard (s.groupBy.isEmpty && s.having.isNone && !s.distinct && s.distinctOn.isEmpty &&
    !s.items.isEmpty && s.items.length ≤ 1600)
  let _ ← (RenderContract.inspectQuery q).toOption
  let attributes := DescribedLiterals.describe s
  let cols ← match attributes with
    | some fields => pure (fields.map fun c => (c.label,c.formatType))
    | none => slotChanges s <|> settings s <|> filenodes s
  let labels := cols.map (·.1)
  guard (labels.Nodup && labels.all TableNamespace.idOK &&
    !labels.any (fun n => ["ctid","xmin","xmax","cmin","cmax","tableoid"].contains n))
  return ⟨name,temporary,cols,attributes⟩

def check (stmt : Advanced.Statement) : Option { s // describe stmt = some s } :=
  match describe stmt with
  | none => none
  | some s => some ⟨s,rfl⟩

end SQLean.InitialCatalog.DescribedTable
