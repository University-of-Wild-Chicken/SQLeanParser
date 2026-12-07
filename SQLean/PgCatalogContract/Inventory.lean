import SQLean.SelectContract.Spec

/-! All positive, live attributes of the three PostgreSQL 16.15 system relations. -/
namespace SQLean.PgCatalogContract
open Advanced SelectContract

inductive Relation where
  | pgClass | pgNamespace | pgStatActivity
  deriving Repr, BEq, DecidableEq, Inhabited

def relations : List Relation := [.pgClass, .pgNamespace, .pgStatActivity]

def Relation.name : Relation → Name
  | .pgClass => "pg_class" | .pgNamespace => "pg_namespace" | .pgStatActivity => "pg_stat_activity"

def Relation.kind : Relation → String
  | .pgStatActivity => "v" | _ => "r"

structure Field where
  name : Name
  typname : Name
  oid : Nat
  base : ScalarType
  nullable : Bool
  collation : Option CollationId
  deriving BEq, Repr

def Relation.fields : Relation → List Field
  | .pgClass => [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"relname", "name", 19, .name, false, some .c⟩,
    ⟨"relnamespace", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"reltype", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"reloftype", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"relowner", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"relam", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"relfilenode", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"reltablespace", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"relpages", "int4", 23, .int32, false, none⟩,
    ⟨"reltuples", "float4", 700, .real, false, none⟩,
    ⟨"relallvisible", "int4", 23, .int32, false, none⟩,
    ⟨"reltoastrelid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"relhasindex", "bool", 16, .bool, false, none⟩,
    ⟨"relisshared", "bool", 16, .bool, false, none⟩,
    ⟨"relpersistence", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"relkind", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"relnatts", "int2", 21, .smallInt, false, none⟩,
    ⟨"relchecks", "int2", 21, .smallInt, false, none⟩,
    ⟨"relhasrules", "bool", 16, .bool, false, none⟩,
    ⟨"relhastriggers", "bool", 16, .bool, false, none⟩,
    ⟨"relhassubclass", "bool", 16, .bool, false, none⟩,
    ⟨"relrowsecurity", "bool", 16, .bool, false, none⟩,
    ⟨"relforcerowsecurity", "bool", 16, .bool, false, none⟩,
    ⟨"relispopulated", "bool", 16, .bool, false, none⟩,
    ⟨"relreplident", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"relispartition", "bool", 16, .bool, false, none⟩,
    ⟨"relrewrite", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"relfrozenxid", "xid", 28, .catalogAtom .xid, false, none⟩,
    ⟨"relminmxid", "xid", 28, .catalogAtom .xid, false, none⟩,
    ⟨"relacl", "_aclitem", 1034, .array (.catalogAtom .aclitem), true, none⟩,
    ⟨"reloptions", "_text", 1009, .array .text, true, some .c⟩,
    ⟨"relpartbound", "pg_node_tree", 194, .catalogAtom .nodeTree, true, some .c⟩]
  | .pgNamespace => [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"nspname", "name", 19, .name, false, some .c⟩,
    ⟨"nspowner", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"nspacl", "_aclitem", 1034, .array (.catalogAtom .aclitem), true, none⟩]
  | .pgStatActivity => [
    ⟨"datid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"datname", "name", 19, .name, true, some .c⟩,
    ⟨"pid", "int4", 23, .int32, true, none⟩,
    ⟨"leader_pid", "int4", 23, .int32, true, none⟩,
    ⟨"usesysid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"usename", "name", 19, .name, true, some .c⟩,
    ⟨"application_name", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"client_addr", "inet", 869, .catalogAtom .inet, true, none⟩,
    ⟨"client_hostname", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"client_port", "int4", 23, .int32, true, none⟩,
    ⟨"backend_start", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"xact_start", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"query_start", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"state_change", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"wait_event_type", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"wait_event", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"state", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"backend_xid", "xid", 28, .catalogAtom .xid, true, none⟩,
    ⟨"backend_xmin", "xid", 28, .catalogAtom .xid, true, none⟩,
    ⟨"query_id", "int8", 20, .int64, true, none⟩,
    ⟨"query", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"backend_type", "text", 25, .text, true, some .databaseDefault⟩]

structure Registry where
  /-- Effective pg_table_is_visible observations in the source session. -/
  visible : List Relation
  deriving Repr, BEq, Inhabited

def Relation.table (r : Relation) (registry : Registry) : CatalogTable :=
  { name := r.name, schema := some "pg_catalog", exposeUnqualified := registry.visible.contains r,
    columns := r.fields.map fun f => {name := f.name, type := f.base.dataType, nullable := some f.nullable},
    columnCollations := r.fields.filterMap fun f => f.collation.map fun id => (f.name,id) }

def Registry.catalog (s : Registry) : Catalog := relations.map (fun r => r.table s)

end SQLean.PgCatalogContract
