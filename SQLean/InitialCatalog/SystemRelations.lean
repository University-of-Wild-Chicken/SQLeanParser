import SQLean.InitialCatalog.Query
import SQLean.InitialCatalog.Collations
import SQLean.PgCatalogContract.Spec
import SQLean.AggregateContract.Checker
import SQLean.NestedAggregateContract.Checker
import SQLean.SetReturningContract.Checker
import SQLean.RenderContract.Admissibility

/-! Read-only queries over visible PostgreSQL 16.15 catalogs in a fresh database.
Every registered relation has its complete live row descriptor in attnum order.
Physical fields without a declaration inverse use a direct scope. All 140
stock tables and views are covered, without dropping pseudo-type fields. -/
namespace SQLean.InitialCatalog.SystemRelations
open Advanced SelectContract

def profileName := "sqlean-pg16-initial-relations-v0.1"

structure Descriptor where
  name : Name
  kind : String
  fields : List PgCatalogContract.Field

/-- Generated and checked by scripts/check_initial_system_relations_cli.py.
All field types and collations are in pg_catalog, and each typmod is -1. -/
private def part0 : List Descriptor :=
  [⟨"pg_aggregate", "r", [
    ⟨"aggfnoid", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"aggkind", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"aggnumdirectargs", "int2", 21, .smallInt, false, none⟩,
    ⟨"aggtransfn", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"aggfinalfn", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"aggcombinefn", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"aggserialfn", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"aggdeserialfn", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"aggmtransfn", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"aggminvtransfn", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"aggmfinalfn", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"aggfinalextra", "bool", 16, .bool, false, none⟩,
    ⟨"aggmfinalextra", "bool", 16, .bool, false, none⟩,
    ⟨"aggfinalmodify", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"aggmfinalmodify", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"aggsortop", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"aggtranstype", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"aggtransspace", "int4", 23, .int32, false, none⟩,
    ⟨"aggmtranstype", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"aggmtransspace", "int4", 23, .int32, false, none⟩,
    ⟨"agginitval", "text", 25, .text, true, some .c⟩,
    ⟨"aggminitval", "text", 25, .text, true, some .c⟩]⟩,
   ⟨"pg_am", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"amname", "name", 19, .name, false, some .c⟩,
    ⟨"amhandler", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"amtype", "char", 18, .catalogAtom .internalChar, false, none⟩]⟩,
   ⟨"pg_amop", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"amopfamily", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"amoplefttype", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"amoprighttype", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"amopstrategy", "int2", 21, .smallInt, false, none⟩,
    ⟨"amoppurpose", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"amopopr", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"amopmethod", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"amopsortfamily", "oid", 26, .catalogAtom .oid, false, none⟩]⟩,
   ⟨"pg_amproc", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"amprocfamily", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"amproclefttype", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"amprocrighttype", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"amprocnum", "int2", 21, .smallInt, false, none⟩,
    ⟨"amproc", "regproc", 24, .catalogAtom .regproc, false, none⟩]⟩,
   ⟨"pg_attrdef", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"adrelid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"adnum", "int2", 21, .smallInt, false, none⟩,
    ⟨"adbin", "pg_node_tree", 194, .catalogAtom .nodeTree, false, some .c⟩]⟩,
   ⟨"pg_attribute", "r", [
    ⟨"attrelid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"attname", "name", 19, .name, false, some .c⟩,
    ⟨"atttypid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"attlen", "int2", 21, .smallInt, false, none⟩,
    ⟨"attnum", "int2", 21, .smallInt, false, none⟩,
    ⟨"attcacheoff", "int4", 23, .int32, false, none⟩,
    ⟨"atttypmod", "int4", 23, .int32, false, none⟩,
    ⟨"attndims", "int2", 21, .smallInt, false, none⟩,
    ⟨"attbyval", "bool", 16, .bool, false, none⟩,
    ⟨"attalign", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"attstorage", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"attcompression", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"attnotnull", "bool", 16, .bool, false, none⟩,
    ⟨"atthasdef", "bool", 16, .bool, false, none⟩,
    ⟨"atthasmissing", "bool", 16, .bool, false, none⟩,
    ⟨"attidentity", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"attgenerated", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"attisdropped", "bool", 16, .bool, false, none⟩,
    ⟨"attislocal", "bool", 16, .bool, false, none⟩,
    ⟨"attinhcount", "int2", 21, .smallInt, false, none⟩,
    ⟨"attstattarget", "int2", 21, .smallInt, false, none⟩,
    ⟨"attcollation", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"attacl", "_aclitem", 1034, .array (.catalogAtom .aclitem), true, none⟩,
    ⟨"attoptions", "_text", 1009, .array .text, true, some .c⟩,
    ⟨"attfdwoptions", "_text", 1009, .array .text, true, some .c⟩,
    ⟨"attmissingval", "anyarray", 2277, .catalogAtom .anyarray, true, none⟩]⟩,
   ⟨"pg_auth_members", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"roleid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"member", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"grantor", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"admin_option", "bool", 16, .bool, false, none⟩,
    ⟨"inherit_option", "bool", 16, .bool, false, none⟩,
    ⟨"set_option", "bool", 16, .bool, false, none⟩]⟩,
   ⟨"pg_authid", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"rolname", "name", 19, .name, false, some .c⟩,
    ⟨"rolsuper", "bool", 16, .bool, false, none⟩,
    ⟨"rolinherit", "bool", 16, .bool, false, none⟩,
    ⟨"rolcreaterole", "bool", 16, .bool, false, none⟩,
    ⟨"rolcreatedb", "bool", 16, .bool, false, none⟩,
    ⟨"rolcanlogin", "bool", 16, .bool, false, none⟩,
    ⟨"rolreplication", "bool", 16, .bool, false, none⟩,
    ⟨"rolbypassrls", "bool", 16, .bool, false, none⟩,
    ⟨"rolconnlimit", "int4", 23, .int32, false, none⟩,
    ⟨"rolpassword", "text", 25, .text, true, some .c⟩,
    ⟨"rolvaliduntil", "timestamptz", 1184, .timestampTZ [], true, none⟩]⟩,
   ⟨"pg_available_extension_versions", "v", [
    ⟨"name", "name", 19, .name, true, some .c⟩,
    ⟨"version", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"installed", "bool", 16, .bool, true, none⟩,
    ⟨"superuser", "bool", 16, .bool, true, none⟩,
    ⟨"trusted", "bool", 16, .bool, true, none⟩,
    ⟨"relocatable", "bool", 16, .bool, true, none⟩,
    ⟨"schema", "name", 19, .name, true, some .c⟩,
    ⟨"requires", "_name", 1003, .array .name, true, some .c⟩,
    ⟨"comment", "text", 25, .text, true, some .databaseDefault⟩]⟩,
   ⟨"pg_available_extensions", "v", [
    ⟨"name", "name", 19, .name, true, some .c⟩,
    ⟨"default_version", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"installed_version", "text", 25, .text, true, some .c⟩,
    ⟨"comment", "text", 25, .text, true, some .databaseDefault⟩]⟩,
   ⟨"pg_backend_memory_contexts", "v", [
    ⟨"name", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"ident", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"parent", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"level", "int4", 23, .int32, true, none⟩,
    ⟨"total_bytes", "int8", 20, .int64, true, none⟩,
    ⟨"total_nblocks", "int8", 20, .int64, true, none⟩,
    ⟨"free_bytes", "int8", 20, .int64, true, none⟩,
    ⟨"free_chunks", "int8", 20, .int64, true, none⟩,
    ⟨"used_bytes", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_cast", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"castsource", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"casttarget", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"castfunc", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"castcontext", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"castmethod", "char", 18, .catalogAtom .internalChar, false, none⟩]⟩]

private def part1 : List Descriptor :=
  [⟨"pg_collation", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"collname", "name", 19, .name, false, some .c⟩,
    ⟨"collnamespace", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"collowner", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"collprovider", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"collisdeterministic", "bool", 16, .bool, false, none⟩,
    ⟨"collencoding", "int4", 23, .int32, false, none⟩,
    ⟨"collcollate", "text", 25, .text, true, some .c⟩,
    ⟨"collctype", "text", 25, .text, true, some .c⟩,
    ⟨"colliculocale", "text", 25, .text, true, some .c⟩,
    ⟨"collicurules", "text", 25, .text, true, some .c⟩,
    ⟨"collversion", "text", 25, .text, true, some .c⟩]⟩,
   ⟨"pg_config", "v", [
    ⟨"name", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"setting", "text", 25, .text, true, some .databaseDefault⟩]⟩,
   ⟨"pg_constraint", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"conname", "name", 19, .name, false, some .c⟩,
    ⟨"connamespace", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"contype", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"condeferrable", "bool", 16, .bool, false, none⟩,
    ⟨"condeferred", "bool", 16, .bool, false, none⟩,
    ⟨"convalidated", "bool", 16, .bool, false, none⟩,
    ⟨"conrelid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"contypid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"conindid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"conparentid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"confrelid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"confupdtype", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"confdeltype", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"confmatchtype", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"conislocal", "bool", 16, .bool, false, none⟩,
    ⟨"coninhcount", "int2", 21, .smallInt, false, none⟩,
    ⟨"connoinherit", "bool", 16, .bool, false, none⟩,
    ⟨"conkey", "_int2", 1005, .array .smallInt, true, none⟩,
    ⟨"confkey", "_int2", 1005, .array .smallInt, true, none⟩,
    ⟨"conpfeqop", "_oid", 1028, .array (.catalogAtom .oid), true, none⟩,
    ⟨"conppeqop", "_oid", 1028, .array (.catalogAtom .oid), true, none⟩,
    ⟨"conffeqop", "_oid", 1028, .array (.catalogAtom .oid), true, none⟩,
    ⟨"confdelsetcols", "_int2", 1005, .array .smallInt, true, none⟩,
    ⟨"conexclop", "_oid", 1028, .array (.catalogAtom .oid), true, none⟩,
    ⟨"conbin", "pg_node_tree", 194, .catalogAtom .nodeTree, true, some .c⟩]⟩,
   ⟨"pg_conversion", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"conname", "name", 19, .name, false, some .c⟩,
    ⟨"connamespace", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"conowner", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"conforencoding", "int4", 23, .int32, false, none⟩,
    ⟨"contoencoding", "int4", 23, .int32, false, none⟩,
    ⟨"conproc", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"condefault", "bool", 16, .bool, false, none⟩]⟩,
   ⟨"pg_cursors", "v", [
    ⟨"name", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"statement", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"is_holdable", "bool", 16, .bool, true, none⟩,
    ⟨"is_binary", "bool", 16, .bool, true, none⟩,
    ⟨"is_scrollable", "bool", 16, .bool, true, none⟩,
    ⟨"creation_time", "timestamptz", 1184, .timestampTZ [], true, none⟩]⟩,
   ⟨"pg_database", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"datname", "name", 19, .name, false, some .c⟩,
    ⟨"datdba", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"encoding", "int4", 23, .int32, false, none⟩,
    ⟨"datlocprovider", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"datistemplate", "bool", 16, .bool, false, none⟩,
    ⟨"datallowconn", "bool", 16, .bool, false, none⟩,
    ⟨"datconnlimit", "int4", 23, .int32, false, none⟩,
    ⟨"datfrozenxid", "xid", 28, .catalogAtom .xid, false, none⟩,
    ⟨"datminmxid", "xid", 28, .catalogAtom .xid, false, none⟩,
    ⟨"dattablespace", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"datcollate", "text", 25, .text, false, some .c⟩,
    ⟨"datctype", "text", 25, .text, false, some .c⟩,
    ⟨"daticulocale", "text", 25, .text, true, some .c⟩,
    ⟨"daticurules", "text", 25, .text, true, some .c⟩,
    ⟨"datcollversion", "text", 25, .text, true, some .c⟩,
    ⟨"datacl", "_aclitem", 1034, .array (.catalogAtom .aclitem), true, none⟩]⟩,
   ⟨"pg_db_role_setting", "r", [
    ⟨"setdatabase", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"setrole", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"setconfig", "_text", 1009, .array .text, true, some .c⟩]⟩,
   ⟨"pg_default_acl", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"defaclrole", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"defaclnamespace", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"defaclobjtype", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"defaclacl", "_aclitem", 1034, .array (.catalogAtom .aclitem), false, none⟩]⟩,
   ⟨"pg_depend", "r", [
    ⟨"classid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"objid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"objsubid", "int4", 23, .int32, false, none⟩,
    ⟨"refclassid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"refobjid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"refobjsubid", "int4", 23, .int32, false, none⟩,
    ⟨"deptype", "char", 18, .catalogAtom .internalChar, false, none⟩]⟩,
   ⟨"pg_description", "r", [
    ⟨"objoid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"classoid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"objsubid", "int4", 23, .int32, false, none⟩,
    ⟨"description", "text", 25, .text, false, some .c⟩]⟩,
   ⟨"pg_enum", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"enumtypid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"enumsortorder", "float4", 700, .real, false, none⟩,
    ⟨"enumlabel", "name", 19, .name, false, some .c⟩]⟩,
   ⟨"pg_event_trigger", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"evtname", "name", 19, .name, false, some .c⟩,
    ⟨"evtevent", "name", 19, .name, false, some .c⟩,
    ⟨"evtowner", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"evtfoid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"evtenabled", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"evttags", "_text", 1009, .array .text, true, some .c⟩]⟩]

private def part2 : List Descriptor :=
  [⟨"pg_extension", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"extname", "name", 19, .name, false, some .c⟩,
    ⟨"extowner", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"extnamespace", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"extrelocatable", "bool", 16, .bool, false, none⟩,
    ⟨"extversion", "text", 25, .text, false, some .c⟩,
    ⟨"extconfig", "_oid", 1028, .array (.catalogAtom .oid), true, none⟩,
    ⟨"extcondition", "_text", 1009, .array .text, true, some .c⟩]⟩,
   ⟨"pg_file_settings", "v", [
    ⟨"sourcefile", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"sourceline", "int4", 23, .int32, true, none⟩,
    ⟨"seqno", "int4", 23, .int32, true, none⟩,
    ⟨"name", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"setting", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"applied", "bool", 16, .bool, true, none⟩,
    ⟨"error", "text", 25, .text, true, some .databaseDefault⟩]⟩,
   ⟨"pg_foreign_data_wrapper", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"fdwname", "name", 19, .name, false, some .c⟩,
    ⟨"fdwowner", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"fdwhandler", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"fdwvalidator", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"fdwacl", "_aclitem", 1034, .array (.catalogAtom .aclitem), true, none⟩,
    ⟨"fdwoptions", "_text", 1009, .array .text, true, some .c⟩]⟩,
   ⟨"pg_foreign_server", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"srvname", "name", 19, .name, false, some .c⟩,
    ⟨"srvowner", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"srvfdw", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"srvtype", "text", 25, .text, true, some .c⟩,
    ⟨"srvversion", "text", 25, .text, true, some .c⟩,
    ⟨"srvacl", "_aclitem", 1034, .array (.catalogAtom .aclitem), true, none⟩,
    ⟨"srvoptions", "_text", 1009, .array .text, true, some .c⟩]⟩,
   ⟨"pg_foreign_table", "r", [
    ⟨"ftrelid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"ftserver", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"ftoptions", "_text", 1009, .array .text, true, some .c⟩]⟩,
   ⟨"pg_group", "v", [
    ⟨"groname", "name", 19, .name, true, some .c⟩,
    ⟨"grosysid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"grolist", "_oid", 1028, .array (.catalogAtom .oid), true, none⟩]⟩,
   ⟨"pg_hba_file_rules", "v", [
    ⟨"rule_number", "int4", 23, .int32, true, none⟩,
    ⟨"file_name", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"line_number", "int4", 23, .int32, true, none⟩,
    ⟨"type", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"database", "_text", 1009, .array .text, true, some .databaseDefault⟩,
    ⟨"user_name", "_text", 1009, .array .text, true, some .databaseDefault⟩,
    ⟨"address", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"netmask", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"auth_method", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"options", "_text", 1009, .array .text, true, some .databaseDefault⟩,
    ⟨"error", "text", 25, .text, true, some .databaseDefault⟩]⟩,
   ⟨"pg_ident_file_mappings", "v", [
    ⟨"map_number", "int4", 23, .int32, true, none⟩,
    ⟨"file_name", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"line_number", "int4", 23, .int32, true, none⟩,
    ⟨"map_name", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"sys_name", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"pg_username", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"error", "text", 25, .text, true, some .databaseDefault⟩]⟩,
   ⟨"pg_index", "r", [
    ⟨"indexrelid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"indrelid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"indnatts", "int2", 21, .smallInt, false, none⟩,
    ⟨"indnkeyatts", "int2", 21, .smallInt, false, none⟩,
    ⟨"indisunique", "bool", 16, .bool, false, none⟩,
    ⟨"indnullsnotdistinct", "bool", 16, .bool, false, none⟩,
    ⟨"indisprimary", "bool", 16, .bool, false, none⟩,
    ⟨"indisexclusion", "bool", 16, .bool, false, none⟩,
    ⟨"indimmediate", "bool", 16, .bool, false, none⟩,
    ⟨"indisclustered", "bool", 16, .bool, false, none⟩,
    ⟨"indisvalid", "bool", 16, .bool, false, none⟩,
    ⟨"indcheckxmin", "bool", 16, .bool, false, none⟩,
    ⟨"indisready", "bool", 16, .bool, false, none⟩,
    ⟨"indislive", "bool", 16, .bool, false, none⟩,
    ⟨"indisreplident", "bool", 16, .bool, false, none⟩,
    ⟨"indkey", "int2vector", 22, .catalogAtom .int2vector, false, none⟩,
    ⟨"indcollation", "oidvector", 30, .catalogAtom .oidvector, false, none⟩,
    ⟨"indclass", "oidvector", 30, .catalogAtom .oidvector, false, none⟩,
    ⟨"indoption", "int2vector", 22, .catalogAtom .int2vector, false, none⟩,
    ⟨"indexprs", "pg_node_tree", 194, .catalogAtom .nodeTree, true, some .c⟩,
    ⟨"indpred", "pg_node_tree", 194, .catalogAtom .nodeTree, true, some .c⟩]⟩,
   ⟨"pg_indexes", "v", [
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"tablename", "name", 19, .name, true, some .c⟩,
    ⟨"indexname", "name", 19, .name, true, some .c⟩,
    ⟨"tablespace", "name", 19, .name, true, some .c⟩,
    ⟨"indexdef", "text", 25, .text, true, some .databaseDefault⟩]⟩,
   ⟨"pg_inherits", "r", [
    ⟨"inhrelid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"inhparent", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"inhseqno", "int4", 23, .int32, false, none⟩,
    ⟨"inhdetachpending", "bool", 16, .bool, false, none⟩]⟩,
   ⟨"pg_init_privs", "r", [
    ⟨"objoid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"classoid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"objsubid", "int4", 23, .int32, false, none⟩,
    ⟨"privtype", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"initprivs", "_aclitem", 1034, .array (.catalogAtom .aclitem), false, none⟩]⟩]

private def part3 : List Descriptor :=
  [⟨"pg_language", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"lanname", "name", 19, .name, false, some .c⟩,
    ⟨"lanowner", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"lanispl", "bool", 16, .bool, false, none⟩,
    ⟨"lanpltrusted", "bool", 16, .bool, false, none⟩,
    ⟨"lanplcallfoid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"laninline", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"lanvalidator", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"lanacl", "_aclitem", 1034, .array (.catalogAtom .aclitem), true, none⟩]⟩,
   ⟨"pg_largeobject", "r", [
    ⟨"loid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"pageno", "int4", 23, .int32, false, none⟩,
    ⟨"data", "bytea", 17, .bytea, false, none⟩]⟩,
   ⟨"pg_largeobject_metadata", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"lomowner", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"lomacl", "_aclitem", 1034, .array (.catalogAtom .aclitem), true, none⟩]⟩,
   ⟨"pg_locks", "v", [
    ⟨"locktype", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"database", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"relation", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"page", "int4", 23, .int32, true, none⟩,
    ⟨"tuple", "int2", 21, .smallInt, true, none⟩,
    ⟨"virtualxid", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"transactionid", "xid", 28, .catalogAtom .xid, true, none⟩,
    ⟨"classid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"objid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"objsubid", "int2", 21, .smallInt, true, none⟩,
    ⟨"virtualtransaction", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"pid", "int4", 23, .int32, true, none⟩,
    ⟨"mode", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"granted", "bool", 16, .bool, true, none⟩,
    ⟨"fastpath", "bool", 16, .bool, true, none⟩,
    ⟨"waitstart", "timestamptz", 1184, .timestampTZ [], true, none⟩]⟩,
   ⟨"pg_matviews", "v", [
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"matviewname", "name", 19, .name, true, some .c⟩,
    ⟨"matviewowner", "name", 19, .name, true, some .c⟩,
    ⟨"tablespace", "name", 19, .name, true, some .c⟩,
    ⟨"hasindexes", "bool", 16, .bool, true, none⟩,
    ⟨"ispopulated", "bool", 16, .bool, true, none⟩,
    ⟨"definition", "text", 25, .text, true, some .databaseDefault⟩]⟩,
   ⟨"pg_opclass", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"opcmethod", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"opcname", "name", 19, .name, false, some .c⟩,
    ⟨"opcnamespace", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"opcowner", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"opcfamily", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"opcintype", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"opcdefault", "bool", 16, .bool, false, none⟩,
    ⟨"opckeytype", "oid", 26, .catalogAtom .oid, false, none⟩]⟩,
   ⟨"pg_operator", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"oprname", "name", 19, .name, false, some .c⟩,
    ⟨"oprnamespace", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"oprowner", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"oprkind", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"oprcanmerge", "bool", 16, .bool, false, none⟩,
    ⟨"oprcanhash", "bool", 16, .bool, false, none⟩,
    ⟨"oprleft", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"oprright", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"oprresult", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"oprcom", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"oprnegate", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"oprcode", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"oprrest", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"oprjoin", "regproc", 24, .catalogAtom .regproc, false, none⟩]⟩,
   ⟨"pg_opfamily", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"opfmethod", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"opfname", "name", 19, .name, false, some .c⟩,
    ⟨"opfnamespace", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"opfowner", "oid", 26, .catalogAtom .oid, false, none⟩]⟩,
   ⟨"pg_parameter_acl", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"parname", "text", 25, .text, false, some .c⟩,
    ⟨"paracl", "_aclitem", 1034, .array (.catalogAtom .aclitem), true, none⟩]⟩,
   ⟨"pg_partitioned_table", "r", [
    ⟨"partrelid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"partstrat", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"partnatts", "int2", 21, .smallInt, false, none⟩,
    ⟨"partdefid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"partattrs", "int2vector", 22, .catalogAtom .int2vector, false, none⟩,
    ⟨"partclass", "oidvector", 30, .catalogAtom .oidvector, false, none⟩,
    ⟨"partcollation", "oidvector", 30, .catalogAtom .oidvector, false, none⟩,
    ⟨"partexprs", "pg_node_tree", 194, .catalogAtom .nodeTree, true, some .c⟩]⟩,
   ⟨"pg_policies", "v", [
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"tablename", "name", 19, .name, true, some .c⟩,
    ⟨"policyname", "name", 19, .name, true, some .c⟩,
    ⟨"permissive", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"roles", "_name", 1003, .array .name, true, some .c⟩,
    ⟨"cmd", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"qual", "text", 25, .text, true, some .c⟩,
    ⟨"with_check", "text", 25, .text, true, some .c⟩]⟩,
   ⟨"pg_policy", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"polname", "name", 19, .name, false, some .c⟩,
    ⟨"polrelid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"polcmd", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"polpermissive", "bool", 16, .bool, false, none⟩,
    ⟨"polroles", "_oid", 1028, .array (.catalogAtom .oid), false, none⟩,
    ⟨"polqual", "pg_node_tree", 194, .catalogAtom .nodeTree, true, some .c⟩,
    ⟨"polwithcheck", "pg_node_tree", 194, .catalogAtom .nodeTree, true, some .c⟩]⟩]

private def part4 : List Descriptor :=
  [⟨"pg_prepared_statements", "v", [
    ⟨"name", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"statement", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"prepare_time", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"parameter_types", "_regtype", 2211, .array (.catalogAtom .regtype), true, none⟩,
    ⟨"result_types", "_regtype", 2211, .array (.catalogAtom .regtype), true, none⟩,
    ⟨"from_sql", "bool", 16, .bool, true, none⟩,
    ⟨"generic_plans", "int8", 20, .int64, true, none⟩,
    ⟨"custom_plans", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_prepared_xacts", "v", [
    ⟨"transaction", "xid", 28, .catalogAtom .xid, true, none⟩,
    ⟨"gid", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"prepared", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"owner", "name", 19, .name, true, some .c⟩,
    ⟨"database", "name", 19, .name, true, some .c⟩]⟩,
   ⟨"pg_proc", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"proname", "name", 19, .name, false, some .c⟩,
    ⟨"pronamespace", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"proowner", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"prolang", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"procost", "float4", 700, .real, false, none⟩,
    ⟨"prorows", "float4", 700, .real, false, none⟩,
    ⟨"provariadic", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"prosupport", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"prokind", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"prosecdef", "bool", 16, .bool, false, none⟩,
    ⟨"proleakproof", "bool", 16, .bool, false, none⟩,
    ⟨"proisstrict", "bool", 16, .bool, false, none⟩,
    ⟨"proretset", "bool", 16, .bool, false, none⟩,
    ⟨"provolatile", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"proparallel", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"pronargs", "int2", 21, .smallInt, false, none⟩,
    ⟨"pronargdefaults", "int2", 21, .smallInt, false, none⟩,
    ⟨"prorettype", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"proargtypes", "oidvector", 30, .catalogAtom .oidvector, false, none⟩,
    ⟨"proallargtypes", "_oid", 1028, .array (.catalogAtom .oid), true, none⟩,
    ⟨"proargmodes", "_char", 1002, .array (.catalogAtom .internalChar), true, none⟩,
    ⟨"proargnames", "_text", 1009, .array .text, true, some .c⟩,
    ⟨"proargdefaults", "pg_node_tree", 194, .catalogAtom .nodeTree, true, some .c⟩,
    ⟨"protrftypes", "_oid", 1028, .array (.catalogAtom .oid), true, none⟩,
    ⟨"prosrc", "text", 25, .text, false, some .c⟩,
    ⟨"probin", "text", 25, .text, true, some .c⟩,
    ⟨"prosqlbody", "pg_node_tree", 194, .catalogAtom .nodeTree, true, some .c⟩,
    ⟨"proconfig", "_text", 1009, .array .text, true, some .c⟩,
    ⟨"proacl", "_aclitem", 1034, .array (.catalogAtom .aclitem), true, none⟩]⟩,
   ⟨"pg_publication", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"pubname", "name", 19, .name, false, some .c⟩,
    ⟨"pubowner", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"puballtables", "bool", 16, .bool, false, none⟩,
    ⟨"pubinsert", "bool", 16, .bool, false, none⟩,
    ⟨"pubupdate", "bool", 16, .bool, false, none⟩,
    ⟨"pubdelete", "bool", 16, .bool, false, none⟩,
    ⟨"pubtruncate", "bool", 16, .bool, false, none⟩,
    ⟨"pubviaroot", "bool", 16, .bool, false, none⟩]⟩,
   ⟨"pg_publication_namespace", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"pnpubid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"pnnspid", "oid", 26, .catalogAtom .oid, false, none⟩]⟩,
   ⟨"pg_publication_rel", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"prpubid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"prrelid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"prqual", "pg_node_tree", 194, .catalogAtom .nodeTree, true, some .c⟩,
    ⟨"prattrs", "int2vector", 22, .catalogAtom .int2vector, true, none⟩]⟩,
   ⟨"pg_publication_tables", "v", [
    ⟨"pubname", "name", 19, .name, true, some .c⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"tablename", "name", 19, .name, true, some .c⟩,
    ⟨"attnames", "_name", 1003, .array .name, true, some .c⟩,
    ⟨"rowfilter", "text", 25, .text, true, some .databaseDefault⟩]⟩,
   ⟨"pg_range", "r", [
    ⟨"rngtypid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"rngsubtype", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"rngmultitypid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"rngcollation", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"rngsubopc", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"rngcanonical", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"rngsubdiff", "regproc", 24, .catalogAtom .regproc, false, none⟩]⟩,
   ⟨"pg_replication_origin", "r", [
    ⟨"roident", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"roname", "text", 25, .text, false, some .c⟩]⟩,
   ⟨"pg_replication_origin_status", "v", [
    ⟨"local_id", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"external_id", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"remote_lsn", "pg_lsn", 3220, .catalogAtom .pgLsn, true, none⟩,
    ⟨"local_lsn", "pg_lsn", 3220, .catalogAtom .pgLsn, true, none⟩]⟩,
   ⟨"pg_replication_slots", "v", [
    ⟨"slot_name", "name", 19, .name, true, some .c⟩,
    ⟨"plugin", "name", 19, .name, true, some .c⟩,
    ⟨"slot_type", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"datoid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"database", "name", 19, .name, true, some .c⟩,
    ⟨"temporary", "bool", 16, .bool, true, none⟩,
    ⟨"active", "bool", 16, .bool, true, none⟩,
    ⟨"active_pid", "int4", 23, .int32, true, none⟩,
    ⟨"xmin", "xid", 28, .catalogAtom .xid, true, none⟩,
    ⟨"catalog_xmin", "xid", 28, .catalogAtom .xid, true, none⟩,
    ⟨"restart_lsn", "pg_lsn", 3220, .catalogAtom .pgLsn, true, none⟩,
    ⟨"confirmed_flush_lsn", "pg_lsn", 3220, .catalogAtom .pgLsn, true, none⟩,
    ⟨"wal_status", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"safe_wal_size", "int8", 20, .int64, true, none⟩,
    ⟨"two_phase", "bool", 16, .bool, true, none⟩,
    ⟨"conflicting", "bool", 16, .bool, true, none⟩]⟩,
   ⟨"pg_rewrite", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"rulename", "name", 19, .name, false, some .c⟩,
    ⟨"ev_class", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"ev_type", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"ev_enabled", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"is_instead", "bool", 16, .bool, false, none⟩,
    ⟨"ev_qual", "pg_node_tree", 194, .catalogAtom .nodeTree, false, some .c⟩,
    ⟨"ev_action", "pg_node_tree", 194, .catalogAtom .nodeTree, false, some .c⟩]⟩]

private def part5 : List Descriptor :=
  [⟨"pg_roles", "v", [
    ⟨"rolname", "name", 19, .name, true, some .c⟩,
    ⟨"rolsuper", "bool", 16, .bool, true, none⟩,
    ⟨"rolinherit", "bool", 16, .bool, true, none⟩,
    ⟨"rolcreaterole", "bool", 16, .bool, true, none⟩,
    ⟨"rolcreatedb", "bool", 16, .bool, true, none⟩,
    ⟨"rolcanlogin", "bool", 16, .bool, true, none⟩,
    ⟨"rolreplication", "bool", 16, .bool, true, none⟩,
    ⟨"rolconnlimit", "int4", 23, .int32, true, none⟩,
    ⟨"rolpassword", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"rolvaliduntil", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"rolbypassrls", "bool", 16, .bool, true, none⟩,
    ⟨"rolconfig", "_text", 1009, .array .text, true, some .c⟩,
    ⟨"oid", "oid", 26, .catalogAtom .oid, true, none⟩]⟩,
   ⟨"pg_rules", "v", [
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"tablename", "name", 19, .name, true, some .c⟩,
    ⟨"rulename", "name", 19, .name, true, some .c⟩,
    ⟨"definition", "text", 25, .text, true, some .databaseDefault⟩]⟩,
   ⟨"pg_seclabel", "r", [
    ⟨"objoid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"classoid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"objsubid", "int4", 23, .int32, false, none⟩,
    ⟨"provider", "text", 25, .text, false, some .c⟩,
    ⟨"label", "text", 25, .text, false, some .c⟩]⟩,
   ⟨"pg_seclabels", "v", [
    ⟨"objoid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"classoid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"objsubid", "int4", 23, .int32, true, none⟩,
    ⟨"objtype", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"objnamespace", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"objname", "text", 25, .text, true, some .c⟩,
    ⟨"provider", "text", 25, .text, true, some .c⟩,
    ⟨"label", "text", 25, .text, true, some .c⟩]⟩,
   ⟨"pg_sequence", "r", [
    ⟨"seqrelid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"seqtypid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"seqstart", "int8", 20, .int64, false, none⟩,
    ⟨"seqincrement", "int8", 20, .int64, false, none⟩,
    ⟨"seqmax", "int8", 20, .int64, false, none⟩,
    ⟨"seqmin", "int8", 20, .int64, false, none⟩,
    ⟨"seqcache", "int8", 20, .int64, false, none⟩,
    ⟨"seqcycle", "bool", 16, .bool, false, none⟩]⟩,
   ⟨"pg_sequences", "v", [
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"sequencename", "name", 19, .name, true, some .c⟩,
    ⟨"sequenceowner", "name", 19, .name, true, some .c⟩,
    ⟨"data_type", "regtype", 2206, .catalogAtom .regtype, true, none⟩,
    ⟨"start_value", "int8", 20, .int64, true, none⟩,
    ⟨"min_value", "int8", 20, .int64, true, none⟩,
    ⟨"max_value", "int8", 20, .int64, true, none⟩,
    ⟨"increment_by", "int8", 20, .int64, true, none⟩,
    ⟨"cycle", "bool", 16, .bool, true, none⟩,
    ⟨"cache_size", "int8", 20, .int64, true, none⟩,
    ⟨"last_value", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_settings", "v", [
    ⟨"name", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"setting", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"unit", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"category", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"short_desc", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"extra_desc", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"context", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"vartype", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"source", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"min_val", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"max_val", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"enumvals", "_text", 1009, .array .text, true, some .databaseDefault⟩,
    ⟨"boot_val", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"reset_val", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"sourcefile", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"sourceline", "int4", 23, .int32, true, none⟩,
    ⟨"pending_restart", "bool", 16, .bool, true, none⟩]⟩,
   ⟨"pg_shadow", "v", [
    ⟨"usename", "name", 19, .name, true, some .c⟩,
    ⟨"usesysid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"usecreatedb", "bool", 16, .bool, true, none⟩,
    ⟨"usesuper", "bool", 16, .bool, true, none⟩,
    ⟨"userepl", "bool", 16, .bool, true, none⟩,
    ⟨"usebypassrls", "bool", 16, .bool, true, none⟩,
    ⟨"passwd", "text", 25, .text, true, some .c⟩,
    ⟨"valuntil", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"useconfig", "_text", 1009, .array .text, true, some .c⟩]⟩,
   ⟨"pg_shdepend", "r", [
    ⟨"dbid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"classid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"objid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"objsubid", "int4", 23, .int32, false, none⟩,
    ⟨"refclassid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"refobjid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"deptype", "char", 18, .catalogAtom .internalChar, false, none⟩]⟩,
   ⟨"pg_shdescription", "r", [
    ⟨"objoid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"classoid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"description", "text", 25, .text, false, some .c⟩]⟩,
   ⟨"pg_shmem_allocations", "v", [
    ⟨"name", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"off", "int8", 20, .int64, true, none⟩,
    ⟨"size", "int8", 20, .int64, true, none⟩,
    ⟨"allocated_size", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_shseclabel", "r", [
    ⟨"objoid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"classoid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"provider", "text", 25, .text, false, some .c⟩,
    ⟨"label", "text", 25, .text, false, some .c⟩]⟩]

private def part6 : List Descriptor :=
  [⟨"pg_stat_all_indexes", "v", [
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"indexrelid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"relname", "name", 19, .name, true, some .c⟩,
    ⟨"indexrelname", "name", 19, .name, true, some .c⟩,
    ⟨"idx_scan", "int8", 20, .int64, true, none⟩,
    ⟨"last_idx_scan", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"idx_tup_read", "int8", 20, .int64, true, none⟩,
    ⟨"idx_tup_fetch", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_stat_all_tables", "v", [
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"relname", "name", 19, .name, true, some .c⟩,
    ⟨"seq_scan", "int8", 20, .int64, true, none⟩,
    ⟨"last_seq_scan", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"seq_tup_read", "int8", 20, .int64, true, none⟩,
    ⟨"idx_scan", "int8", 20, .int64, true, none⟩,
    ⟨"last_idx_scan", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"idx_tup_fetch", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_ins", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_upd", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_del", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_hot_upd", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_newpage_upd", "int8", 20, .int64, true, none⟩,
    ⟨"n_live_tup", "int8", 20, .int64, true, none⟩,
    ⟨"n_dead_tup", "int8", 20, .int64, true, none⟩,
    ⟨"n_mod_since_analyze", "int8", 20, .int64, true, none⟩,
    ⟨"n_ins_since_vacuum", "int8", 20, .int64, true, none⟩,
    ⟨"last_vacuum", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"last_autovacuum", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"last_analyze", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"last_autoanalyze", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"vacuum_count", "int8", 20, .int64, true, none⟩,
    ⟨"autovacuum_count", "int8", 20, .int64, true, none⟩,
    ⟨"analyze_count", "int8", 20, .int64, true, none⟩,
    ⟨"autoanalyze_count", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_stat_archiver", "v", [
    ⟨"archived_count", "int8", 20, .int64, true, none⟩,
    ⟨"last_archived_wal", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"last_archived_time", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"failed_count", "int8", 20, .int64, true, none⟩,
    ⟨"last_failed_wal", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"last_failed_time", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"stats_reset", "timestamptz", 1184, .timestampTZ [], true, none⟩]⟩,
   ⟨"pg_stat_bgwriter", "v", [
    ⟨"checkpoints_timed", "int8", 20, .int64, true, none⟩,
    ⟨"checkpoints_req", "int8", 20, .int64, true, none⟩,
    ⟨"checkpoint_write_time", "float8", 701, .doublePrecision, true, none⟩,
    ⟨"checkpoint_sync_time", "float8", 701, .doublePrecision, true, none⟩,
    ⟨"buffers_checkpoint", "int8", 20, .int64, true, none⟩,
    ⟨"buffers_clean", "int8", 20, .int64, true, none⟩,
    ⟨"maxwritten_clean", "int8", 20, .int64, true, none⟩,
    ⟨"buffers_backend", "int8", 20, .int64, true, none⟩,
    ⟨"buffers_backend_fsync", "int8", 20, .int64, true, none⟩,
    ⟨"buffers_alloc", "int8", 20, .int64, true, none⟩,
    ⟨"stats_reset", "timestamptz", 1184, .timestampTZ [], true, none⟩]⟩,
   ⟨"pg_stat_database", "v", [
    ⟨"datid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"datname", "name", 19, .name, true, some .c⟩,
    ⟨"numbackends", "int4", 23, .int32, true, none⟩,
    ⟨"xact_commit", "int8", 20, .int64, true, none⟩,
    ⟨"xact_rollback", "int8", 20, .int64, true, none⟩,
    ⟨"blks_read", "int8", 20, .int64, true, none⟩,
    ⟨"blks_hit", "int8", 20, .int64, true, none⟩,
    ⟨"tup_returned", "int8", 20, .int64, true, none⟩,
    ⟨"tup_fetched", "int8", 20, .int64, true, none⟩,
    ⟨"tup_inserted", "int8", 20, .int64, true, none⟩,
    ⟨"tup_updated", "int8", 20, .int64, true, none⟩,
    ⟨"tup_deleted", "int8", 20, .int64, true, none⟩,
    ⟨"conflicts", "int8", 20, .int64, true, none⟩,
    ⟨"temp_files", "int8", 20, .int64, true, none⟩,
    ⟨"temp_bytes", "int8", 20, .int64, true, none⟩,
    ⟨"deadlocks", "int8", 20, .int64, true, none⟩,
    ⟨"checksum_failures", "int8", 20, .int64, true, none⟩,
    ⟨"checksum_last_failure", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"blk_read_time", "float8", 701, .doublePrecision, true, none⟩,
    ⟨"blk_write_time", "float8", 701, .doublePrecision, true, none⟩,
    ⟨"session_time", "float8", 701, .doublePrecision, true, none⟩,
    ⟨"active_time", "float8", 701, .doublePrecision, true, none⟩,
    ⟨"idle_in_transaction_time", "float8", 701, .doublePrecision, true, none⟩,
    ⟨"sessions", "int8", 20, .int64, true, none⟩,
    ⟨"sessions_abandoned", "int8", 20, .int64, true, none⟩,
    ⟨"sessions_fatal", "int8", 20, .int64, true, none⟩,
    ⟨"sessions_killed", "int8", 20, .int64, true, none⟩,
    ⟨"stats_reset", "timestamptz", 1184, .timestampTZ [], true, none⟩]⟩,
   ⟨"pg_stat_database_conflicts", "v", [
    ⟨"datid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"datname", "name", 19, .name, true, some .c⟩,
    ⟨"confl_tablespace", "int8", 20, .int64, true, none⟩,
    ⟨"confl_lock", "int8", 20, .int64, true, none⟩,
    ⟨"confl_snapshot", "int8", 20, .int64, true, none⟩,
    ⟨"confl_bufferpin", "int8", 20, .int64, true, none⟩,
    ⟨"confl_deadlock", "int8", 20, .int64, true, none⟩,
    ⟨"confl_active_logicalslot", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_stat_gssapi", "v", [
    ⟨"pid", "int4", 23, .int32, true, none⟩,
    ⟨"gss_authenticated", "bool", 16, .bool, true, none⟩,
    ⟨"principal", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"encrypted", "bool", 16, .bool, true, none⟩,
    ⟨"credentials_delegated", "bool", 16, .bool, true, none⟩]⟩,
   ⟨"pg_stat_io", "v", [
    ⟨"backend_type", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"object", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"context", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"reads", "int8", 20, .int64, true, none⟩,
    ⟨"read_time", "float8", 701, .doublePrecision, true, none⟩,
    ⟨"writes", "int8", 20, .int64, true, none⟩,
    ⟨"write_time", "float8", 701, .doublePrecision, true, none⟩,
    ⟨"writebacks", "int8", 20, .int64, true, none⟩,
    ⟨"writeback_time", "float8", 701, .doublePrecision, true, none⟩,
    ⟨"extends", "int8", 20, .int64, true, none⟩,
    ⟨"extend_time", "float8", 701, .doublePrecision, true, none⟩,
    ⟨"op_bytes", "int8", 20, .int64, true, none⟩,
    ⟨"hits", "int8", 20, .int64, true, none⟩,
    ⟨"evictions", "int8", 20, .int64, true, none⟩,
    ⟨"reuses", "int8", 20, .int64, true, none⟩,
    ⟨"fsyncs", "int8", 20, .int64, true, none⟩,
    ⟨"fsync_time", "float8", 701, .doublePrecision, true, none⟩,
    ⟨"stats_reset", "timestamptz", 1184, .timestampTZ [], true, none⟩]⟩,
   ⟨"pg_stat_progress_analyze", "v", [
    ⟨"pid", "int4", 23, .int32, true, none⟩,
    ⟨"datid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"datname", "name", 19, .name, true, some .c⟩,
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"phase", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"sample_blks_total", "int8", 20, .int64, true, none⟩,
    ⟨"sample_blks_scanned", "int8", 20, .int64, true, none⟩,
    ⟨"ext_stats_total", "int8", 20, .int64, true, none⟩,
    ⟨"ext_stats_computed", "int8", 20, .int64, true, none⟩,
    ⟨"child_tables_total", "int8", 20, .int64, true, none⟩,
    ⟨"child_tables_done", "int8", 20, .int64, true, none⟩,
    ⟨"current_child_table_relid", "oid", 26, .catalogAtom .oid, true, none⟩]⟩,
   ⟨"pg_stat_progress_basebackup", "v", [
    ⟨"pid", "int4", 23, .int32, true, none⟩,
    ⟨"phase", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"backup_total", "int8", 20, .int64, true, none⟩,
    ⟨"backup_streamed", "int8", 20, .int64, true, none⟩,
    ⟨"tablespaces_total", "int8", 20, .int64, true, none⟩,
    ⟨"tablespaces_streamed", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_stat_progress_cluster", "v", [
    ⟨"pid", "int4", 23, .int32, true, none⟩,
    ⟨"datid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"datname", "name", 19, .name, true, some .c⟩,
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"command", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"phase", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"cluster_index_relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"heap_tuples_scanned", "int8", 20, .int64, true, none⟩,
    ⟨"heap_tuples_written", "int8", 20, .int64, true, none⟩,
    ⟨"heap_blks_total", "int8", 20, .int64, true, none⟩,
    ⟨"heap_blks_scanned", "int8", 20, .int64, true, none⟩,
    ⟨"index_rebuild_count", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_stat_progress_copy", "v", [
    ⟨"pid", "int4", 23, .int32, true, none⟩,
    ⟨"datid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"datname", "name", 19, .name, true, some .c⟩,
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"command", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"type", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"bytes_processed", "int8", 20, .int64, true, none⟩,
    ⟨"bytes_total", "int8", 20, .int64, true, none⟩,
    ⟨"tuples_processed", "int8", 20, .int64, true, none⟩,
    ⟨"tuples_excluded", "int8", 20, .int64, true, none⟩]⟩]

private def part7 : List Descriptor :=
  [⟨"pg_stat_progress_create_index", "v", [
    ⟨"pid", "int4", 23, .int32, true, none⟩,
    ⟨"datid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"datname", "name", 19, .name, true, some .c⟩,
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"index_relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"command", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"phase", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"lockers_total", "int8", 20, .int64, true, none⟩,
    ⟨"lockers_done", "int8", 20, .int64, true, none⟩,
    ⟨"current_locker_pid", "int8", 20, .int64, true, none⟩,
    ⟨"blocks_total", "int8", 20, .int64, true, none⟩,
    ⟨"blocks_done", "int8", 20, .int64, true, none⟩,
    ⟨"tuples_total", "int8", 20, .int64, true, none⟩,
    ⟨"tuples_done", "int8", 20, .int64, true, none⟩,
    ⟨"partitions_total", "int8", 20, .int64, true, none⟩,
    ⟨"partitions_done", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_stat_progress_vacuum", "v", [
    ⟨"pid", "int4", 23, .int32, true, none⟩,
    ⟨"datid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"datname", "name", 19, .name, true, some .c⟩,
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"phase", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"heap_blks_total", "int8", 20, .int64, true, none⟩,
    ⟨"heap_blks_scanned", "int8", 20, .int64, true, none⟩,
    ⟨"heap_blks_vacuumed", "int8", 20, .int64, true, none⟩,
    ⟨"index_vacuum_count", "int8", 20, .int64, true, none⟩,
    ⟨"max_dead_tuples", "int8", 20, .int64, true, none⟩,
    ⟨"num_dead_tuples", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_stat_recovery_prefetch", "v", [
    ⟨"stats_reset", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"prefetch", "int8", 20, .int64, true, none⟩,
    ⟨"hit", "int8", 20, .int64, true, none⟩,
    ⟨"skip_init", "int8", 20, .int64, true, none⟩,
    ⟨"skip_new", "int8", 20, .int64, true, none⟩,
    ⟨"skip_fpw", "int8", 20, .int64, true, none⟩,
    ⟨"skip_rep", "int8", 20, .int64, true, none⟩,
    ⟨"wal_distance", "int4", 23, .int32, true, none⟩,
    ⟨"block_distance", "int4", 23, .int32, true, none⟩,
    ⟨"io_depth", "int4", 23, .int32, true, none⟩]⟩,
   ⟨"pg_stat_replication", "v", [
    ⟨"pid", "int4", 23, .int32, true, none⟩,
    ⟨"usesysid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"usename", "name", 19, .name, true, some .c⟩,
    ⟨"application_name", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"client_addr", "inet", 869, .catalogAtom .inet, true, none⟩,
    ⟨"client_hostname", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"client_port", "int4", 23, .int32, true, none⟩,
    ⟨"backend_start", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"backend_xmin", "xid", 28, .catalogAtom .xid, true, none⟩,
    ⟨"state", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"sent_lsn", "pg_lsn", 3220, .catalogAtom .pgLsn, true, none⟩,
    ⟨"write_lsn", "pg_lsn", 3220, .catalogAtom .pgLsn, true, none⟩,
    ⟨"flush_lsn", "pg_lsn", 3220, .catalogAtom .pgLsn, true, none⟩,
    ⟨"replay_lsn", "pg_lsn", 3220, .catalogAtom .pgLsn, true, none⟩,
    ⟨"write_lag", "interval", 1186, .interval [], true, none⟩,
    ⟨"flush_lag", "interval", 1186, .interval [], true, none⟩,
    ⟨"replay_lag", "interval", 1186, .interval [], true, none⟩,
    ⟨"sync_priority", "int4", 23, .int32, true, none⟩,
    ⟨"sync_state", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"reply_time", "timestamptz", 1184, .timestampTZ [], true, none⟩]⟩,
   ⟨"pg_stat_replication_slots", "v", [
    ⟨"slot_name", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"spill_txns", "int8", 20, .int64, true, none⟩,
    ⟨"spill_count", "int8", 20, .int64, true, none⟩,
    ⟨"spill_bytes", "int8", 20, .int64, true, none⟩,
    ⟨"stream_txns", "int8", 20, .int64, true, none⟩,
    ⟨"stream_count", "int8", 20, .int64, true, none⟩,
    ⟨"stream_bytes", "int8", 20, .int64, true, none⟩,
    ⟨"total_txns", "int8", 20, .int64, true, none⟩,
    ⟨"total_bytes", "int8", 20, .int64, true, none⟩,
    ⟨"stats_reset", "timestamptz", 1184, .timestampTZ [], true, none⟩]⟩,
   ⟨"pg_stat_slru", "v", [
    ⟨"name", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"blks_zeroed", "int8", 20, .int64, true, none⟩,
    ⟨"blks_hit", "int8", 20, .int64, true, none⟩,
    ⟨"blks_read", "int8", 20, .int64, true, none⟩,
    ⟨"blks_written", "int8", 20, .int64, true, none⟩,
    ⟨"blks_exists", "int8", 20, .int64, true, none⟩,
    ⟨"flushes", "int8", 20, .int64, true, none⟩,
    ⟨"truncates", "int8", 20, .int64, true, none⟩,
    ⟨"stats_reset", "timestamptz", 1184, .timestampTZ [], true, none⟩]⟩,
   ⟨"pg_stat_ssl", "v", [
    ⟨"pid", "int4", 23, .int32, true, none⟩,
    ⟨"ssl", "bool", 16, .bool, true, none⟩,
    ⟨"version", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"cipher", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"bits", "int4", 23, .int32, true, none⟩,
    ⟨"client_dn", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"client_serial", "numeric", 1700, .numeric [], true, none⟩,
    ⟨"issuer_dn", "text", 25, .text, true, some .databaseDefault⟩]⟩,
   ⟨"pg_stat_subscription", "v", [
    ⟨"subid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"subname", "name", 19, .name, true, some .c⟩,
    ⟨"pid", "int4", 23, .int32, true, none⟩,
    ⟨"leader_pid", "int4", 23, .int32, true, none⟩,
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"received_lsn", "pg_lsn", 3220, .catalogAtom .pgLsn, true, none⟩,
    ⟨"last_msg_send_time", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"last_msg_receipt_time", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"latest_end_lsn", "pg_lsn", 3220, .catalogAtom .pgLsn, true, none⟩,
    ⟨"latest_end_time", "timestamptz", 1184, .timestampTZ [], true, none⟩]⟩,
   ⟨"pg_stat_subscription_stats", "v", [
    ⟨"subid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"subname", "name", 19, .name, true, some .c⟩,
    ⟨"apply_error_count", "int8", 20, .int64, true, none⟩,
    ⟨"sync_error_count", "int8", 20, .int64, true, none⟩,
    ⟨"stats_reset", "timestamptz", 1184, .timestampTZ [], true, none⟩]⟩,
   ⟨"pg_stat_sys_indexes", "v", [
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"indexrelid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"relname", "name", 19, .name, true, some .c⟩,
    ⟨"indexrelname", "name", 19, .name, true, some .c⟩,
    ⟨"idx_scan", "int8", 20, .int64, true, none⟩,
    ⟨"last_idx_scan", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"idx_tup_read", "int8", 20, .int64, true, none⟩,
    ⟨"idx_tup_fetch", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_stat_sys_tables", "v", [
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"relname", "name", 19, .name, true, some .c⟩,
    ⟨"seq_scan", "int8", 20, .int64, true, none⟩,
    ⟨"last_seq_scan", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"seq_tup_read", "int8", 20, .int64, true, none⟩,
    ⟨"idx_scan", "int8", 20, .int64, true, none⟩,
    ⟨"last_idx_scan", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"idx_tup_fetch", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_ins", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_upd", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_del", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_hot_upd", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_newpage_upd", "int8", 20, .int64, true, none⟩,
    ⟨"n_live_tup", "int8", 20, .int64, true, none⟩,
    ⟨"n_dead_tup", "int8", 20, .int64, true, none⟩,
    ⟨"n_mod_since_analyze", "int8", 20, .int64, true, none⟩,
    ⟨"n_ins_since_vacuum", "int8", 20, .int64, true, none⟩,
    ⟨"last_vacuum", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"last_autovacuum", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"last_analyze", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"last_autoanalyze", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"vacuum_count", "int8", 20, .int64, true, none⟩,
    ⟨"autovacuum_count", "int8", 20, .int64, true, none⟩,
    ⟨"analyze_count", "int8", 20, .int64, true, none⟩,
    ⟨"autoanalyze_count", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_stat_user_functions", "v", [
    ⟨"funcid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"funcname", "name", 19, .name, true, some .c⟩,
    ⟨"calls", "int8", 20, .int64, true, none⟩,
    ⟨"total_time", "float8", 701, .doublePrecision, true, none⟩,
    ⟨"self_time", "float8", 701, .doublePrecision, true, none⟩]⟩]

private def part8 : List Descriptor :=
  [⟨"pg_stat_user_indexes", "v", [
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"indexrelid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"relname", "name", 19, .name, true, some .c⟩,
    ⟨"indexrelname", "name", 19, .name, true, some .c⟩,
    ⟨"idx_scan", "int8", 20, .int64, true, none⟩,
    ⟨"last_idx_scan", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"idx_tup_read", "int8", 20, .int64, true, none⟩,
    ⟨"idx_tup_fetch", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_stat_user_tables", "v", [
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"relname", "name", 19, .name, true, some .c⟩,
    ⟨"seq_scan", "int8", 20, .int64, true, none⟩,
    ⟨"last_seq_scan", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"seq_tup_read", "int8", 20, .int64, true, none⟩,
    ⟨"idx_scan", "int8", 20, .int64, true, none⟩,
    ⟨"last_idx_scan", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"idx_tup_fetch", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_ins", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_upd", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_del", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_hot_upd", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_newpage_upd", "int8", 20, .int64, true, none⟩,
    ⟨"n_live_tup", "int8", 20, .int64, true, none⟩,
    ⟨"n_dead_tup", "int8", 20, .int64, true, none⟩,
    ⟨"n_mod_since_analyze", "int8", 20, .int64, true, none⟩,
    ⟨"n_ins_since_vacuum", "int8", 20, .int64, true, none⟩,
    ⟨"last_vacuum", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"last_autovacuum", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"last_analyze", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"last_autoanalyze", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"vacuum_count", "int8", 20, .int64, true, none⟩,
    ⟨"autovacuum_count", "int8", 20, .int64, true, none⟩,
    ⟨"analyze_count", "int8", 20, .int64, true, none⟩,
    ⟨"autoanalyze_count", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_stat_wal", "v", [
    ⟨"wal_records", "int8", 20, .int64, true, none⟩,
    ⟨"wal_fpi", "int8", 20, .int64, true, none⟩,
    ⟨"wal_bytes", "numeric", 1700, .numeric [], true, none⟩,
    ⟨"wal_buffers_full", "int8", 20, .int64, true, none⟩,
    ⟨"wal_write", "int8", 20, .int64, true, none⟩,
    ⟨"wal_sync", "int8", 20, .int64, true, none⟩,
    ⟨"wal_write_time", "float8", 701, .doublePrecision, true, none⟩,
    ⟨"wal_sync_time", "float8", 701, .doublePrecision, true, none⟩,
    ⟨"stats_reset", "timestamptz", 1184, .timestampTZ [], true, none⟩]⟩,
   ⟨"pg_stat_wal_receiver", "v", [
    ⟨"pid", "int4", 23, .int32, true, none⟩,
    ⟨"status", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"receive_start_lsn", "pg_lsn", 3220, .catalogAtom .pgLsn, true, none⟩,
    ⟨"receive_start_tli", "int4", 23, .int32, true, none⟩,
    ⟨"written_lsn", "pg_lsn", 3220, .catalogAtom .pgLsn, true, none⟩,
    ⟨"flushed_lsn", "pg_lsn", 3220, .catalogAtom .pgLsn, true, none⟩,
    ⟨"received_tli", "int4", 23, .int32, true, none⟩,
    ⟨"last_msg_send_time", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"last_msg_receipt_time", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"latest_end_lsn", "pg_lsn", 3220, .catalogAtom .pgLsn, true, none⟩,
    ⟨"latest_end_time", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"slot_name", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"sender_host", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"sender_port", "int4", 23, .int32, true, none⟩,
    ⟨"conninfo", "text", 25, .text, true, some .databaseDefault⟩]⟩,
   ⟨"pg_stat_xact_all_tables", "v", [
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"relname", "name", 19, .name, true, some .c⟩,
    ⟨"seq_scan", "int8", 20, .int64, true, none⟩,
    ⟨"seq_tup_read", "int8", 20, .int64, true, none⟩,
    ⟨"idx_scan", "int8", 20, .int64, true, none⟩,
    ⟨"idx_tup_fetch", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_ins", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_upd", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_del", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_hot_upd", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_newpage_upd", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_stat_xact_sys_tables", "v", [
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"relname", "name", 19, .name, true, some .c⟩,
    ⟨"seq_scan", "int8", 20, .int64, true, none⟩,
    ⟨"seq_tup_read", "int8", 20, .int64, true, none⟩,
    ⟨"idx_scan", "int8", 20, .int64, true, none⟩,
    ⟨"idx_tup_fetch", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_ins", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_upd", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_del", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_hot_upd", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_newpage_upd", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_stat_xact_user_functions", "v", [
    ⟨"funcid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"funcname", "name", 19, .name, true, some .c⟩,
    ⟨"calls", "int8", 20, .int64, true, none⟩,
    ⟨"total_time", "float8", 701, .doublePrecision, true, none⟩,
    ⟨"self_time", "float8", 701, .doublePrecision, true, none⟩]⟩,
   ⟨"pg_stat_xact_user_tables", "v", [
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"relname", "name", 19, .name, true, some .c⟩,
    ⟨"seq_scan", "int8", 20, .int64, true, none⟩,
    ⟨"seq_tup_read", "int8", 20, .int64, true, none⟩,
    ⟨"idx_scan", "int8", 20, .int64, true, none⟩,
    ⟨"idx_tup_fetch", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_ins", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_upd", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_del", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_hot_upd", "int8", 20, .int64, true, none⟩,
    ⟨"n_tup_newpage_upd", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_statio_all_indexes", "v", [
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"indexrelid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"relname", "name", 19, .name, true, some .c⟩,
    ⟨"indexrelname", "name", 19, .name, true, some .c⟩,
    ⟨"idx_blks_read", "int8", 20, .int64, true, none⟩,
    ⟨"idx_blks_hit", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_statio_all_sequences", "v", [
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"relname", "name", 19, .name, true, some .c⟩,
    ⟨"blks_read", "int8", 20, .int64, true, none⟩,
    ⟨"blks_hit", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_statio_all_tables", "v", [
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"relname", "name", 19, .name, true, some .c⟩,
    ⟨"heap_blks_read", "int8", 20, .int64, true, none⟩,
    ⟨"heap_blks_hit", "int8", 20, .int64, true, none⟩,
    ⟨"idx_blks_read", "int8", 20, .int64, true, none⟩,
    ⟨"idx_blks_hit", "int8", 20, .int64, true, none⟩,
    ⟨"toast_blks_read", "int8", 20, .int64, true, none⟩,
    ⟨"toast_blks_hit", "int8", 20, .int64, true, none⟩,
    ⟨"tidx_blks_read", "int8", 20, .int64, true, none⟩,
    ⟨"tidx_blks_hit", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_statio_sys_indexes", "v", [
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"indexrelid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"relname", "name", 19, .name, true, some .c⟩,
    ⟨"indexrelname", "name", 19, .name, true, some .c⟩,
    ⟨"idx_blks_read", "int8", 20, .int64, true, none⟩,
    ⟨"idx_blks_hit", "int8", 20, .int64, true, none⟩]⟩]

private def part9 : List Descriptor :=
  [⟨"pg_statio_sys_sequences", "v", [
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"relname", "name", 19, .name, true, some .c⟩,
    ⟨"blks_read", "int8", 20, .int64, true, none⟩,
    ⟨"blks_hit", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_statio_sys_tables", "v", [
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"relname", "name", 19, .name, true, some .c⟩,
    ⟨"heap_blks_read", "int8", 20, .int64, true, none⟩,
    ⟨"heap_blks_hit", "int8", 20, .int64, true, none⟩,
    ⟨"idx_blks_read", "int8", 20, .int64, true, none⟩,
    ⟨"idx_blks_hit", "int8", 20, .int64, true, none⟩,
    ⟨"toast_blks_read", "int8", 20, .int64, true, none⟩,
    ⟨"toast_blks_hit", "int8", 20, .int64, true, none⟩,
    ⟨"tidx_blks_read", "int8", 20, .int64, true, none⟩,
    ⟨"tidx_blks_hit", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_statio_user_indexes", "v", [
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"indexrelid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"relname", "name", 19, .name, true, some .c⟩,
    ⟨"indexrelname", "name", 19, .name, true, some .c⟩,
    ⟨"idx_blks_read", "int8", 20, .int64, true, none⟩,
    ⟨"idx_blks_hit", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_statio_user_sequences", "v", [
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"relname", "name", 19, .name, true, some .c⟩,
    ⟨"blks_read", "int8", 20, .int64, true, none⟩,
    ⟨"blks_hit", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_statio_user_tables", "v", [
    ⟨"relid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"relname", "name", 19, .name, true, some .c⟩,
    ⟨"heap_blks_read", "int8", 20, .int64, true, none⟩,
    ⟨"heap_blks_hit", "int8", 20, .int64, true, none⟩,
    ⟨"idx_blks_read", "int8", 20, .int64, true, none⟩,
    ⟨"idx_blks_hit", "int8", 20, .int64, true, none⟩,
    ⟨"toast_blks_read", "int8", 20, .int64, true, none⟩,
    ⟨"toast_blks_hit", "int8", 20, .int64, true, none⟩,
    ⟨"tidx_blks_read", "int8", 20, .int64, true, none⟩,
    ⟨"tidx_blks_hit", "int8", 20, .int64, true, none⟩]⟩,
   ⟨"pg_statistic", "r", [
    ⟨"starelid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"staattnum", "int2", 21, .smallInt, false, none⟩,
    ⟨"stainherit", "bool", 16, .bool, false, none⟩,
    ⟨"stanullfrac", "float4", 700, .real, false, none⟩,
    ⟨"stawidth", "int4", 23, .int32, false, none⟩,
    ⟨"stadistinct", "float4", 700, .real, false, none⟩,
    ⟨"stakind1", "int2", 21, .smallInt, false, none⟩,
    ⟨"stakind2", "int2", 21, .smallInt, false, none⟩,
    ⟨"stakind3", "int2", 21, .smallInt, false, none⟩,
    ⟨"stakind4", "int2", 21, .smallInt, false, none⟩,
    ⟨"stakind5", "int2", 21, .smallInt, false, none⟩,
    ⟨"staop1", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"staop2", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"staop3", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"staop4", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"staop5", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"stacoll1", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"stacoll2", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"stacoll3", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"stacoll4", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"stacoll5", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"stanumbers1", "_float4", 1021, .array .real, true, none⟩,
    ⟨"stanumbers2", "_float4", 1021, .array .real, true, none⟩,
    ⟨"stanumbers3", "_float4", 1021, .array .real, true, none⟩,
    ⟨"stanumbers4", "_float4", 1021, .array .real, true, none⟩,
    ⟨"stanumbers5", "_float4", 1021, .array .real, true, none⟩,
    ⟨"stavalues1", "anyarray", 2277, .catalogAtom .anyarray, true, none⟩,
    ⟨"stavalues2", "anyarray", 2277, .catalogAtom .anyarray, true, none⟩,
    ⟨"stavalues3", "anyarray", 2277, .catalogAtom .anyarray, true, none⟩,
    ⟨"stavalues4", "anyarray", 2277, .catalogAtom .anyarray, true, none⟩,
    ⟨"stavalues5", "anyarray", 2277, .catalogAtom .anyarray, true, none⟩]⟩,
   ⟨"pg_statistic_ext", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"stxrelid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"stxname", "name", 19, .name, false, some .c⟩,
    ⟨"stxnamespace", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"stxowner", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"stxstattarget", "int4", 23, .int32, false, none⟩,
    ⟨"stxkeys", "int2vector", 22, .catalogAtom .int2vector, false, none⟩,
    ⟨"stxkind", "_char", 1002, .array (.catalogAtom .internalChar), false, none⟩,
    ⟨"stxexprs", "pg_node_tree", 194, .catalogAtom .nodeTree, true, some .c⟩]⟩,
   ⟨"pg_statistic_ext_data", "r", [
    ⟨"stxoid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"stxdinherit", "bool", 16, .bool, false, none⟩,
    ⟨"stxdndistinct", "pg_ndistinct", 3361, .catalogAtom .pgNdistinct, true, some .c⟩,
    ⟨"stxddependencies", "pg_dependencies", 3402, .catalogAtom .pgDependencies, true, some .c⟩,
    ⟨"stxdmcv", "pg_mcv_list", 5017, .catalogAtom .pgMcvList, true, some .c⟩,
    ⟨"stxdexpr", "_pg_statistic", 10028, .array (.catalogAtom .pgStatistic), true, none⟩]⟩,
   ⟨"pg_stats", "v", [
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"tablename", "name", 19, .name, true, some .c⟩,
    ⟨"attname", "name", 19, .name, true, some .c⟩,
    ⟨"inherited", "bool", 16, .bool, true, none⟩,
    ⟨"null_frac", "float4", 700, .real, true, none⟩,
    ⟨"avg_width", "int4", 23, .int32, true, none⟩,
    ⟨"n_distinct", "float4", 700, .real, true, none⟩,
    ⟨"most_common_vals", "anyarray", 2277, .catalogAtom .anyarray, true, none⟩,
    ⟨"most_common_freqs", "_float4", 1021, .array .real, true, none⟩,
    ⟨"histogram_bounds", "anyarray", 2277, .catalogAtom .anyarray, true, none⟩,
    ⟨"correlation", "float4", 700, .real, true, none⟩,
    ⟨"most_common_elems", "anyarray", 2277, .catalogAtom .anyarray, true, none⟩,
    ⟨"most_common_elem_freqs", "_float4", 1021, .array .real, true, none⟩,
    ⟨"elem_count_histogram", "_float4", 1021, .array .real, true, none⟩]⟩,
   ⟨"pg_stats_ext", "v", [
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"tablename", "name", 19, .name, true, some .c⟩,
    ⟨"statistics_schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"statistics_name", "name", 19, .name, true, some .c⟩,
    ⟨"statistics_owner", "name", 19, .name, true, some .c⟩,
    ⟨"attnames", "_name", 1003, .array .name, true, some .c⟩,
    ⟨"exprs", "_text", 1009, .array .text, true, some .databaseDefault⟩,
    ⟨"kinds", "_char", 1002, .array (.catalogAtom .internalChar), true, none⟩,
    ⟨"inherited", "bool", 16, .bool, true, none⟩,
    ⟨"n_distinct", "pg_ndistinct", 3361, .catalogAtom .pgNdistinct, true, some .c⟩,
    ⟨"dependencies", "pg_dependencies", 3402, .catalogAtom .pgDependencies, true, some .c⟩,
    ⟨"most_common_vals", "_text", 1009, .array .text, true, some .databaseDefault⟩,
    ⟨"most_common_val_nulls", "_bool", 1000, .array .bool, true, none⟩,
    ⟨"most_common_freqs", "_float8", 1022, .array .doublePrecision, true, none⟩,
    ⟨"most_common_base_freqs", "_float8", 1022, .array .doublePrecision, true, none⟩]⟩,
   ⟨"pg_stats_ext_exprs", "v", [
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"tablename", "name", 19, .name, true, some .c⟩,
    ⟨"statistics_schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"statistics_name", "name", 19, .name, true, some .c⟩,
    ⟨"statistics_owner", "name", 19, .name, true, some .c⟩,
    ⟨"expr", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"inherited", "bool", 16, .bool, true, none⟩,
    ⟨"null_frac", "float4", 700, .real, true, none⟩,
    ⟨"avg_width", "int4", 23, .int32, true, none⟩,
    ⟨"n_distinct", "float4", 700, .real, true, none⟩,
    ⟨"most_common_vals", "anyarray", 2277, .catalogAtom .anyarray, true, none⟩,
    ⟨"most_common_freqs", "_float4", 1021, .array .real, true, none⟩,
    ⟨"histogram_bounds", "anyarray", 2277, .catalogAtom .anyarray, true, none⟩,
    ⟨"correlation", "float4", 700, .real, true, none⟩,
    ⟨"most_common_elems", "anyarray", 2277, .catalogAtom .anyarray, true, none⟩,
    ⟨"most_common_elem_freqs", "_float4", 1021, .array .real, true, none⟩,
    ⟨"elem_count_histogram", "_float4", 1021, .array .real, true, none⟩]⟩,
   ⟨"pg_subscription", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"subdbid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"subskiplsn", "pg_lsn", 3220, .catalogAtom .pgLsn, false, none⟩,
    ⟨"subname", "name", 19, .name, false, some .c⟩,
    ⟨"subowner", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"subenabled", "bool", 16, .bool, false, none⟩,
    ⟨"subbinary", "bool", 16, .bool, false, none⟩,
    ⟨"substream", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"subtwophasestate", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"subdisableonerr", "bool", 16, .bool, false, none⟩,
    ⟨"subpasswordrequired", "bool", 16, .bool, false, none⟩,
    ⟨"subrunasowner", "bool", 16, .bool, false, none⟩,
    ⟨"subconninfo", "text", 25, .text, false, some .c⟩,
    ⟨"subslotname", "name", 19, .name, true, some .c⟩,
    ⟨"subsynccommit", "text", 25, .text, false, some .c⟩,
    ⟨"subpublications", "_text", 1009, .array .text, false, some .c⟩,
    ⟨"suborigin", "text", 25, .text, true, some .c⟩]⟩]

private def part10 : List Descriptor :=
  [⟨"pg_subscription_rel", "r", [
    ⟨"srsubid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"srrelid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"srsubstate", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"srsublsn", "pg_lsn", 3220, .catalogAtom .pgLsn, true, none⟩]⟩,
   ⟨"pg_tables", "v", [
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"tablename", "name", 19, .name, true, some .c⟩,
    ⟨"tableowner", "name", 19, .name, true, some .c⟩,
    ⟨"tablespace", "name", 19, .name, true, some .c⟩,
    ⟨"hasindexes", "bool", 16, .bool, true, none⟩,
    ⟨"hasrules", "bool", 16, .bool, true, none⟩,
    ⟨"hastriggers", "bool", 16, .bool, true, none⟩,
    ⟨"rowsecurity", "bool", 16, .bool, true, none⟩]⟩,
   ⟨"pg_tablespace", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"spcname", "name", 19, .name, false, some .c⟩,
    ⟨"spcowner", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"spcacl", "_aclitem", 1034, .array (.catalogAtom .aclitem), true, none⟩,
    ⟨"spcoptions", "_text", 1009, .array .text, true, some .c⟩]⟩,
   ⟨"pg_timezone_abbrevs", "v", [
    ⟨"abbrev", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"utc_offset", "interval", 1186, .interval [], true, none⟩,
    ⟨"is_dst", "bool", 16, .bool, true, none⟩]⟩,
   ⟨"pg_timezone_names", "v", [
    ⟨"name", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"abbrev", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"utc_offset", "interval", 1186, .interval [], true, none⟩,
    ⟨"is_dst", "bool", 16, .bool, true, none⟩]⟩,
   ⟨"pg_transform", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"trftype", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"trflang", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"trffromsql", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"trftosql", "regproc", 24, .catalogAtom .regproc, false, none⟩]⟩,
   ⟨"pg_trigger", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"tgrelid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"tgparentid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"tgname", "name", 19, .name, false, some .c⟩,
    ⟨"tgfoid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"tgtype", "int2", 21, .smallInt, false, none⟩,
    ⟨"tgenabled", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"tgisinternal", "bool", 16, .bool, false, none⟩,
    ⟨"tgconstrrelid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"tgconstrindid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"tgconstraint", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"tgdeferrable", "bool", 16, .bool, false, none⟩,
    ⟨"tginitdeferred", "bool", 16, .bool, false, none⟩,
    ⟨"tgnargs", "int2", 21, .smallInt, false, none⟩,
    ⟨"tgattr", "int2vector", 22, .catalogAtom .int2vector, false, none⟩,
    ⟨"tgargs", "bytea", 17, .bytea, false, none⟩,
    ⟨"tgqual", "pg_node_tree", 194, .catalogAtom .nodeTree, true, some .c⟩,
    ⟨"tgoldtable", "name", 19, .name, true, some .c⟩,
    ⟨"tgnewtable", "name", 19, .name, true, some .c⟩]⟩,
   ⟨"pg_ts_config", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"cfgname", "name", 19, .name, false, some .c⟩,
    ⟨"cfgnamespace", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"cfgowner", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"cfgparser", "oid", 26, .catalogAtom .oid, false, none⟩]⟩,
   ⟨"pg_ts_config_map", "r", [
    ⟨"mapcfg", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"maptokentype", "int4", 23, .int32, false, none⟩,
    ⟨"mapseqno", "int4", 23, .int32, false, none⟩,
    ⟨"mapdict", "oid", 26, .catalogAtom .oid, false, none⟩]⟩,
   ⟨"pg_ts_dict", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"dictname", "name", 19, .name, false, some .c⟩,
    ⟨"dictnamespace", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"dictowner", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"dicttemplate", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"dictinitoption", "text", 25, .text, true, some .c⟩]⟩,
   ⟨"pg_ts_parser", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"prsname", "name", 19, .name, false, some .c⟩,
    ⟨"prsnamespace", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"prsstart", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"prstoken", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"prsend", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"prsheadline", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"prslextype", "regproc", 24, .catalogAtom .regproc, false, none⟩]⟩,
   ⟨"pg_ts_template", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"tmplname", "name", 19, .name, false, some .c⟩,
    ⟨"tmplnamespace", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"tmplinit", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"tmpllexize", "regproc", 24, .catalogAtom .regproc, false, none⟩]⟩]

private def part11 : List Descriptor :=
  [⟨"pg_type", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"typname", "name", 19, .name, false, some .c⟩,
    ⟨"typnamespace", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"typowner", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"typlen", "int2", 21, .smallInt, false, none⟩,
    ⟨"typbyval", "bool", 16, .bool, false, none⟩,
    ⟨"typtype", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"typcategory", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"typispreferred", "bool", 16, .bool, false, none⟩,
    ⟨"typisdefined", "bool", 16, .bool, false, none⟩,
    ⟨"typdelim", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"typrelid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"typsubscript", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"typelem", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"typarray", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"typinput", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"typoutput", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"typreceive", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"typsend", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"typmodin", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"typmodout", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"typanalyze", "regproc", 24, .catalogAtom .regproc, false, none⟩,
    ⟨"typalign", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"typstorage", "char", 18, .catalogAtom .internalChar, false, none⟩,
    ⟨"typnotnull", "bool", 16, .bool, false, none⟩,
    ⟨"typbasetype", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"typtypmod", "int4", 23, .int32, false, none⟩,
    ⟨"typndims", "int4", 23, .int32, false, none⟩,
    ⟨"typcollation", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"typdefaultbin", "pg_node_tree", 194, .catalogAtom .nodeTree, true, some .c⟩,
    ⟨"typdefault", "text", 25, .text, true, some .c⟩,
    ⟨"typacl", "_aclitem", 1034, .array (.catalogAtom .aclitem), true, none⟩]⟩,
   ⟨"pg_user", "v", [
    ⟨"usename", "name", 19, .name, true, some .c⟩,
    ⟨"usesysid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"usecreatedb", "bool", 16, .bool, true, none⟩,
    ⟨"usesuper", "bool", 16, .bool, true, none⟩,
    ⟨"userepl", "bool", 16, .bool, true, none⟩,
    ⟨"usebypassrls", "bool", 16, .bool, true, none⟩,
    ⟨"passwd", "text", 25, .text, true, some .databaseDefault⟩,
    ⟨"valuntil", "timestamptz", 1184, .timestampTZ [], true, none⟩,
    ⟨"useconfig", "_text", 1009, .array .text, true, some .c⟩]⟩,
   ⟨"pg_user_mapping", "r", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"umuser", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"umserver", "oid", 26, .catalogAtom .oid, false, none⟩,
    ⟨"umoptions", "_text", 1009, .array .text, true, some .c⟩]⟩,
   ⟨"pg_user_mappings", "v", [
    ⟨"umid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"srvid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"srvname", "name", 19, .name, true, some .c⟩,
    ⟨"umuser", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"usename", "name", 19, .name, true, some .c⟩,
    ⟨"umoptions", "_text", 1009, .array .text, true, some .c⟩]⟩,
   ⟨"pg_views", "v", [
    ⟨"schemaname", "name", 19, .name, true, some .c⟩,
    ⟨"viewname", "name", 19, .name, true, some .c⟩,
    ⟨"viewowner", "name", 19, .name, true, some .c⟩,
    ⟨"definition", "text", 25, .text, true, some .databaseDefault⟩]⟩]

def descriptors : List Descriptor :=
  [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11].flatten

private def info0 : List Descriptor :=
  [⟨"_pg_foreign_data_wrappers", "v", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"fdwowner", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"fdwoptions", "_text", 1009, .array .text, true, some .c⟩,
    ⟨"foreign_data_wrapper_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_data_wrapper_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"authorization_identifier", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_data_wrapper_language", "character_data", 13327, .varchar [], true, some .c⟩]⟩,
   ⟨"_pg_foreign_servers", "v", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"srvoptions", "_text", 1009, .array .text, true, some .c⟩,
    ⟨"foreign_server_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_server_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_data_wrapper_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_data_wrapper_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_server_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"foreign_server_version", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"authorization_identifier", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"_pg_foreign_table_columns", "v", [
    ⟨"nspname", "name", 19, .name, true, some .c⟩,
    ⟨"relname", "name", 19, .name, true, some .c⟩,
    ⟨"attname", "name", 19, .name, true, some .c⟩,
    ⟨"attfdwoptions", "_text", 1009, .array .text, true, some .c⟩]⟩,
   ⟨"_pg_foreign_tables", "v", [
    ⟨"foreign_table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"ftoptions", "_text", 1009, .array .text, true, some .c⟩,
    ⟨"foreign_server_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_server_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"authorization_identifier", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"_pg_user_mappings", "v", [
    ⟨"oid", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"umoptions", "_text", 1009, .array .text, true, some .c⟩,
    ⟨"umuser", "oid", 26, .catalogAtom .oid, true, none⟩,
    ⟨"authorization_identifier", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_server_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_server_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"srvowner", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"administrable_role_authorizations", "v", [
    ⟨"grantee", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"role_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"is_grantable", "yes_or_no", 13337, .varchar [3], true, some .c⟩]⟩,
   ⟨"applicable_roles", "v", [
    ⟨"grantee", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"role_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"is_grantable", "yes_or_no", 13337, .varchar [3], true, some .c⟩]⟩,
   ⟨"attributes", "v", [
    ⟨"udt_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"attribute_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"ordinal_position", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"attribute_default", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_nullable", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"data_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"character_maximum_length", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"character_octet_length", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"character_set_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"character_set_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"character_set_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"numeric_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"numeric_precision_radix", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"numeric_scale", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"datetime_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"interval_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"interval_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"attribute_udt_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"attribute_udt_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"attribute_udt_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"scope_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"scope_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"scope_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"maximum_cardinality", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"dtd_identifier", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"is_derived_reference_attribute", "yes_or_no", 13337, .varchar [3], true, some .c⟩]⟩,
   ⟨"character_sets", "v", [
    ⟨"character_set_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"character_set_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"character_set_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"character_repertoire", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"form_of_use", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"default_collate_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"default_collate_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"default_collate_name", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"check_constraint_routine_usage", "v", [
    ⟨"constraint_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"constraint_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"constraint_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_name", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"check_constraints", "v", [
    ⟨"constraint_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"constraint_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"constraint_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"check_clause", "character_data", 13327, .varchar [], true, some .c⟩]⟩,
   ⟨"collation_character_set_applicability", "v", [
    ⟨"collation_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"character_set_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"character_set_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"character_set_name", "sql_identifier", 13329, .name, true, some .c⟩]⟩]

private def info1 : List Descriptor :=
  [⟨"collations", "v", [
    ⟨"collation_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"pad_attribute", "character_data", 13327, .varchar [], true, some .c⟩]⟩,
   ⟨"column_column_usage", "v", [
    ⟨"table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"column_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"dependent_column", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"column_domain_usage", "v", [
    ⟨"domain_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"domain_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"domain_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"column_name", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"column_options", "v", [
    ⟨"table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"column_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"option_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"option_value", "character_data", 13327, .varchar [], true, some .c⟩]⟩,
   ⟨"column_privileges", "v", [
    ⟨"grantor", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"grantee", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"column_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"privilege_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_grantable", "yes_or_no", 13337, .varchar [3], true, some .c⟩]⟩,
   ⟨"column_udt_usage", "v", [
    ⟨"udt_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"column_name", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"columns", "v", [
    ⟨"table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"column_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"ordinal_position", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"column_default", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_nullable", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"data_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"character_maximum_length", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"character_octet_length", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"numeric_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"numeric_precision_radix", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"numeric_scale", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"datetime_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"interval_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"interval_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"character_set_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"character_set_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"character_set_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"domain_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"domain_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"domain_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"scope_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"scope_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"scope_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"maximum_cardinality", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"dtd_identifier", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"is_self_referencing", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"is_identity", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"identity_generation", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"identity_start", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"identity_increment", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"identity_maximum", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"identity_minimum", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"identity_cycle", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"is_generated", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"generation_expression", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_updatable", "yes_or_no", 13337, .varchar [3], true, some .c⟩]⟩,
   ⟨"constraint_column_usage", "v", [
    ⟨"table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"column_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"constraint_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"constraint_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"constraint_name", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"constraint_table_usage", "v", [
    ⟨"table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"constraint_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"constraint_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"constraint_name", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"data_type_privileges", "v", [
    ⟨"object_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"object_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"object_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"object_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"dtd_identifier", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"domain_constraints", "v", [
    ⟨"constraint_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"constraint_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"constraint_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"domain_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"domain_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"domain_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"is_deferrable", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"initially_deferred", "yes_or_no", 13337, .varchar [3], true, some .c⟩]⟩,
   ⟨"domain_udt_usage", "v", [
    ⟨"udt_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"domain_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"domain_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"domain_name", "sql_identifier", 13329, .name, true, some .c⟩]⟩]

private def info2 : List Descriptor :=
  [⟨"domains", "v", [
    ⟨"domain_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"domain_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"domain_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"data_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"character_maximum_length", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"character_octet_length", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"character_set_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"character_set_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"character_set_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"numeric_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"numeric_precision_radix", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"numeric_scale", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"datetime_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"interval_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"interval_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"domain_default", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"udt_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"scope_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"scope_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"scope_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"maximum_cardinality", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"dtd_identifier", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"element_types", "v", [
    ⟨"object_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"object_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"object_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"object_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"collection_type_identifier", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"data_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"character_maximum_length", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"character_octet_length", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"character_set_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"character_set_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"character_set_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"numeric_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"numeric_precision_radix", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"numeric_scale", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"datetime_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"interval_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"interval_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"domain_default", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"udt_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"scope_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"scope_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"scope_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"maximum_cardinality", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"dtd_identifier", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"enabled_roles", "v", [
    ⟨"role_name", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"foreign_data_wrapper_options", "v", [
    ⟨"foreign_data_wrapper_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_data_wrapper_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"option_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"option_value", "character_data", 13327, .varchar [], true, some .c⟩]⟩,
   ⟨"foreign_data_wrappers", "v", [
    ⟨"foreign_data_wrapper_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_data_wrapper_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"authorization_identifier", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"library_name", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"foreign_data_wrapper_language", "character_data", 13327, .varchar [], true, some .c⟩]⟩,
   ⟨"foreign_server_options", "v", [
    ⟨"foreign_server_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_server_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"option_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"option_value", "character_data", 13327, .varchar [], true, some .c⟩]⟩,
   ⟨"foreign_servers", "v", [
    ⟨"foreign_server_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_server_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_data_wrapper_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_data_wrapper_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_server_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"foreign_server_version", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"authorization_identifier", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"foreign_table_options", "v", [
    ⟨"foreign_table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"option_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"option_value", "character_data", 13327, .varchar [], true, some .c⟩]⟩,
   ⟨"foreign_tables", "v", [
    ⟨"foreign_table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_server_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_server_name", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"information_schema_catalog_name", "v", [
    ⟨"catalog_name", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"key_column_usage", "v", [
    ⟨"constraint_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"constraint_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"constraint_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"column_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"ordinal_position", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"position_in_unique_constraint", "cardinal_number", 13324, .int32, true, none⟩]⟩,
   ⟨"parameters", "v", [
    ⟨"specific_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"ordinal_position", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"parameter_mode", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_result", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"as_locator", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"parameter_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"data_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"character_maximum_length", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"character_octet_length", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"character_set_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"character_set_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"character_set_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"numeric_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"numeric_precision_radix", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"numeric_scale", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"datetime_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"interval_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"interval_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"udt_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"scope_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"scope_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"scope_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"maximum_cardinality", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"dtd_identifier", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"parameter_default", "character_data", 13327, .varchar [], true, some .c⟩]⟩]

private def info3 : List Descriptor :=
  [⟨"referential_constraints", "v", [
    ⟨"constraint_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"constraint_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"constraint_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"unique_constraint_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"unique_constraint_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"unique_constraint_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"match_option", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"update_rule", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"delete_rule", "character_data", 13327, .varchar [], true, some .c⟩]⟩,
   ⟨"role_column_grants", "v", [
    ⟨"grantor", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"grantee", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"column_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"privilege_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_grantable", "yes_or_no", 13337, .varchar [3], true, some .c⟩]⟩,
   ⟨"role_routine_grants", "v", [
    ⟨"grantor", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"grantee", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"privilege_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_grantable", "yes_or_no", 13337, .varchar [3], true, some .c⟩]⟩,
   ⟨"role_table_grants", "v", [
    ⟨"grantor", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"grantee", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"privilege_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_grantable", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"with_hierarchy", "yes_or_no", 13337, .varchar [3], true, some .c⟩]⟩,
   ⟨"role_udt_grants", "v", [
    ⟨"grantor", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"grantee", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"privilege_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_grantable", "yes_or_no", 13337, .varchar [3], true, some .c⟩]⟩,
   ⟨"role_usage_grants", "v", [
    ⟨"grantor", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"grantee", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"object_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"object_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"object_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"object_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"privilege_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_grantable", "yes_or_no", 13337, .varchar [3], true, some .c⟩]⟩,
   ⟨"routine_column_usage", "v", [
    ⟨"specific_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"column_name", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"routine_privileges", "v", [
    ⟨"grantor", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"grantee", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"privilege_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_grantable", "yes_or_no", 13337, .varchar [3], true, some .c⟩]⟩,
   ⟨"routine_routine_usage", "v", [
    ⟨"specific_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_name", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"routine_sequence_usage", "v", [
    ⟨"specific_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"sequence_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"sequence_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"sequence_name", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"routine_table_usage", "v", [
    ⟨"specific_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_name", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"routines", "v", [
    ⟨"specific_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"module_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"module_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"module_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"data_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"character_maximum_length", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"character_octet_length", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"character_set_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"character_set_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"character_set_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"numeric_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"numeric_precision_radix", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"numeric_scale", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"datetime_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"interval_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"interval_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"type_udt_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"type_udt_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"type_udt_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"scope_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"scope_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"scope_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"maximum_cardinality", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"dtd_identifier", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"routine_body", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"routine_definition", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"external_name", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"external_language", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"parameter_style", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_deterministic", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"sql_data_access", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_null_call", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"sql_path", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"schema_level_routine", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"max_dynamic_result_sets", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"is_user_defined_cast", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"is_implicitly_invocable", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"security_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"to_sql_specific_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"to_sql_specific_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"to_sql_specific_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"as_locator", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"created", "time_stamp", 13335, .timestampTZ [2], true, none⟩,
    ⟨"last_altered", "time_stamp", 13335, .timestampTZ [2], true, none⟩,
    ⟨"new_savepoint_level", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"is_udt_dependent", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"result_cast_from_data_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"result_cast_as_locator", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"result_cast_char_max_length", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"result_cast_char_octet_length", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"result_cast_char_set_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"result_cast_char_set_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"result_cast_char_set_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"result_cast_collation_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"result_cast_collation_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"result_cast_collation_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"result_cast_numeric_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"result_cast_numeric_precision_radix", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"result_cast_numeric_scale", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"result_cast_datetime_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"result_cast_interval_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"result_cast_interval_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"result_cast_type_udt_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"result_cast_type_udt_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"result_cast_type_udt_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"result_cast_scope_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"result_cast_scope_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"result_cast_scope_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"result_cast_maximum_cardinality", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"result_cast_dtd_identifier", "sql_identifier", 13329, .name, true, some .c⟩]⟩]

private def info4 : List Descriptor :=
  [⟨"schemata", "v", [
    ⟨"catalog_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"schema_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"schema_owner", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"default_character_set_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"default_character_set_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"default_character_set_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"sql_path", "character_data", 13327, .varchar [], true, some .c⟩]⟩,
   ⟨"sequences", "v", [
    ⟨"sequence_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"sequence_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"sequence_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"data_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"numeric_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"numeric_precision_radix", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"numeric_scale", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"start_value", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"minimum_value", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"maximum_value", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"increment", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"cycle_option", "yes_or_no", 13337, .varchar [3], true, some .c⟩]⟩,
   ⟨"sql_features", "r", [
    ⟨"feature_id", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"feature_name", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"sub_feature_id", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"sub_feature_name", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_supported", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"is_verified_by", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"comments", "character_data", 13327, .varchar [], true, some .c⟩]⟩,
   ⟨"sql_implementation_info", "r", [
    ⟨"implementation_info_id", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"implementation_info_name", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"integer_value", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"character_value", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"comments", "character_data", 13327, .varchar [], true, some .c⟩]⟩,
   ⟨"sql_parts", "r", [
    ⟨"feature_id", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"feature_name", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_supported", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"is_verified_by", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"comments", "character_data", 13327, .varchar [], true, some .c⟩]⟩,
   ⟨"sql_sizing", "r", [
    ⟨"sizing_id", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"sizing_name", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"supported_value", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"comments", "character_data", 13327, .varchar [], true, some .c⟩]⟩,
   ⟨"table_constraints", "v", [
    ⟨"constraint_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"constraint_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"constraint_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"constraint_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_deferrable", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"initially_deferred", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"enforced", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"nulls_distinct", "yes_or_no", 13337, .varchar [3], true, some .c⟩]⟩,
   ⟨"table_privileges", "v", [
    ⟨"grantor", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"grantee", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"privilege_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_grantable", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"with_hierarchy", "yes_or_no", 13337, .varchar [3], true, some .c⟩]⟩,
   ⟨"tables", "v", [
    ⟨"table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"self_referencing_column_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"reference_generation", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"user_defined_type_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"user_defined_type_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"user_defined_type_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"is_insertable_into", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"is_typed", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"commit_action", "character_data", 13327, .varchar [], true, some .c⟩]⟩,
   ⟨"transforms", "v", [
    ⟨"udt_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"group_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"transform_type", "character_data", 13327, .varchar [], true, some .c⟩]⟩,
   ⟨"triggered_update_columns", "v", [
    ⟨"trigger_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"trigger_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"trigger_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"event_object_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"event_object_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"event_object_table", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"event_object_column", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"triggers", "v", [
    ⟨"trigger_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"trigger_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"trigger_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"event_manipulation", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"event_object_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"event_object_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"event_object_table", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"action_order", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"action_condition", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"action_statement", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"action_orientation", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"action_timing", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"action_reference_old_table", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"action_reference_new_table", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"action_reference_old_row", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"action_reference_new_row", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"created", "time_stamp", 13335, .timestampTZ [2], true, none⟩]⟩]

private def info5 : List Descriptor :=
  [⟨"udt_privileges", "v", [
    ⟨"grantor", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"grantee", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"udt_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"privilege_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_grantable", "yes_or_no", 13337, .varchar [3], true, some .c⟩]⟩,
   ⟨"usage_privileges", "v", [
    ⟨"grantor", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"grantee", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"object_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"object_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"object_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"object_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"privilege_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_grantable", "yes_or_no", 13337, .varchar [3], true, some .c⟩]⟩,
   ⟨"user_defined_types", "v", [
    ⟨"user_defined_type_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"user_defined_type_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"user_defined_type_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"user_defined_type_category", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_instantiable", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"is_final", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"ordering_form", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"ordering_category", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"ordering_routine_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"ordering_routine_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"ordering_routine_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"reference_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"data_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"character_maximum_length", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"character_octet_length", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"character_set_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"character_set_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"character_set_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"collation_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"numeric_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"numeric_precision_radix", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"numeric_scale", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"datetime_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"interval_type", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"interval_precision", "cardinal_number", 13324, .int32, true, none⟩,
    ⟨"source_dtd_identifier", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"ref_dtd_identifier", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"user_mapping_options", "v", [
    ⟨"authorization_identifier", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_server_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_server_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"option_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"option_value", "character_data", 13327, .varchar [], true, some .c⟩]⟩,
   ⟨"user_mappings", "v", [
    ⟨"authorization_identifier", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_server_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"foreign_server_name", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"view_column_usage", "v", [
    ⟨"view_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"view_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"view_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"column_name", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"view_routine_usage", "v", [
    ⟨"table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"specific_name", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"view_table_usage", "v", [
    ⟨"view_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"view_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"view_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_name", "sql_identifier", 13329, .name, true, some .c⟩]⟩,
   ⟨"views", "v", [
    ⟨"table_catalog", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_schema", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"table_name", "sql_identifier", 13329, .name, true, some .c⟩,
    ⟨"view_definition", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"check_option", "character_data", 13327, .varchar [], true, some .c⟩,
    ⟨"is_updatable", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"is_insertable_into", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"is_trigger_updatable", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"is_trigger_deletable", "yes_or_no", 13337, .varchar [3], true, some .c⟩,
    ⟨"is_trigger_insertable_into", "yes_or_no", 13337, .varchar [3], true, some .c⟩]⟩]

def informationViews : List Descriptor :=
  [info0, info1, info2, info3, info4, info5].flatten

private def Descriptor.table (d : Descriptor) : CatalogTable :=
  { name := d.name, schema := some "pg_catalog", exposeUnqualified := true
    columns := d.fields.map fun f => {name := f.name, type := f.base.dataType, nullable := some f.nullable}
    columnCollations := d.fields.filterMap fun f => f.collation.map fun id => (f.name,id) }

private def catalog : Catalog :=
  let registry : PgCatalogContract.Registry := ⟨PgCatalogContract.relations⟩
  registry.catalog ++ (descriptors.filter fun d =>
    d.fields.all fun f => concreteType f.base.dataType == some f.base).map Descriptor.table

/-- This is a dispatch filter only. SELECT and aggregate checking still
resolve all names, including aliases, join sides and CTE shadowing. -/
private def mentionsExtra : Nat → Advanced.From → Bool
  | 0, _ => false
  | _+1, .table n _ _ ns =>
    ns.all (· == "pg_catalog") && descriptors.any (·.name == n)
  | fuel+1, .decorated src .. => mentionsExtra fuel src
  | fuel+1, .join _ lhs rhs _ => mentionsExtra fuel lhs || mentionsExtra fuel rhs
  | _, _ => false

private def handles (q : Advanced.Query) : Bool :=
  PgCatalogContract.handles [] q || match q.body with
  | .select s => s.source.any (mentionsExtra 1024)
  | _ => false

inductive Certificate (q : Advanced.Query) where
  | ordinary (c : SelectContract.Certificate .basicV37 catalog [] q)
  | aggregate (c : AggregateContract.Certificate .basicV37 catalog [] q)
  | nested (c : NestedAggregateContract.Certificate .basicV37 catalog [] q)
  | projectSet (c : SetReturningContract.Certificate .basicV37 catalog [] q)

def Certificate.output {q : Advanced.Query} : Certificate q → List OutputColumn
  | .ordinary c => c.output
  | .aggregate c => c.output
  | .nested c => c.output
  | .projectSet c => c.output

/-- The only exported decisions are successes. A missing table, column or
signature can be an incomplete snapshot and cannot imply a SQLSTATE. -/
def certify? (q : Advanced.Query) : Option (Certificate q) := do
  guard (q.locking.isEmpty && handles q)
  let _ ← (RenderContract.inspectQuery q).toOption
  if SetReturningContract.handles q then
    return .projectSet (← (SetReturningContract.check 1024 .basicV37 catalog [] q).toOption)
  if AggregateContract.handles q then
    if let .ok c := AggregateContract.check .basicV37 catalog [] q 1024 then
      return .aggregate c
    return .nested (← (NestedAggregateContract.check .basicV37 catalog [] q 1024).toOption)
  match checkQuery .basicV37 catalog [] q 1024 with
  | .ok c => return .ordinary c
  | .error (.unsupported d) =>
    guard (d.code == "aggregate" || d.code == "group_by")
    return .nested (← (NestedAggregateContract.check .basicV37 catalog [] q 1024).toOption)
  | _ => none

/-- regtype invokes the SQL type grammar. Do not infer absence for an
unquoted keyword, including SQL type aliases which are not pg_type names.
This vocabulary is independently checked against pg_get_keywords(). -/
private def typeKeywords : List String :=
  ["abort", "absent", "absolute", "access", "action", "add", "admin", "after", "aggregate", "all",
   "also", "alter", "always", "analyse", "analyze", "and", "any", "array", "as", "asc",
   "asensitive", "assertion", "assignment", "asymmetric", "at", "atomic", "attach", "attribute",
   "authorization", "backward", "before", "begin", "between", "bigint", "binary", "bit", "boolean",
   "both", "breadth", "by", "cache", "call", "called", "cascade", "cascaded", "case", "cast",
   "catalog", "chain", "char", "character", "characteristics", "check", "checkpoint", "class",
   "close", "cluster", "coalesce", "collate", "collation", "column", "columns", "comment",
   "comments", "commit", "committed", "compression", "concurrently", "configuration", "conflict",
   "connection", "constraint", "constraints", "content", "continue", "conversion", "copy", "cost",
   "create", "cross", "csv", "cube", "current", "current_catalog", "current_date", "current_role",
   "current_schema", "current_time", "current_timestamp", "current_user", "cursor", "cycle", "data",
   "database", "day", "deallocate", "dec", "decimal", "declare", "default", "defaults",
   "deferrable", "deferred", "definer", "delete", "delimiter", "delimiters", "depends", "depth",
   "desc", "detach", "dictionary", "disable", "discard", "distinct", "do", "document", "domain",
   "double", "drop", "each", "else", "enable", "encoding", "encrypted", "end", "enum", "escape",
   "event", "except", "exclude", "excluding", "exclusive", "execute", "exists", "explain",
   "expression", "extension", "external", "extract", "false", "family", "fetch", "filter",
   "finalize", "first", "float", "following", "for", "force", "foreign", "format", "forward",
   "freeze", "from", "full", "function", "functions", "generated", "global", "grant", "granted",
   "greatest", "group", "grouping", "groups", "handler", "having", "header", "hold", "hour",
   "identity", "if", "ilike", "immediate", "immutable", "implicit", "import", "in", "include",
   "including", "increment", "indent", "index", "indexes", "inherit", "inherits", "initially",
   "inline", "inner", "inout", "input", "insensitive", "insert", "instead", "int", "integer",
   "intersect", "interval", "into", "invoker", "is", "isnull", "isolation", "join", "json",
   "json_array", "json_arrayagg", "json_object", "json_objectagg", "key", "keys", "label",
   "language", "large", "last", "lateral", "leading", "leakproof", "least", "left", "level", "like",
   "limit", "listen", "load", "local", "localtime", "localtimestamp", "location", "lock", "locked",
   "logged", "mapping", "match", "matched", "materialized", "maxvalue", "merge", "method", "minute",
   "minvalue", "mode", "month", "move", "name", "names", "national", "natural", "nchar", "new",
   "next", "nfc", "nfd", "nfkc", "nfkd", "no", "none", "normalize", "normalized", "not", "nothing",
   "notify", "notnull", "nowait", "null", "nullif", "nulls", "numeric", "object", "of", "off",
   "offset", "oids", "old", "on", "only", "operator", "option", "options", "or", "order",
   "ordinality", "others", "out", "outer", "over", "overlaps", "overlay", "overriding", "owned",
   "owner", "parallel", "parameter", "parser", "partial", "partition", "passing", "password",
   "placing", "plans", "policy", "position", "preceding", "precision", "prepare", "prepared",
   "preserve", "primary", "prior", "privileges", "procedural", "procedure", "procedures", "program",
   "publication", "quote", "range", "read", "real", "reassign", "recheck", "recursive", "ref",
   "references", "referencing", "refresh", "reindex", "relative", "release", "rename", "repeatable",
   "replace", "replica", "reset", "restart", "restrict", "return", "returning", "returns", "revoke",
   "right", "role", "rollback", "rollup", "routine", "routines", "row", "rows", "rule", "savepoint",
   "scalar", "schema", "schemas", "scroll", "search", "second", "security", "select", "sequence",
   "sequences", "serializable", "server", "session", "session_user", "set", "setof", "sets",
   "share", "show", "similar", "simple", "skip", "smallint", "snapshot", "some", "sql", "stable",
   "standalone", "start", "statement", "statistics", "stdin", "stdout", "storage", "stored",
   "strict", "strip", "subscription", "substring", "support", "symmetric", "sysid", "system",
   "system_user", "table", "tables", "tablesample", "tablespace", "temp", "template", "temporary",
   "text", "then", "ties", "time", "timestamp", "to", "trailing", "transaction", "transform",
   "treat", "trigger", "trim", "true", "truncate", "trusted", "type", "types", "uescape",
   "unbounded", "uncommitted", "unencrypted", "union", "unique", "unknown", "unlisten", "unlogged",
   "until", "update", "user", "using", "vacuum", "valid", "validate", "validator", "value",
   "values", "varchar", "variadic", "varying", "verbose", "version", "view", "views", "volatile",
   "when", "where", "whitespace", "window", "with", "within", "without", "work", "wrapper", "write",
   "xml", "xmlattributes", "xmlconcat", "xmlelement", "xmlexists", "xmlforest", "xmlnamespaces",
   "xmlparse", "xmlpi", "xmlroot", "xmlserialize", "xmltable", "year", "yes", "zone"]

private def bareName (n : String) : Bool :=
  TableNamespace.idOK n && n.toList.head?.any (fun c => c.isAlpha || c == '_') &&
    n.toList.all (fun c => c.toNat < 128 && (c.isAlphanum || c == '_'))

/- The generic checker consumes declarations, whose type names have a public
inverse. Catalog pseudo-types are result identities only. Bind complete physical
rows directly here, then check a separate, closed expression fragment. -/
private def registered : List Descriptor :=
  (PgCatalogContract.relations.map fun r => ⟨r.name,r.kind,r.fields⟩) ++ descriptors

private def stockTable (n : Name) (alias : Option Name) (ns : Option Name) : Option Scope := do
  guard (ns.all (· == "pg_catalog") && alias.all TableNamespace.idOK)
  let d ← registered.find? (·.name == n)
  let columns := d.fields.map fun f => OutputColumn.mk f.name ⟨f.base,f.nullable⟩ f.collation
  return Scope.ofTable ⟨some "pg_catalog",n⟩ alias columns

private def oidTypes : List CatalogAtom :=
  [.oid,.regclass,.regtype,.regrole,.regnamespace,.regproc,.regprocedure,
   .regoperator,.regoper,.regcollation,.regconfig,.regdictionary]

private def oidLike : ScalarType → Bool
  | .catalogAtom a => oidTypes.contains a
  | _ => false

/-- Uniqueness of each regproc input is checked against pg_proc. The full
routine name inventory alone does not prove a name is unambiguous. -/
private def uniqueRoutines : List String :=
  ["array_in","array_out","array_recv","array_send","array_subscript_handler",
   "raw_array_subscript_handler","range_typanalyze","array_typanalyze"]

/-- The spelling of a type input is itself SQL syntax. Only plain names from
the stock namespace, verified aliases and the corresponding array forms
are admitted. The native gate checks each accepted array pairing. -/
private def typeInput (raw : String) : Bool := Id.run do
  let array := raw.endsWith "[]"
  let path := (if array then (raw.dropEnd 2).toString else raw).splitOn "."
  unless path.all bareName do return false
  let n ← match path.map String.toLower with
    | [n] => pure n
    | ["pg_catalog",n] => pure n
    | _ => return false
  if !array && path.length == 1 &&
      ["boolean","int","integer","bigint","smallint","text","name","numeric","oid","xml"].contains n then
    return true
  return !typeKeywords.contains n && catalogNames.contains n &&
    (!array || catalogNames.contains ("_" ++ n))

private def nameInput (id : CatalogAtom) (raw : String) : Bool :=
  if id == .regtype then typeInput raw else
    bareName raw && (let n := raw.toLower
      match id with
      | .regclass => relationNames.contains n
      | .regproc => uniqueRoutines.contains n
      | .regrole => roleNames.contains n
      | .regnamespace => schemas.contains n
      | _ => false)

private def logPosition : Advanced.Expr → Bool
  | .literal (.text s) =>
    match s.splitOn "/" with
    | [a,b] => [a,b].all fun v => !v.isEmpty && v.length ≤ 8 && v.toList.all fun c =>
      c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
    | _ => false
  | _ => false

private def value (t : ScalarType) (nullable := false) : OutputColumn :=
  ⟨"",⟨t,nullable⟩,t.defaultCollation⟩

private def convert (e : Advanced.Expr) (x : OutputColumn) : DataType → Option OutputColumn
  | ⟨.named ns n,[]⟩ => do
    guard (ns.all (· == "pg_catalog"))
    if n == "char" then
      let .literal (.text s) := e | none
      guard (s.utf8ByteSize ≤ 1)
      return value (.catalogAtom .internalChar)
    let id ← oidTypes.find? (·.name == n)
    if let .literal (.text raw) := e then
      guard (nameInput id raw)
    else
      guard (x.type.base == .catalogAtom .oid || x.type.base == .catalogAtom id ||
        (id == .oid && oidLike x.type.base) || (id == .regclass && x.type.base == .name))
    return value (.catalogAtom id) x.type.nullable
  | ⟨.bit,[w]⟩ => do
    guard (0 < w && w ≤ 64 && (x.type.base == .int32 || x.type.base == .int64))
    return value (.bit [w]) x.type.nullable
  | ⟨.name,[]⟩ => do
    guard (x.type.base == .text)
    return value .name x.type.nullable
  | ⟨.text,[]⟩ => do
    guard (oidLike x.type.base || x.type.base == .name || x.type.base == .text)
    return value .text x.type.nullable
  | ⟨.array (.named ns "regtype"),[]⟩ => do
    guard (ns.all (· == "pg_catalog") && x.type.base == .catalogAtom .oidvector)
    return value (.array (.catalogAtom .regtype)) x.type.nullable
  | _ => none

private def intType (t : ScalarType) := [.smallInt,.int32,.int64].contains t

private def textLiteral : Advanced.Expr → Bool
  | .literal (.text _) => true
  | _ => false

private def character (t : ScalarType) :=
  t == .catalogAtom .internalChar || t == .name || t == .text

private def comparison (a b : Advanced.Expr) (x y : ScalarType) : Bool :=
  (oidLike x && (oidLike y || intType y)) || (oidLike y && intType x) ||
  (intType x && intType y) || (x == y && (character x || x == .bool || x == .catalogAtom .pgLsn)) ||
  (x == .catalogAtom .pgLsn && logPosition b) || (y == .catalogAtom .pgLsn && logPosition a) ||
  (x == .numeric [] && intType y) || (y == .numeric [] && intType x) ||
  (x.isBitString && x == y) ||
  (x == .text && y == .name) || (x == .name && y == .text) ||
  (character x && textLiteral b) || (character y && textLiteral a)

private def comparisonOp (op : BinOp) : Bool := [.eq,.ne,.lt,.le,.gt,.ge].contains op

private def callable (n : Name) (args : List Advanced.Expr) (ts : List ScalarType) :
    Option ScalarType := do
  let oid := ScalarType.catalogAtom .oid
  let reg := ScalarType.catalogAtom .regclass
  if ["has_table_privilege","has_server_privilege","has_foreign_data_wrapper_privilege"].contains n then
    match ts with
    | [x,.text] => guard (x == oid || x == .text)
    | [u,x,.text] =>
      guard ((u == oid || u == .name || args.head?.any textLiteral) && (x == oid || x == .text))
    | _ => none
    return .bool
  match n,ts with
  | "has_parameter_privilege",[.catalogAtom .oid,.text,.text] => return .bool
  | "pg_backend_pid",[] => return .int32
  | "pg_identify_object",[x,y,.int32] | "pg_identify_object_as_address",[x,y,.int32] =>
    guard (oidLike x && oidLike y)
    return .catalogAtom .anonymousRecord
  | "regexp_replace",[.text,.text,.text] | "regexp_replace",[.text,.text,.text,.text] =>
    return .text
  | "current_database",[] | "getdatabaseencoding",[] => return .name
  | "version",[] => return .text
  | "pg_my_temp_schema",[] => return oid
  | "hash_aclitem",[.catalogAtom .aclitem] => return .int32
  | "hash_aclitem_extended",[.catalogAtom .aclitem,t] =>
    guard (intType t)
    return .int64
  | "pg_char_to_encoding",[t] =>
    guard (t == .name || args.head?.any textLiteral)
    return .int32
  | "to_json",[.catalogAtom .anyarray] => return .json
  | "string_to_array",[.catalogAtom .nodeTree,.text] => return .array .text
  | "pg_wal_lsn_diff",[x,y] =>
    guard ((x == .catalogAtom .pgLsn || args.head?.any logPosition) &&
      (y == .catalogAtom .pgLsn || args[1]?.any logPosition))
    return .numeric []
  | "pg_indexam_has_property",[.catalogAtom .oid,.text] => return .bool
  | "pg_index_has_property",[x,.text] | "pg_index_column_has_property",[x,.int32,.text] =>
    guard (x == oid || x == reg)
    return .bool
  | "pg_log_backend_memory_contexts",[.int32] => return .bool
  | "array_ndims",[.catalogAtom .anyarray] => return .int32
  | "pg_get_expr",[.catalogAtom .nodeTree,t] | "pg_get_expr",[.catalogAtom .nodeTree,t,.bool] =>
    guard (t == oid)
    return .text
  | "format_type",[.catalogAtom .oid,.int32] => return .text
  | "pg_filenode_relation",[.catalogAtom .oid,.catalogAtom .oid] => return reg
  | "pg_describe_object",[x,y,.int32] =>
    guard (oidLike x && oidLike y)
    return .text
  | "pg_get_indexdef",[.catalogAtom .oid,.int32,.bool] => return .text
  | "obj_description",[x,y] | "shobj_description",[x,y] =>
    guard (oidLike x && (y == .name || args[1]?.any textLiteral))
    return .text
  | "pg_get_constraintdef",[x,.bool] | "pg_get_ruledef",[x,.bool] | "pg_get_triggerdef",[x,.bool] =>
    guard (oidLike x)
    return .text
  | _,[x] =>
    guard (oidLike x)
    match n with
    | "obj_description" | "pg_get_indexdef" | "pg_get_constraintdef" | "pg_get_ruledef"
    | "pg_get_triggerdef" | "pg_get_statisticsobjdef" | "pg_tablespace_location" => return .text
    | "pg_get_userbyid" => return .name
    | "amvalidate" | "pg_statistics_obj_is_visible" => return .bool
    | "lo_unlink" => return .int32
    | "pg_stat_reset_subscription_stats" => return .catalogAtom .voidResult
    | "pg_relation_size" | "pg_relation_filenode" =>
      guard (x == oid || x == reg)
      return if n == "pg_relation_size" then .int64 else oid
    | _ => none
  | _,_ => none

/-- A child is accepted only when it binds independently of outer names. -/
private def childRow (q : Advanced.Query) : Option (List OutputColumn) := do
  guard (q.ctes.isEmpty && !q.recursive && q.locking.isEmpty)
  let .select s := q.body | none
  let some (.table n a [] ns) := s.source | none
  let _ ← stockTable n a ns
  return (← (checkQuery .basicV37 catalog [] q 256).toOption).output

/-- One correlated level with a single local table. Unqualified names use
the nearest level containing that column. A local range alias independently
shadows a same-named outer relation. Neither level is a star expansion. -/
private def nestedScope (outer : Scope) (src : Advanced.From) : Option Scope := do
  let .table n a [] ns := src | none
  let inner ← stockTable n a ns
  let ranges := outer.relations.filter fun r => !inner.relations.any (·.name == r.name)
  let cols := outer.output.filter fun c => !inner.output.any (·.name == c.name)
  return ⟨inner.relations ++ ranges, inner.output ++ cols,none⟩

private def nestedValue (infer : Scope → Advanced.Expr → Option OutputColumn)
    (outer : Scope) (q : Advanced.Query) : Option OutputColumn := do
  let ⟨.select ⟨[.expression e alias],some src,w,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  guard (alias.all TableNamespace.idOK)
  let inner ← nestedScope outer src
  if let some cond := w then
    guard ((infer inner cond).any (·.type.base == .bool))
  if e == .countAll then return value .int64
  if e matches .literal (.text _) then return value .text
  infer inner e

private def typedArray (n : Name) (xs : List Advanced.Expr) : Bool :=
  !xs.isEmpty && (n == "regclass" || n == "regtype") && xs.all fun e => match e with
    | .literal (.text raw) => nameInput (if n == "regclass" then .regclass else .regtype) raw
    | _ => false

private def stockExpr : Nat → Scope → Advanced.Expr → Option OutputColumn
  | 0,_,_ => none
  | fuel+1,scope,e => do
    let visit := stockExpr fuel scope
    match e with
    | .column q name ns => do
      if name == "tableoid" || name == "ctid" then
        let [r] := scope.relations | none
        guard (q.all (fun n => r.matches n ns) && (q.isSome || ns.isNone))
        let identity ← r.origin.base?
        guard (registered.any fun d => d.name == identity.name && d.kind == "r")
        return value (.catalogAtom (if name == "tableoid" then .oid else .tid)) r.nullable
      guard (q.isSome || scope.relations.length == 1 ||
        !["xmin","xmax","cmin","cmax"].contains name)
      let [x] := (scope.columns q ns).filter (·.name == name) | none
      return x
    | .literal (.text _) => return value .text
    | .literal (.bool _) => return value .bool
    | .literal (.int _) | .unary .neg (.literal (.int _)) | .contextValue .currentUser =>
      let c ← (checkStoredItems 64 .basicV37 scope [.expression e]).toOption
      c.output.head?
    | .cast a t => convert a (← visit a) t
    | .coalesce [a,.literal (.int i)] =>
      guard (i ≤ 2147483647 && (← visit a).type.base == .catalogAtom .oid)
      return value (.catalogAtom .oid)
    | .pgScalar (.booleanTest ..) [a] =>
      guard ((← visit a).type.base == .bool)
      return value .bool
    | .concat (.literal (.text _)) a =>
      let t ← visit a
      guard (t.type.base == .name || oidLike t.type.base)
      return value .text t.type.nullable
    | .caseExpr none [(c,a)] (some b) =>
      guard ((← visit c).type.base == .bool)
      let x ← visit a
      let y ← visit b
      guard (x.type.base == y.type.base && x.collation == y.collation &&
        (x.type.base == .text || x.type.base == .catalogAtom .internalChar))
      return {x with type := {x.type with nullable := x.type.nullable || y.type.nullable}}
    | .quantifiedComparison _ _ a (.cast (.array xs) ⟨.array (.named ns n),[]⟩) =>
      let x ← visit a
      guard (ns.all (· == "pg_catalog") && oidLike x.type.base && typedArray n xs)
      return value .bool x.type.nullable
    | .isNull a _ =>
      let _ ← visit a
      return value .bool
    | .unary .not a =>
      let x ← visit a
      guard (x.type.base == .bool)
      return x
    | .distinctFrom a b _ =>
      guard (comparison a b (← visit a).type.base (← visit b).type.base)
      return value .bool
    | .binary op a b =>
      let x ← visit a
      let y ← visit b
      let l := x.type.base
      let r := y.type.base
      let nullable := x.type.nullable || y.type.nullable
      if op == .and || op == .or then
        guard (l == .bool && r == .bool)
      else if op == .add && l == .int64 && intType r then
        return value .int64 nullable
      else
        guard (comparisonOp op && comparison a b l r)
      return value .bool nullable
    | .pattern a (.literal (.text _)) _ | .regex a (.literal (.text _)) _ _ =>
      let x ← visit a
      guard (x.type.base == .name || x.type.base == .text)
      return value .bool x.type.nullable
    | .inList a xs =>
      let x ← visit a
      guard (!xs.isEmpty && character x.type.base && xs.all textLiteral)
      return value .bool x.type.nullable
    | .subscript a [.index (.literal (.int i))] =>
      guard (0 ≤ i && i ≤ 2147483647)
      match (← visit a).type.base with
      | .catalogAtom .oidvector => return value (.catalogAtom .oid) true
      | .catalogAtom .int2vector => return value .smallInt true
      | .array .text => return value .text true
      | .array (.catalogAtom .aclitem) => return value (.catalogAtom .aclitem) true
      | _ => none
    | .call path args =>
      let n ← builtinName path
      let ts ← args.mapM visit
      let result ← callable n args (ts.map (·.type.base))
      return value result true
    | .scalarQuery q =>
      let x ← nestedValue (stockExpr fuel) scope q <|> (do
        let [x] ← childRow q | none
        pure x)
      return nullableColumn x
    | .exists q =>
      let _ ← nestedValue (stockExpr fuel) scope q
      return value .bool
    | .inQuery a q =>
      let l ← visit a
      let r ← nestedValue (stockExpr fuel) scope q
      guard (oidLike l.type.base && oidLike r.type.base)
      return value .bool (l.type.nullable || r.type.nullable)
    | _ => none

private def predicate (scope : Scope) (expr : Advanced.Expr) : Bool :=
  (stockExpr 96 scope expr).any (·.type.base == .bool)

/-- Only an exact, implicitly lateral argument can import an OUT row.
These schemas are verified against proallargtypes and proargnames. -/
private def lateral (left : Scope) (path : List Name) (args : List Advanced.Expr)
    (alias : Option Name) : Option Scope := do
  guard (alias.all TableNamespace.idOK)
  let n ← builtinName path
  let fields : List (Name × ScalarType) ← match n,args with
    | "pg_identify_object",_ => do
      let value ← stockExpr 64 left (.call path args)
      guard (value.type.base == .catalogAtom .anonymousRecord)
      pure [("type",.text),("schema",.text),("name",.text),("identity",.text)]
    | "pg_identify_object_as_address",_ => do
      let value ← stockExpr 64 left (.call path args)
      guard (value.type.base == .catalogAtom .anonymousRecord)
      pure [("type",.text),("object_names",.array .text),("object_args",.array .text)]
    | "pg_get_object_address",[a,b,c] => do
      let ts ← [a,b,c].mapM (stockExpr 64 left)
      guard (ts.map (·.type.base) == [.text,.array .text,.array .text])
      pure [("classid",.catalogAtom .oid),("objid",.catalogAtom .oid),("objsubid",.int32)]
    | "pg_get_indexdef",_ => do
      let value ← stockExpr 64 left (.call path args)
      guard (value.type.base == .text)
      pure [(alias.getD n,.text)]
    | "pg_mcv_list_items",[e] => do
      let value ← stockExpr 64 left e
      guard (value.type.base == .catalogAtom .pgMcvList)
      pure [("index",.int32),("values",.array .text),("nulls",.array .bool),
            ("frequency",.doublePrecision),("base_frequency",.doublePrecision)]
    | _,_ => none
  let cols := fields.map fun (nm,t) => OutputColumn.mk nm ⟨t,true⟩ t.defaultCollation
  return Scope.ofFunction (alias.getD n) alias.isSome cols

private def sortable (c : OutputColumn) : Bool :=
  oidLike c.type.base || c.type.base.orderable

private def ordered (scope : Scope) (output : List OutputColumn) (distinct : Bool)
    (order : Advanced.OrderBy) : Bool := Id.run do
  let .basic _ := order.direction | return false
  match sortSyntax order.expr with
  | .integer k => return k > 0 && output[k.toNat - 1]?.any sortable
  | .expression =>
    if let .column none name none := order.expr then
      match output.filter (·.name == name) with
      | [x] => return sortable x
      | [] => pure ()
      | _ => return false
    if distinct then return false
    if let .row [.pgScalar (.recordStar [n]) []] := order.expr then
      return (scope.matchingRelations n).length == 1
    if let .collate e path := order.expr then
      return (path == ["C"] || path == ["pg_catalog","C"]) &&
        (stockExpr 96 scope e).any (fun c => sortable c && c.type.base.collatable)
    return (stockExpr 96 scope order.expr).any sortable
  | _ => return false

private def project (scope : Scope) : Advanced.SelectItem → Option (List OutputColumn)
  | .expression (.fieldSelect (.call path [a]) field) alias => do
    guard (builtinName path == some "ts_token_type" && alias.all TableNamespace.idOK &&
      (stockExpr 64 scope a).any (·.type.base == .catalogAtom .oid))
    let t ← match field with
      | "tokid" => some ScalarType.int32
      | "alias" | "description" => some ScalarType.text
      | _ => none
    return [⟨alias.getD field,⟨t,true⟩,t.defaultCollation⟩]
  | .all q ns => do
    guard (wildcardBound scope q ns)
    return scope.starColumns q ns
  | .expression e alias => do
    guard (alias.all TableNamespace.idOK && (alias.isSome || !labelNeedsSubquery e))
    if let .collate a path := e then
      guard (path == ["C"] || path == ["pg_catalog","C"])
      let x ← stockExpr 96 scope a
      guard (x.type.base == .text || x.type.base == .name)
      return [{x with name := outputName e alias, collation := some .c}]
    let c ← stockExpr 96 scope e
    return [{c with name := outputName e alias}]

/-- Coercion of a literal text[] argument is checked at parse time.
The object kind and object address are interpreted only during execution. -/
private def nameArray (raw : String) : Bool :=
  raw.startsWith "{" && raw.endsWith "}" &&
    (raw == "{}" || (((raw.drop 1).dropEnd 1).toString.splitOn ",").all bareName)

private def stockScope : Nat → Advanced.From → Option Scope
  | 0,_ => none
  | _+1,.rangeFunction (.call p [.literal (.text _),.literal (.text a),.literal (.text b)]) alias [] _ false => do
    guard (builtinName p == some "pg_get_object_address" && alias.all TableNamespace.idOK &&
      nameArray a && nameArray b)
    return Scope.ofFunction (alias.getD "pg_get_object_address") alias.isSome [
      ⟨"classid",⟨.catalogAtom .oid,true⟩,none⟩,⟨"objid",⟨.catalogAtom .oid,true⟩,none⟩,
      ⟨"objsubid",⟨.int32,true⟩,none⟩]
  | _+1,.table n alias [] ns => stockTable n alias ns
  | fuel+1,.derived q alias names false => do
    guard (TableNamespace.idOK alias && names.all TableNamespace.idOK)
    let bind (cols : List OutputColumn) : Option Scope := do
      guard (decide (ColumnAliasesValid names cols))
      pure (Scope.ofOutput alias (renameOutput names cols))
    if let some row := childRow q then return ← bind row
    let ⟨.select ⟨items,some src,w,[],none,distinct,[]⟩,[],false,orders,limit,offset,[],_⟩ := q | none
    let page := fun e => match e with
      | Advanced.Expr.literal (.int n) => decide (n ≤ 2147483647)
      | _ => false
    guard (offset.all page && limit.all page && (!distinct || orders.isEmpty))
    let scope ← stockScope fuel src
    guard (w.all (predicate scope))
    if let [.expression (.call path [a]) label,.expression (.column rel field ns) alias] := items then
      if builtinName path == some "unnest" then
        guard (label.all TableNamespace.idOK && alias.all TableNamespace.idOK &&
          !distinct && orders.isEmpty && (a matches .column ..) &&
          (stockExpr 64 scope a).any (·.type.base == .catalogAtom .int2vector))
        let c ← stockExpr 64 scope (.column rel field ns)
        return ← bind [⟨label.getD "unnest",⟨.smallInt,true⟩,none⟩,{c with name := alias.getD field}]
    if let [.expression (.call path [a]) name] := items then
      if builtinName path == some "pg_tablespace_databases" then
        guard (name.all TableNamespace.idOK && orders.isEmpty &&
          (stockExpr 64 scope a).any (·.type.base == .catalogAtom .oid))
        return ← bind [⟨name.getD "pg_tablespace_databases",⟨.catalogAtom .oid,true⟩,none⟩]
    let cols := (← items.mapM (project scope)).flatten
    guard (!cols.isEmpty && cols.length + orders.length ≤ 1664 && orders.all (ordered scope cols false))
    guard (!distinct || cols.all (fun c => sortable c || c.type.base == .catalogAtom .aclitem))
    bind cols
  | fuel+1,.join k l r cond => do
    let a ← stockScope fuel l
    let b ← match k,r,cond with
      | .cross,.rangeFunction (.call path [.cast x ⟨.array (.named ns "int2"),[]⟩])
          (some n) [col,ord] _ true,.none => do
        guard (builtinName path == some "unnest" && ns.all (· == "pg_catalog") &&
          [n,col,ord].all TableNamespace.idOK && (x matches .column ..) &&
          (stockExpr 64 a x).any (·.type.base == .catalogAtom .int2vector))
        pure (Scope.ofFunction n true [⟨col,⟨.smallInt,true⟩,none⟩,
          ⟨ord,⟨.int64,false⟩,none⟩])
      | .cross,.rangeFunction (.call path [.cast (.array xs) ⟨.array .text,[]⟩])
          (some n) [col,ord] _ true,.none => do
        guard (builtinName path == some "unnest" && !xs.isEmpty && xs.all textLiteral &&
          [n,col,ord].all TableNamespace.idOK)
        pure (Scope.ofFunction n true [⟨col,⟨.text,false⟩,some .databaseDefault⟩,
          ⟨ord,⟨.int64,false⟩,none⟩])
      | .cross,.rangeFunction (.call path args) alias [] _ false,.none => lateral a path args alias
      | _,_,_ => stockScope fuel r
    guard (a.relations.all fun x => b.relations.all fun y => x.name != y.name)
    match cond with
    | .none => guard (k == .cross)
    | .on expr => guard (k != .cross && predicate (a ++ b) expr)
    | _ => none
    return joinScope k a b
  | _,_ => none

private def hasChild : Nat → Advanced.Expr → Bool
  | 0,_ => false
  | _+1,.scalarQuery _ | _+1,.exists _ => true
  | fuel+1,.call _ xs => xs.any (hasChild fuel)
  | fuel+1,.binary _ a b => hasChild fuel a || hasChild fuel b
  | _,_ => false

/-- Only two nonempty signed decimal components are covered here. tidin
admits additional spellings and even accepts some trailing text. Negative
block numbers are signed-int32 aliases for the upper unsigned half. -/
private def tupleIdentifier (s : String) : Option Bool := do
  guard (s.startsWith "(" && s.endsWith ")")
  let [b,o] := ((s.drop 1).dropEnd 1).toString.splitOn "," | none
  let decimal (part : String) : Option Int := do
    let s := part.trimAsciiStart.toString
    let digits := if s.startsWith "+" || s.startsWith "-" then (s.drop 1).toString else s
    guard (!digits.isEmpty && digits.length ≤ 18 && digits.toList.all Char.isDigit)
    let k ← digits.toNat?
    return if s.startsWith "-" then -Int.ofNat k else Int.ofNat k
  let block ← decimal b
  let offset ← decimal o
  return -2147483648 ≤ block && block ≤ 4294967295 && 0 ≤ offset && offset ≤ 65535

private def aclRole (s : String) : Option String := do
  if bareName s then return s
  guard (s.length ≥ 2 && s.startsWith "\"" && s.endsWith "\"")
  let inner := ((s.drop 1).dropEnd 1).toString
  let role := inner.replace "\"\"" "\""
  guard (role.utf8ByteSize ≤ 63 && role.replace "\"" "\"\"" == inner)
  return role

/-- A single table privilege with an explicit grantor. Empty grantees are
PUBLIC, while a slash followed by an empty grantor fails after the grantee
lookup. ACL identifiers preserve case and use doubled double quotes. -/
private def aclValue (s : String) : Option (Except (String × String) CatalogAtom) := do
  let [lhs,rhs] := s.splitOn "=" | none
  let [mode,raw] := rhs.splitOn "/" | none
  guard (["r","r*","a","a*","w","w*","d","d*","x","x*","t","t*"].contains mode)
  let grantee ← aclRole lhs
  let grantor ← aclRole raw
  if !grantee.isEmpty && !roleNames.contains grantee then
    return .error ("42704",s!"No role named '{grantee}' in the initial catalog")
  if grantor.isEmpty then return .error ("22P02","A name must follow the slash in an ACL item")
  if !roleNames.contains grantor then
    return .error ("42704",s!"No role named '{grantor}' in the initial catalog")
  return .ok .aclitem

private def catalogLiterals (items : List Advanced.SelectItem) :
    Option (Except (String × String) (List OutputColumn)) := do
  guard (!items.isEmpty && items.length ≤ 1664)
  let mut output := []
  for item in items do
    let .expression (.cast a ⟨.named ns n,[]⟩) alias := item | none
    guard (ns.all (· == "pg_catalog") && alias.all TableNamespace.idOK)
    let (label,id) ← match n,a with
      | "aclitem",.literal (.text raw) => pure (n,← aclValue raw)
      | "tid",.literal (.text raw) => do
        if ← tupleIdentifier raw then pure (n,.ok CatalogAtom.tid)
        else pure (n,.error ("22P02","Tuple identifier component is out of range"))
      | "regnamespace",.call path [] => do
        guard (builtinName path == some "pg_my_temp_schema")
        pure ("pg_my_temp_schema",.ok CatalogAtom.regnamespace)
      | _,_ => none
    match id with
    | .error issue => return .error issue
    | .ok ty => output := {value (.catalogAtom ty) with name := alias.getD label} :: output
  return .ok output.reverse


/-- A paired JSON constructor, optionally containing a record-valued
range converted by row_to_json. The record name must not be shadowed
by a projected field of the same name. -/
private def jsonInput : Nat → Advanced.Expr → Bool
  | 0,_ => false
  | fuel+1,e => Id.run do
    match e with
    | .call p args =>
      unless builtinName p == some "json_build_object" && args.length ≤ 100 &&
          args.length % 2 == 0 do return false
      return args.zipIdx.all fun (a,i) =>
        if i % 2 == 0 then textLiteral a else jsonInput fuel a
    | .scalarQuery ⟨.select ⟨[.expression (.call p [.column none r none]) label],
        some (.derived q rel [] false),none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
      unless builtinName p == some "row_to_json" && r == rel &&
          label.all TableNamespace.idOK do return false
      let some s := stockScope 64 (.derived q rel [] false) | return false
      return !s.output.any (·.name == r)
    | .cast (.array xs) ⟨.array .int,[]⟩ =>
      return xs.all fun x => match x with
        | .literal (.int n) => 0 ≤ n && n ≤ 2147483647
        | _ => false
    | .literal (.bool _) | .literal (.text _) | .null => return true
    | .literal (.int n) => return 0 ≤ n && n ≤ 2147483647
    | _ => return false

/-- An ARRAY sublink may refer to both sides of its own joins and to
outer columns. Resolve local names first and admit only scalar OIDs. -/
private def withArrayQuery (scope : Scope) : Advanced.SelectItem → Option (List OutputColumn)
  | .expression (.arrayQuery q) alias => do
    guard (alias.all TableNamespace.idOK)
    let ⟨.select ⟨[.expression (.column rel n ns) label],some src,w,[],none,false,[]⟩,
        [],false,orders,none,none,[],false⟩ := q | none
    let inner ← stockScope 64 src
    let ranges := scope.relations.filter fun r => !inner.relations.any (·.name == r.name)
    let names := scope.output.filter fun c => !inner.output.any (·.name == c.name)
    let both : Scope := ⟨inner.relations ++ ranges,inner.output ++ names,none⟩
    guard (label.all TableNamespace.idOK && w.all (predicate both) && orders.length < 1664)
    let c ← stockExpr 64 inner (.column rel n ns)
    guard (c.type.base == .catalogAtom .oid && orders.all fun o =>
      (o.expr matches .column (some _) _ _) && o.direction.stock &&
      (stockExpr 64 inner o.expr).any sortable)
    return [⟨alias.getD "array",⟨.array (.catalogAtom .oid),false⟩,none⟩]
  | .expression (.column a n ns) label => project scope (.expression (.column a n ns) label)
  | _ => none


/-- Scalar columns for a catalog-to-XML projection. A vector comparison
with the empty input requires oidvectorin before array_to_string receives
the binary-coercible oid[] value. -/
private def xmlSourceColumn (s : Scope) : Advanced.SelectItem → Option OutputColumn
  | .expression e alias => do
    guard (alias.all TableNamespace.idOK)
    let field (x : Advanced.Expr) : Option OutputColumn := do
      guard (x matches .column ..)
      stockExpr 64 s x
    let c ← match e with
      | .column .. => field e
      | .cast a ⟨.numeric,[]⟩ => do
        let x ← field a
        guard (x.type.base == .real)
        pure (value (.numeric []) x.type.nullable)
      | .call p [a,.literal (.text _)] => do
        let x ← field a
        guard (builtinName p == some "array_to_string" && x.type.base == .array .text)
        pure ⟨"",⟨.text,true⟩,x.collation⟩
      | .caseExpr none [(.binary .ne a (.literal (.text "")),.call p
          [.cast b ⟨.array (.named ns "oid"),[]⟩,.literal (.text _)])] none => do
        guard (builtinName p == some "array_to_string" && ns.all (· == "pg_catalog") &&
          a == b && (← field a).type.base == .catalogAtom .oidvector)
        pure (value .text true)
      | _ => none
    return {c with name := outputName e alias}
  | _ => none

/-- One XML forest under elements with at most one aggregate wrapping
the whole child. No ungrouped column can occur outside the aggregate. -/
private def xmlDocument : Nat → Scope → Bool → Advanced.Expr → Option ScalarInput
  | 0,_,_,_ => none
  | fuel+1,scope,allowAgg,e => do
    if let .call path [child] := e then
      guard (allowAgg && builtinName path == some "xmlagg")
      let _ ← xmlDocument fuel scope false child
      return .known ⟨.catalogAtom .xml,true⟩
    let .pgScalar (.xml form) args := e | none
    let inputs ← match form,args with
      | .element _ [] 1,[child] => do pure [← xmlDocument fuel scope allowAgg child]
      | .forest _,_ => args.mapM fun x => do
        guard (x matches .column ..)
        pure (ScalarInput.known (← stockExpr 64 scope x).type)
      | _,_ => none
    let .ok sig := pgFormSelection (.xml form) inputs (args.map pgStringLiteral) (args.map pgColumnName) | none
    return .known sig.result

private def cteStar (name : Name) : Advanced.Query → Bool
  | ⟨.select ⟨[.all none none],some (.table n none [] none),none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ => n == name
  | _ => false

private def xmlSetColumn (a b : OutputColumn) : Option OutputColumn := do
  let x := a.type.base
  let y := b.type.base
  guard ((x == y && [ScalarType.name,.text,.catalogAtom .oid,.int32,.smallInt,.doublePrecision].contains x) ||
    (x == .int32 && y == .smallInt) || (x == .doublePrecision && y == .numeric []))
  guard (a.collation == b.collation || (a.collation == some .databaseDefault && b.collation == some .c))
  return ⟨a.name,⟨x,a.type.nullable || b.type.nullable⟩,b.collation⟩

/-- Compare a catalog row with a lateral XMLTABLE projection of a document
formed from that row. Names are CTE bindings, never hard-coded object names.
XPath, output conversion and row contents are execution obligations. -/
private def xmlComparison (q : Advanced.Query) : Option (List OutputColumn) := do
  let ⟨.set .except _ lhs rhs,[base,doc,rows],false,[],none,none,[],false⟩ := q | none
  guard (q.ctes.all (fun c => TableNamespace.idOK c.name && c.columns.isEmpty && c.options == {}) &&
    (q.ctes.map (·.name)).Nodup && cteStar rows.name lhs && cteStar base.name rhs)
  let _ ← (RenderContract.inspectQuery q).toOption
  let ⟨.select ⟨items,some (.table n a [] ns),w,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ := base.query | none
  let source ← stockTable n a ns
  guard (w.all (predicate source) && !items.isEmpty && items.length ≤ 1664)
  let fields ← items.mapM (xmlSourceColumn source)
  let ⟨.select ⟨[.expression expr (some label)],some (.table ref none [] none),none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ := doc.query | none
  guard (ref == base.name && TableNamespace.idOK label)
  let xml ← xmlDocument 32 (Scope.ofOutput ref fields) true expr
  let ⟨.select ⟨[.all (some rel) none],some (.join .cross (.table input none [] none)
      (.xmlTable spec [.literal (.text xpath),.column none col none] alias [] _) .none),
      none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := rows.query | none
  guard (input == doc.name && col == label && rel == alias.getD "xmltable" && rel != input &&
    spec.namespaces.isEmpty && spec.columns.length == fields.length)
  let columns := spec.columns.map fun c => match c with
    | .value key ⟨.named none "oid",[]⟩ opts => .value key ⟨.named (some "pg_catalog") "oid",[]⟩ opts
    | other => other
  let .ok table := xmlTableScope {spec with columns} [.unknown false,xml] [some xpath,none] alias [] | none
  (table.output.zip fields).mapM fun (a,b) => xmlSetColumn a b


private def analyze (q : Advanced.Query) : Option (List OutputColumn) := do
  if !q.ctes.isEmpty then return ← xmlComparison q
  guard (q.ctes.isEmpty && !q.recursive && q.locking.isEmpty && q.limit.isNone && q.offset.isNone)
  let .select s := q.body | none
  guard (s.groupBy.isEmpty && s.having.isNone && s.distinctOn.isEmpty)
  let _ ← (RenderContract.inspectQuery q).toOption
  if s.source.isNone && s.whereClause.isNone && q.orderBy.isEmpty && !s.distinct then
    if let [.expression (.call p args) alias] := s.items then
      if builtinName p == some "json_build_object" && alias.all TableNamespace.idOK &&
          jsonInput 64 (.call p args) then
        return [⟨alias.getD "json_build_object",⟨.json,false⟩,none⟩]
    if let some (.ok cols) := catalogLiterals s.items then return cols
  let scope ← match s.source with
    | some src => stockScope 64 src
    | none => do
      let [.expression e _] := s.items | none
      guard (s.whereClause.isNone && q.orderBy.isEmpty && hasChild 64 e)
      pure Scope.empty
  guard (s.whereClause.all (predicate scope))
  if let [.expression (.aggregate fn a false) alias] := s.items then
    guard ((fn == .min || fn == .max) && !s.distinct && q.orderBy.isEmpty &&
      alias.all TableNamespace.idOK && (a matches .column ..))
    guard ((stockExpr 64 scope a).any (·.type.base == .catalogAtom .anyarray))
    return [⟨alias.getD (if fn == .min then "min" else "max"),⟨.catalogAtom .anyarray,true⟩,none⟩]
  if let [.expression (.binary op .countAll (.literal (.int k))) alias] := s.items then
    guard (comparisonOp op && q.orderBy.isEmpty && alias.all TableNamespace.idOK &&
      0 ≤ k && k ≤ 2147483647)
    return [⟨alias.getD "?column?",⟨.bool,false⟩,none⟩]
  if !s.distinct && q.orderBy.isEmpty && s.items.any (· matches .expression (.arrayQuery ..) _) then
    let cols := (← s.items.mapM (withArrayQuery scope)).flatten
    guard (!cols.isEmpty && cols.length ≤ 1664)
    return cols
  let output := (← s.items.mapM (project scope)).flatten
  guard (!output.isEmpty && output.length + q.orderBy.length ≤ 1664)
  guard ((!s.distinct || output.all sortable) && q.orderBy.all (ordered scope output s.distinct))
  return output

structure StockCertificate (q : Advanced.Query) where
  output : List OutputColumn
  valid : analyze q = some output

def stockCheck? (q : Advanced.Query) : Option (StockCertificate q) :=
  match h : analyze q with
  | some out => some ⟨out,h⟩
  | none => none

def check? (q : Advanced.Query) : Option (List OutputColumn) :=
  (certify? q).map Certificate.output <|> (stockCheck? q).map StockCertificate.output

/- information_schema has SQL domains whose identity must survive a direct
projection. Keep each original type OID through name resolution and JOIN
USING. Only RowDescription uses the underlying type and domain typmod. -/
private structure InformationSource where
  ranges : List (Descriptor × Option Name)
  fields : List PgCatalogContract.Field

private def exposed (binding : Descriptor × Option Name) := binding.2.getD binding.1.name

private def infoFields (s : InformationSource) (q ns : Option Name) :
    Option (List PgCatalogContract.Field) := do
  match q with
  | none =>
    guard ns.isNone
    return s.fields
  | some n =>
    let [d] := s.ranges.filter (fun r => exposed r == n) | none
    guard (ns.all fun schema => d.2.isNone && schema == "information_schema")
    return d.1.fields

private def infoColumn (s : InformationSource) : Advanced.Expr → Option PgCatalogContract.Field
  | .column q n ns => do
    let [x] := (← infoFields s q ns).filter (·.name == n) | none
    return x
  | _ => none

private def infoString (s : InformationSource) (e : Advanced.Expr) : Bool :=
  (infoColumn s e).any (·.base.isString)

private def infoPredicate : Nat → InformationSource → Advanced.Expr → Bool
  | 0,_,_ => false
  | fuel+1,s,.binary .and a b | fuel+1,s,.binary .or a b =>
    infoPredicate fuel s a && infoPredicate fuel s b
  | _+1,s,.binary op a b =>
    comparisonOp op && ((infoString s a && textLiteral b) || (textLiteral a && infoString s b) ||
      ((infoColumn s a).any fun x => x.base.isString && (infoColumn s b).any (·.oid == x.oid)))
  | _+1,s,.pattern a (.literal (.text _)) _ | _+1,s,.regex a (.literal (.text _)) _ _ =>
    infoString s a
  | _+1,s,.pgScalar (.quantifiedOperator ⟨[],op,false⟩ _ false) [a,.array xs] =>
    ["~","!~","~*","!~*"].contains op && infoString s a && !xs.isEmpty && xs.all textLiteral
  | _+1,s,.inList a xs => infoString s a && !xs.isEmpty && xs.all textLiteral
  | _+1,s,.isNull a _ => (infoColumn s a).isSome
  | _,_,_ => false

private def infoSource : Nat → Advanced.From → Option InformationSource
  | 0,_ => none
  | _+1,.table n alias [] (some "information_schema") => do
    guard (alias.all TableNamespace.idOK)
    let d ← informationViews.find? (·.name == n)
    return ⟨[(d,alias)],d.fields⟩
  | fuel+1,.join k l r condition => do
    let a ← infoSource fuel l
    let b ← infoSource fuel r
    guard (a.ranges.all fun x => b.ranges.all fun y => exposed x != exposed y)
    let source : InformationSource := ⟨a.ranges ++ b.ranges,a.fields ++ b.fields⟩
    match k,condition with
    | .cross,.none => return source
    | .inner,.on e =>
      guard (infoPredicate 64 source e)
      return source
    | .inner,.using keys =>
      guard (!keys.isEmpty && keys.eraseDups == keys)
      let merged ← keys.mapM fun key => do
        let x ← infoColumn a (.column none key)
        let y ← infoColumn b (.column none key)
        guard (x.typname == "sql_identifier" && x.oid == y.oid && x.collation == y.collation)
        return x
      return {source with fields := merged ++ source.fields.filter (fun f => !keys.contains f.name)}
    | _,_ => none
  | _,_ => none

private def infoProjection (s : InformationSource) : Advanced.SelectItem → Option (List PgCatalogContract.Field)
  | .all q ns => infoFields s q ns
  | .expression e alias => do
    guard (alias.all TableNamespace.idOK)
    let x ← infoColumn s e
    return [{x with name := alias.getD x.name}]

private def infoOrdered (s : InformationSource) (out : List PgCatalogContract.Field)
    (order : Advanced.OrderBy) : Bool := Id.run do
  let .basic _ := order.direction | return false
  match sortSyntax order.expr with
  | .integer k => return k > 0 && out[k.toNat - 1]?.any (·.base.orderable)
  | .expression =>
    if let .column none name none := order.expr then
      match out.filter (·.name == name) with
      | [x] => return x.base.orderable
      | [] => pure ()
      | _ => return false
    match order.expr with
    | .collate e path =>
      return (path == ["C"] || path == ["pg_catalog","C"]) && infoString s e
    | .call path [e] => return builtinName path == some "lower" && infoString s e
    | e => return (infoColumn s e).any (·.base.orderable)
  | _ => return false

/-- A name cast to the information schema's sql_identifier remains a
domain column through a derived table, even when the surrounding outer
join null-extends that row. Keep its SQL type and its wire base separate. -/
private def identifierJoin (src : Advanced.From) (w : Option Advanced.Expr)
    (items : List Advanced.SelectItem) : Option (List PgCatalogContract.Field) := do
  let .join k (.derived q rel [] false) (.table n a [] ns) (.on cond) := src | none
  let ⟨.select ⟨[.expression (.cast (.column qualifier field schema)
        ⟨.named (some "information_schema") "sql_identifier",[]⟩) (some label),
        .all none none],some child,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  guard (k != .cross && [rel,label].all TableNamespace.idOK && rel != a.getD n)
  let scope ← stockScope 64 child
  let c ← stockExpr 64 scope (.column qualifier field schema)
  let rhs ← stockTable n a ns
  guard (c.type.base == .name && c.collation == some .c && scope.output.length < 1664 &&
    !(scope.output ++ rhs.output).any (·.name == label))
  let lhs := Scope.ofOutput rel ({c with name := label} :: scope.output)
  guard (predicate (lhs ++ rhs) cond)
  let both := joinScope k lhs rhs
  guard (w.all (predicate both) && !items.isEmpty && items.length ≤ 1664)
  items.mapM fun item => do
    let .expression (.column qualifier field schema) alias := item | none
    let c ← stockExpr 64 both (.column qualifier field schema)
    guard (alias.all TableNamespace.idOK && c.type.base == .name && c.collation == some .c)
    let domain := field == label
    return ⟨alias.getD field,if domain then "sql_identifier" else "name",
      if domain then 13329 else 19,.name,c.type.nullable,c.collation⟩


private def infoRead (q : Advanced.Query) : Option (List PgCatalogContract.Field) := do
  let ⟨.select ⟨items,some src,w,[],none,false,[]⟩,[],false,orders,none,none,[],false⟩ := q | none
  if orders.isEmpty then
    if let some row := identifierJoin src w items then
      let _ ← (RenderContract.inspectQuery q).toOption
      return row
  let scope ← infoSource 64 src
  let _ ← (RenderContract.inspectQuery q).toOption
  guard (w.all (infoPredicate 64 scope))
  let fields := (← items.mapM (infoProjection scope)).flatten
  guard (!fields.isEmpty && fields.length + orders.length ≤ 1664 && orders.all (infoOrdered scope fields))
  return fields

structure InformationCertificate (q : Advanced.Query) where
  fields : List PgCatalogContract.Field
  valid : infoRead q = some fields

def informationCheck? (q : Advanced.Query) : Option (InformationCertificate q) :=
  match h : infoRead q with
  | some row => some ⟨row,h⟩
  | none => none

def information? (q : Advanced.Query) : Option (List OutputColumn × List (Option Name)) := do
  let cert ← informationCheck? q
  let cols := cert.fields.map fun c => OutputColumn.mk c.name ⟨c.base,c.nullable⟩ c.collation
  let domains := cert.fields.map fun c =>
    if ["sql_identifier","character_data","yes_or_no","cardinal_number","time_stamp"].contains c.typname
      then some c.typname else none
  return (cols,domains)

private def registryFailure (e : Advanced.Expr) : Option QueryLookup.Error := do
  let .cast (.literal (.text raw)) ⟨.named ns t,[]⟩ := e | none
  guard (ns.all (· == "pg_catalog"))
  if t == "regtype" then
    let base := if raw.endsWith "[]" then (raw.dropEnd 2).toString else raw
    guard (bareName base)
    let n := base.toLower
    guard (!typeKeywords.contains n && !catalogNames.contains n)
    return .noType raw
  guard ((t == "regclass" && (raw.splitOn ".").all bareName) ||
    (bareName raw && ["regrole","regproc"].contains t))
  QueryLookup.expression 8 e

private def registryCast (t : DataType) : Bool :=
  match t with
  | ⟨.named ns n,[]⟩ =>
    ns.all (· == "pg_catalog") && ["regclass","regrole","regproc","regtype"].contains n
  | _ => false

private def knownClass : Advanced.Expr → Bool
  | .cast (.literal (.text n)) ⟨.named ns "regclass",[]⟩ =>
    ns.all (· == "pg_catalog") && bareName n && relationNames.contains n.toLower
  | _ => false

private def scalar (scope : Scope) (e : Advanced.Expr) (ty : ScalarType) : Bool :=
  (checkCompleteExpr 256 .basicV37 [] scope e).toOption.any fun c =>
    c.uses.isEmpty && c.type.any (·.base == ty)

private def oidOperand (scope : Scope) (e : Advanced.Expr) : Bool :=
  scalar scope e (.catalogAtom .oid) || knownClass e

/-- Extra successful prefixes for the catalog introspection functions.
The overload identities, input OIDs and return type are checked in the
native snapshot. Only exact arguments or regclass's binary coercion to oid
can justify passing the projection. These rules never certify the query. -/
private def introspection (scope : Scope) (path : List Name) (args : List Advanced.Expr) : Bool :=
  let oid := oidOperand scope
  match builtinName path, args with
  | some name, [x] =>
    ["pg_get_indexdef","pg_get_constraintdef","pg_get_triggerdef","pg_get_ruledef","obj_description"].contains name && oid x
  | some name, [x,.literal (.bool _)] =>
    ["pg_get_constraintdef","pg_get_triggerdef","pg_get_ruledef"].contains name && oid x
  | some "obj_description", [x,.literal (.text n)] => oid x && bareName n
  | some "pg_describe_object", [a,b,c] => oid a && oid b && scalar scope c .int32
  | _, _ => false

private def ready (scope : Scope) (e : Advanced.Expr) : Bool := Id.run do
  if (stockExpr 64 scope e).isSome then return true
  if let .ok c := checkCompleteExpr 256 .basicV37 [] scope e then return c.uses.isEmpty
  match e with
  | .caseExpr none [(.pattern a (.literal (.text _)) _,.literal (.text _))] (some b) =>
    return a == b && (stockExpr 64 scope a).any (·.type.base == .name)
  | .pgScalar (.orderedCall p [none] [sort]) [a,b] =>
    return builtinName p == some "array_agg" && sort.direction.stock &&
      (a matches .column ..) && (b matches .column ..) &&
      (stockExpr 64 scope a).any (·.type.base == .name) &&
      (stockExpr 64 scope b).any (·.type.base == .int64)
  | .cast (.cast x t) ⟨.text,[]⟩ | .cast x t => return registryCast t && oidOperand scope x
  | .call path args => return introspection scope path args
  | _ => return knownClass e

private def predicateReady : Nat → Scope → Advanced.Expr → Bool
  | 0,_,_ => false
  | fuel+1,scope,e =>
    predicate scope e || scalar scope e .bool || match e with
      | .binary .and a b => predicateReady fuel scope a && predicateReady fuel scope b
      | .binary .eq a b => oidOperand scope a && oidOperand scope b
      | _ => false

/-- A bare name may denote a whole row or a hidden system attribute. Qualified
references can also invoke function notation. Keep those cases open. -/
private def absentColumn (scope : Scope) (name : Name) : Bool :=
  TableNamespace.idOK name && !["ctid","tableoid","xmin","xmax","cmin","cmax"].contains name && !(scope.relations.any (·.name == name)) &&
    !(scope.output.any (·.name == name))

/-- regoperator input uses the literal operator spelling, without the
SQL parser's != normalization. Check only binary boolean comparisons
against the complete stock bool/bool signature set. -/
private def absentBoolOperator (s : String) : Bool := Id.run do
  let [op,args] := s.splitOn "(" | return false
  return args == "bool,bool)" && !op.isEmpty && op.length ≤ 63 &&
    op.toList.all (fun c => ['<','>','=','!'].contains c) &&
    !["<","<=","<>","=",">",">="].contains op

private def firstFailure : Nat → Scope → Advanced.Expr → Option (String × String)
  | 0,_,_ => none
  | fuel+1,scope,e => do
    if let some issue := registryFailure e then return (issue.code,issue.detail)
    let visit := firstFailure fuel scope
    match e with
    | .cast (.literal (.text raw)) ⟨.named ns "regoperator",[]⟩ =>
      guard (ns.all (· == "pg_catalog") && absentBoolOperator raw)
      return ("42883",s!"No registered boolean operator matching '{raw}'")
    | .aggregate _ (.cast (.column q n schema) ⟨.named ns t,[]⟩) _ =>
      guard (ns.all (· == "pg_catalog") && bareName t && !catalogNames.contains t &&
        !typeKeywords.contains t && (stockExpr 64 scope (.column q n schema)).isSome)
      return ("42704",s!"No visible type named '{t}' in the initial catalog")
    | .cast (.column (some rel) n none) ⟨.named ns "regclass",[]⟩ =>
      guard (ns.all (· == "pg_catalog") && TableNamespace.idOK n &&
        !["ctid","tableoid","xmin","xmax","cmin","cmax"].contains n &&
        !routineNames.contains n && !catalogNames.contains n)
      let [r] := scope.relations.filter (·.name == rel) | none
      guard (r.origin.base?.isNone && !(scope.columns (some rel) none).any (·.name == n))
      return ("42703",s!"Column '{rel}.{n}' does not exist in the derived source")
    | .column none n none =>
      guard (absentColumn scope n)
      return ("42703",s!"Column '{n}' does not exist in the registered source")
    | .cast x ⟨.named ns "oid",[]⟩ =>
      guard (ns.all (· == "pg_catalog"))
      visit x
    | .cast x ⟨.text,[]⟩ => visit x
    | .unary .not x | .isNull x _ => visit x
    | .caseExpr none [(c,x)] _ =>
      guard (predicate scope c)
      visit x
    | .quantifiedComparison _ _ lhs (.cast (.array (.literal (.text raw) :: xs))
        ⟨.array (.named ns "regclass"),[]⟩) =>
      guard (ns.all (· == "pg_catalog") && xs.all textLiteral && ready scope lhs)
      let issue ← registryFailure (.cast (.literal (.text raw)) ⟨.named ns "regclass",[]⟩)
      return (issue.code,issue.detail)
    | .inQuery a q =>
      guard (ready scope a)
      let ⟨.select ⟨_,some (.rangeFunction (.call path [.literal (.text raw)]) _ _ _ _),_,_,_,_,_⟩,
        [],false,_,_,_,[],_⟩ := q | none
      guard (builtinName path == some "pg_partition_tree")
      let issue ← registryFailure (.cast (.literal (.text raw)) ⟨.named none "regclass",[]⟩)
      return (issue.code,issue.detail)
    | .scalarQuery q | .exists q =>
      let ⟨.select ⟨[.expression item alias],some src,some w,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩ := q | none
      let inner ← nestedScope scope src
      guard (alias.all TableNamespace.idOK && (item == .countAll || (stockExpr fuel inner item).isSome))
      firstFailure fuel inner w
    | .collate x [n] | .collate x ["pg_catalog",n] =>
      guard (TableNamespace.idOK n && !collationNames.contains n)
      let c ← (checkCompleteExpr 256 .basicV37 [] scope x).toOption
      guard (c.uses.isEmpty && c.type.any (·.base.collatable))
      return ("42704",s!"Collation '{n}' is absent from the initial catalog")
    | .binary op a b =>
      if let some issue := visit a then return issue
      if op == .and || op == .or then guard (predicateReady fuel scope a)
      else guard (ready scope a)
      visit b
    | .inList a ((.literal (.text raw)) :: tail) =>
      if let some issue := visit a then return issue
      guard (bareName raw && !relationNames.contains raw.toLower && tail.all textLiteral)
      guard ((stockExpr 64 scope a).any (·.type.base == .catalogAtom .regclass))
      return ("42P01",(QueryLookup.Error.noRelation raw).detail)
    | .inList a (b :: _) =>
      if let some issue := visit a then return issue
      guard (ready scope a)
      visit b
    | .call path args =>
      guard ((builtinName path).isSome && args.length ≤ 100)
      if let some arg := args.find? (fun x => !ready scope x) then return ← visit arg
      let [arg] := args | none
      guard ((stockExpr 64 scope arg).any fun c =>
        [ScalarType.catalogAtom .anyarray,.catalogAtom .oid,.int32,.int64,.smallInt].contains c.type.base)
      let n ← builtinName path
      guard (!routineNames.contains n && !catalogNames.contains n)
      return ("42883",(QueryLookup.Error.noRoutine n).detail)
    | _ => none

private def ordinaryRanges : Nat → Advanced.From → Bool
  | 0,_ => false
  | _+1,.table _ _ [] ns => ns.all (· == "pg_catalog")
  | _+1,.rangeFunction (.call path _) _ _ _ _ =>
    (builtinName path).any (fun n => ["pg_identify_object","pg_identify_object_as_address",
      "pg_mcv_list_items","pg_get_indexdef","unnest"].contains n)
  | _+1,.derived ⟨.select ⟨[.expression (.call path [_]) _,.expression (.column ..) _],
      some (.table ..),none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ _ [] false =>
    builtinName path == some "unnest"
  | fuel+1,.join _ lhs rhs _ => ordinaryRanges fuel lhs && ordinaryRanges fuel rhs
  | _,_ => false

private def missingCollation (n : Name) : String × String :=
  ("42704",s!"No visible collation '{n}' for UTF8")

private def absentRoutine (path : List Name) : Option (String × String) := do
  let n ← builtinName path
  guard (TableNamespace.idOK n && !routineNames.contains n && !catalogNames.contains n)
  return ("42883",(QueryLookup.Error.noRoutine n).detail)

/-- Resolve argument expressions before searching for a function. Only
literal text and fully checked, non-parameterized literal casts can pass
an earlier argument. No inference from a function's return type is used. -/
private def argumentFailure (e : Advanced.Expr) : Option (String × String) := do
  let args ← match e with
    | .call path xs => do
      guard ((builtinName path).isSome && xs.length ≤ 100)
      pure xs
    | .collate .. => some [e]
    | _ => none
  for arg in args do
    let (x,coll) ← match arg with
      | .collate a path => do pure (a,some (← builtinName path))
      | a => pure (a,none)
    match x with
    | .literal (.text _) | .null => pure ()
    | .cast (.literal (.text _)) _ =>
      let c ← (checkCompleteExpr 256 .basicV37 [] .empty x).toOption
      guard (c.uses.isEmpty && c.type.any (fun t => coll.isNone || t.base.collatable))
    | _ => none
    if let some n := coll then
      guard (TableNamespace.idOK n)
      if !collationNames.contains n then return missingCollation n
  let .call path [.literal (.text _),.collate (.literal (.text _)) _] := e | none
  absentRoutine path

/-- A transparent one-column VALUES anchor followed by one recursive
reference. PostgreSQL resolves explicit collation names on both arms,
then compares the seed column's collation with the UNION ALL result. -/
private def recursiveFailure (cte : Advanced.CTE) : Option (String × String) := do
  let ⟨.set .union true lhs rhs,[],false,[],none,none,[],false⟩ := cte.query | none
  let ⟨.select ⟨[.expression seed alias],source,none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ := lhs | none
  guard (alias.all TableNamespace.idOK)
  let ⟨.select ⟨[.expression step none],some recursive,w,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ := rhs | none
  if source.isNone && cte.columns.isEmpty then
    let .join .cross (.table n a [] ns) (.table r none [] none) .none := recursive | none
    guard (r == cte.name && n != r && a.all TableNamespace.idOK && ns.all (· == "pg_catalog")
      && (step matches .column ..))
    let some (.binary .eq (.column ..) (.column ..)) := w | none
    let issue ← registryFailure seed
    return (issue.code,issue.detail)
  let [col] := cte.columns | none
  let some (.derived ⟨.values [[.collate (.literal (.text _)) p],[.literal (.text _)]],
      [],false,[],none,none,[],false⟩ rel [v] false) := source | none
  let .table name none [] none := recursive | none
  guard (TableNamespace.idOK rel && TableNamespace.idOK col && col == v &&
    name == cte.name && seed == .column none v)
  let .collate (.concat a (.literal (.text _))) path := step | none
  let some (.binary .lt (.call f [x]) (.literal (.int limit))) := w | none
  guard (a == seed && x == seed && builtinName f == some "length" && 0 ≤ limit && limit ≤ 2147483647)
  let left ← builtinName p
  let right ← builtinName path
  guard ([left,right].all TableNamespace.idOK)
  if !collationNames.contains left then return missingCollation left
  if !collationNames.contains right then return missingCollation right
  guard (left != right)
  return ("42P21",s!"Recursive column '{col}' has collation '{left}' in the seed and '{right}' overall")

private def catalogFailure (q : Advanced.Query) : Option (String × String) := do
  let .select s := q.body | none
  let _ ← (RenderContract.inspectQuery q).toOption
  if let [cte] := q.ctes then
    guard (TableNamespace.idOK cte.name && cte.options == {} && q.locking.isEmpty)
    if q.recursive then return ← recursiveFailure cte
    if let some (.table rel alias [] none) := s.source then
      guard (rel == cte.name && cte.columns.isEmpty && alias.all TableNamespace.idOK)
      let cols ← analyze cte.query
      let scope := Scope.ofOutput (alias.getD rel) cols
      for item in s.items do
        match item with
        | .expression (.column a n ns) _ =>
          let _ ← stockExpr 64 scope (.column a n ns)
        | .expression (.call p [.column a n ns]) _ =>
          let _ ← stockExpr 64 scope (.column a n ns)
          return ← absentRoutine p
        | _ => none
      none
    let some (.join .cross (.table rel none [] none)
        (.rangeFunction (.call path [arg]) alias [] _ false) .none) := s.source | none
    guard (rel == cte.name && cte.columns.isEmpty && alias.all TableNamespace.idOK)
    let cols ← analyze cte.query
    let _ ← stockExpr 64 (Scope.ofOutput rel cols) arg
    return ← absentRoutine path
  guard (q.ctes.isEmpty && !q.recursive && q.locking.isEmpty)
  if let some (.rangeFunction (.call path [.scalarQuery child]) alias [] _ false) := s.source then
    guard (alias.all TableNamespace.idOK)
    let [_] ← analyze child | none
    return ← absentRoutine path
  guard (s.source.isNone && s.whereClause.isNone && s.groupBy.isEmpty && s.having.isNone &&
    !s.distinct && s.distinctOn.isEmpty && q.orderBy.isEmpty && q.limit.isNone && q.offset.isNone)
  if let some (.error issue) := catalogLiterals s.items then return issue
  let .expression e _ :: _ := s.items | none
  argumentFailure e


/-- In the PostgreSQL grammar a leading @ is a unary operator. Bind its
operand before looking for the operator. Names in the projection and left
side of the first predicate must already have resolved in the view. -/
private def infoUnaryOperand : Nat → Advanced.Expr → Option (Advanced.Expr × Advanced.Expr)
  | 0,_ => none
  | k+1,.binary .and a _ | k+1,.binary .or a _ => infoUnaryOperand k a
  | _+1,.pattern a (.pgScalar .absolute [x]) _ => some (a,x)
  | _+1,.binary op a (.pgScalar .absolute [x]) =>
    if comparisonOp op then some (a,x) else none
  | _,_ => none

private def infoUnaryFailure (q : Advanced.Query) : Option (String × String) := do
  -- A source-free EXISTS contributes no enclosing range for a missing
  -- column in the inner query to bind to.
  let child ← match q with
    | ⟨.select ⟨[.expression (.exists inner) a],none,none,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩ => do
      guard (a.all TableNamespace.idOK)
      pure inner
    | _ => some q
  let ⟨.select ⟨items,some (src@(.table ..)),some predicate,[],none,false,[]⟩,
    [],false,_,none,none,[],false⟩ := child | none
  let scope ← infoSource 1 src
  guard (!items.isEmpty && items.length ≤ 1664)
  for item in items do
    match item with
    | .expression (.literal (.int n)) a => guard (a.all TableNamespace.idOK && n ≤ 2147483647)
    | .expression (.cast x ⟨.text,[]⟩) a =>
      guard (a.all TableNamespace.idOK && infoString scope x)
    | .expression .. => let _ ← infoProjection scope item
    | _ => none
  let (left,arg) ← infoUnaryOperand 64 predicate
  guard (infoString scope left)
  let field := match arg with
    | .cast x ⟨.text,[]⟩ => x
    | x => x
  if infoString scope field then
    return ("42883","No visible unary @ operator accepts a character string")
  let .column none n none := field | none
  guard (TableNamespace.idOK n && !scope.ranges.any (fun r => exposed r == n) &&
    !scope.fields.any (·.name == n))
  return ("42703",s!"No column '{n}' is visible in this information_schema source")

private def failure (q : Advanced.Query) : Option (String × String) := do
  if let some issue := catalogFailure q then return issue
  if let some issue := infoUnaryFailure q then return issue
  guard (q.ctes.isEmpty && !q.recursive && q.locking.isEmpty)
  let .select s := q.body | none
  let _ ← (RenderContract.inspectQuery q).toOption
  if let some (.join .cross left (.table n alias [] ns) .none) := s.source then
    if ns.all (· == "pg_catalog") && bareName n && !relationNames.contains n &&
        alias.all TableNamespace.idOK && ordinaryRanges 64 left && (stockScope 64 left).isSome then
      return ("42P01",(QueryLookup.Error.noRelation n).detail)
  let scope ← match s.source with
    | some src => do
      guard (ordinaryRanges 64 src)
      stockScope 64 src <|> ((checkSource 256 .basicV37 catalog [] [] s.source).toOption.map (·.scope))
    | none => do
      let [.expression e _] := s.items | none
      guard (hasChild 64 e && s.whereClause.isNone && q.orderBy.isEmpty)
      pure Scope.empty
  for item in s.items do
    match item with
    | .expression e _ =>
      if let some issue := firstFailure 64 scope e then return issue
      guard (e == .countAll || ready scope e)
    | _ =>
      let _ ← (checkStoredItems 256 .basicV37 scope [item]).toOption
  if let some w := s.whereClause then
    if let some issue := firstFailure 64 scope w then return issue
  if s.whereClause.isNone && q.orderBy.isEmpty && s.groupBy.isEmpty && s.having.isNone &&
      s.items == [.all none none] then
    if let [.column none n none] := s.distinctOn then
      return ← firstFailure 64 scope (.column none n none)
  none

structure Rejection (q : Advanced.Query) where
  issue : String × String
  rejected : failure q = some issue

def reject? (q : Advanced.Query) : Option (Rejection q) :=
  match h : failure q with
  | none => none
  | some issue => some ⟨issue,h⟩

def refute? (q : Advanced.Query) : Option (String × String) :=
  (reject? q).map Rejection.issue

/-- CREATE VIEW transforms the child before defining the relation. Restrict
this to missing names during transformation. -/
def viewFailure? (stmt : Advanced.Statement) : Option (String × String) := do
  let child ← match stmt with
    | .view (.create _ _ _ q) => some q
    | .view (.define d) => do
      guard (!d.recursive && d.into.isNone && d.options.isEmpty && d.checkOption.isNone)
      pure d.query
    | _ => none
  let issue ← refute? child
  guard (issue.1 == "42704")
  return issue

end SQLean.InitialCatalog.SystemRelations
