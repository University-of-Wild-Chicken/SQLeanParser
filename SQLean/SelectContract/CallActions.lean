import SQLean.SelectContract.ExtensionProjection
import SQLean.SelectContract.ScopedInputs
import SQLean.SelectContract.LiteralInput
import SQLean.ClosedAlter.Checker

/-! Typed actions for positional calls in closed SELECT lists. A registered
declaration is an explicit catalog premise. In particular, a missing routine
name is never sufficient evidence of the result type. -/
namespace SQLean.SelectContract.CallActions
open Advanced
open Lean (Json toJson)

def profileName := "sqlean-pg16-call-actions-v0.1"

def conditions := [
  "PostgreSQL 16.15 with stock types, casts, operators, input functions and collations. Use pg_catalog then public. The indicated extensions and dependencies are installed in public.",
  "Resolve every listed call to the indicated ordinary function, with exactly those input and result types, default count and set mode. Declared signatures require matching installed public routines. No competing overloads, conversions, shadowing, hooks or concurrent catalog changes.",
  "For regclass inputs the supplied tables, key indexes and stock names cover every relation able to supply the requested name on the effective search path, including sequences, temporary objects, views and foreign tables.",
  "This checks analysis and the output descriptor only. Privileges, routine bodies, SQL in strings, default expression evaluation, cardinality, side effects and execution errors stay external."]

structure Signature where
  provider : String
  name : Name
  inputs : List Name
  result : Name
  returnsSet : Bool
  defaults : Nat
  deriving BEq, DecidableEq, Repr

/-- Native pg_type names, including array catalog names. The differential
gate reconstructs the declared headers from the pinned PostgreSQL source
and compares all rows to pg_proc in a disposable installation. -/
def inventory : List Signature := [
  ⟨"adminpack","pg_file_sync",["text"],"void",false,0⟩,
  ⟨"adminpack","pg_file_write",["text", "text", "bool"],"int8",false,0⟩,
  ⟨"adminpack","pg_logdir_ls",[],"record",true,0⟩,
  ⟨"amcheck","bt_index_check",["regclass"],"void",false,0⟩,
  ⟨"amcheck","bt_index_check",["regclass", "bool"],"void",false,0⟩,
  ⟨"amcheck","bt_index_parent_check",["regclass"],"void",false,0⟩,
  ⟨"amcheck","bt_index_parent_check",["regclass", "bool"],"void",false,0⟩,
  ⟨"amcheck","bt_index_parent_check",["regclass", "bool", "bool"],"void",false,0⟩,
  ⟨"cube","cube",["_float8"],"cube",false,0⟩,
  ⟨"cube","cube",["_float8", "_float8"],"cube",false,0⟩,
  ⟨"cube","cube",["cube", "float8"],"cube",false,0⟩,
  ⟨"cube","cube",["cube", "float8", "float8"],"cube",false,0⟩,
  ⟨"cube","cube",["float8"],"cube",false,0⟩,
  ⟨"cube","cube",["float8", "float8"],"cube",false,0⟩,
  ⟨"cube","cube_distance",["cube", "cube"],"float8",false,0⟩,
  ⟨"cube","cube_subset",["cube", "_int4"],"cube",false,0⟩,
  ⟨"dblink","dblink_build_sql_delete",["text", "int2vector", "int4", "_text"],"text",false,0⟩,
  ⟨"dblink","dblink_build_sql_insert",["text", "int2vector", "int4", "_text", "_text"],"text",false,0⟩,
  ⟨"dblink","dblink_build_sql_update",["text", "int2vector", "int4", "_text", "_text"],"text",false,0⟩,
  ⟨"dblink","dblink_connect",["text"],"text",false,0⟩,
  ⟨"dblink","dblink_connect",["text", "text"],"text",false,0⟩,
  ⟨"dblink","dblink_exec",["text"],"text",false,0⟩,
  ⟨"dblink","dblink_exec",["text", "bool"],"text",false,0⟩,
  ⟨"dblink","dblink_exec",["text", "text"],"text",false,0⟩,
  ⟨"dblink","dblink_exec",["text", "text", "bool"],"text",false,0⟩,
  ⟨"dblink","dblink_get_connections",[],"_text",false,0⟩,
  ⟨"declared","arrayassign1",[],"_text",false,0⟩,
  ⟨"declared","auth_func",["text", "text"],"bool",false,0⟩,
  ⟨"declared","bool2perl",["bool", "bool", "bool"],"void",false,0⟩,
  ⟨"declared","cache_test",["int4"],"int4",false,0⟩,
  ⟨"declared","cache_test_2",[],"int4",false,0⟩,
  ⟨"declared","cachebug",[],"void",false,0⟩,
  ⟨"declared","cast_invoker",["int4"],"date",false,0⟩,
  ⟨"declared","check_ddl_rewrite",["regclass", "text"],"bool",false,0⟩,
  ⟨"declared","comp",[],"text",false,0⟩,
  ⟨"declared","connection_parameters",[],"text",false,0⟩,
  ⟨"declared","consumes_rw_array",["_int4"],"int4",false,0⟩,
  ⟨"declared","create_extension_with_temp_schema",[],"void",false,0⟩,
  ⟨"declared","create_relfilenode_part",["text", "text"],"void",false,0⟩,
  ⟨"declared","declares_cursor",["text"],"void",false,0⟩,
  ⟨"declared","dogrant_ok",[],"void",false,0⟩,
  ⟨"declared","eatarray",["_float4"],"_float4",false,0⟩,
  ⟨"declared","error2",["text"],"text",false,0⟩,
  ⟨"declared","excpt_test1",[],"void",false,0⟩,
  ⟨"declared","excpt_test2",[],"void",false,0⟩,
  ⟨"declared","excpt_test3",[],"void",false,0⟩,
  ⟨"declared","excpt_test4",[],"text",false,0⟩,
  ⟨"declared","exec",["text"],"void",false,0⟩,
  ⟨"declared","explain_analyze_inc_sort_nodes_verify_invariants",["text"],"bool",false,0⟩,
  ⟨"declared","explain_analyze_inc_sort_nodes_without_memory",["text"],"jsonb",false,0⟩,
  ⟨"declared","explain_filter",["text"],"text",true,0⟩,
  ⟨"declared","explain_filter_to_json",["text"],"jsonb",false,0⟩,
  ⟨"declared","explain_memoize",["text", "bool"],"text",true,0⟩,
  ⟨"declared","explain_merge",["text"],"text",true,0⟩,
  ⟨"declared","explain_parallel_append",["text"],"text",true,0⟩,
  ⟨"declared","ext_cor_func",[],"text",false,0⟩,
  ⟨"declared","f2",[],"text",false,0⟩,
  ⟨"declared","f3",[],"text",false,0⟩,
  ⟨"declared","f4",[],"text",false,0⟩,
  ⟨"declared","f5",["text"],"bool",false,0⟩,
  ⟨"declared","f_test",["int4"],"int4",false,0⟩,
  ⟨"declared","fail",[],"int4",false,0⟩,
  ⟨"declared","forc01",[],"void",false,0⟩,
  ⟨"declared","func",[],"void",false,0⟩,
  ⟨"declared","func_with_bad_set",[],"int4",false,0⟩,
  ⟨"declared","functest_a_1",["text", "date"],"bool",false,0⟩,
  ⟨"declared","functest_a_2",["_text"],"int4",false,0⟩,
  ⟨"declared","functest_a_3",[],"bool",false,0⟩,
  ⟨"declared","functest_s_1",["text", "date"],"bool",false,0⟩,
  ⟨"declared","functest_s_10",["text", "date"],"bool",false,0⟩,
  ⟨"declared","functest_s_13",[],"bool",false,0⟩,
  ⟨"declared","functest_s_14",[],"int8",false,0⟩,
  ⟨"declared","functest_s_2",["_text"],"int4",false,0⟩,
  ⟨"declared","functest_s_3",[],"bool",false,0⟩,
  ⟨"declared","gf1",["int4"],"int4",false,0⟩,
  ⟨"declared","insert_tt",["text"],"int4",false,0⟩,
  ⟨"declared","insert_tt2",["text", "text"],"int4",true,0⟩,
  ⟨"declared","make_table",[],"void",false,0⟩,
  ⟨"declared","missing_return_expr",[],"int4",false,0⟩,
  ⟨"declared","multi_datum_use",["int4"],"bool",false,0⟩,
  ⟨"declared","mvtest_func",[],"void",false,0⟩,
  ⟨"declared","myfunc",["int4"],"text",false,0⟩,
  ⟨"declared","mylt2",["text", "text"],"bool",false,0⟩,
  ⟨"declared","namedparmcursor_test1",["int4", "int4"],"bool",false,0⟩,
  ⟨"declared","namedparmcursor_test2",["int4", "int4"],"bool",false,0⟩,
  ⟨"declared","namedparmcursor_test7",[],"void",false,0⟩,
  ⟨"declared","namedparmcursor_test8",[],"int4",false,0⟩,
  ⟨"declared","namedparmcursor_test9",["int4"],"int4",false,0⟩,
  ⟨"declared","non_strict",["text"],"text",false,0⟩,
  ⟨"declared","outer_outer_func",["int4"],"int4",false,0⟩,
  ⟨"declared","perform_test_func",[],"void",false,0⟩,
  ⟨"declared","perl2int",["int4"],"bool",false,0⟩,
  ⟨"declared","perl2text",["text"],"bool",false,0⟩,
  ⟨"declared","perl2undef",[],"bool",false,0⟩,
  ⟨"declared","pl_qual_names",["int4"],"void",false,0⟩,
  ⟨"declared","plsample_result_text",["numeric", "text", "_int4"],"text",false,0⟩,
  ⟨"declared","plsample_result_void",["_text"],"void",false,0⟩,
  ⟨"declared","plus_one",["int4"],"int4",false,0⟩,
  ⟨"declared","plus_two",["int4"],"int4",false,0⟩,
  ⟨"declared","priv_testfunc1",["int4"],"int4",false,0⟩,
  ⟨"declared","priv_testfunc2",["int4"],"int4",false,0⟩,
  ⟨"declared","priv_testfunc4",["bool"],"text",false,0⟩,
  ⟨"declared","psql_error",["text"],"bool",false,0⟩,
  ⟨"declared","raise_exprs",[],"void",false,0⟩,
  ⟨"declared","raise_test",[],"void",false,0⟩,
  ⟨"declared","raise_test3",["int4"],"int4",false,0⟩,
  ⟨"declared","recurse",["float8"],"float8",false,0⟩,
  ⟨"declared","recursion_test",["int4", "int4"],"text",false,0⟩,
  ⟨"declared","refcursor_test2",["int4", "int4"],"bool",false,0⟩,
  ⟨"declared","regress_test_func",["text"],"text",false,0⟩,
  ⟨"declared","report_guc",["text"],"text",false,0⟩,
  ⟨"declared","reraise_test",[],"void",false,0⟩,
  ⟨"declared","return_int_input",["int4"],"int4",false,0⟩,
  ⟨"declared","return_text_input",["text"],"text",false,0⟩,
  ⟨"declared","returns_rw_array",["int4"],"_int4",false,0⟩,
  ⟨"declared","roundtrip",["jsonb", "text"],"jsonb",false,1⟩,
  ⟨"declared","set",["name"],"void",false,0⟩,
  ⟨"declared","set_and_report_role",[],"text",false,0⟩,
  ⟨"declared","set_role_and_error",["int4"],"int4",false,0⟩,
  ⟨"declared","set_ttdummy",["int4"],"int4",false,0⟩,
  ⟨"declared","sillysrf",["int4"],"int4",true,0⟩,
  ⟨"declared","sp_add_user",["text"],"int4",false,0⟩,
  ⟨"declared","sp_id_user",["text"],"int4",false,0⟩,
  ⟨"declared","sp_test_func",[],"text",true,0⟩,
  ⟨"declared","spi_test",[],"void",false,0⟩,
  ⟨"declared","stable_one",[],"int4",false,0⟩,
  ⟨"declared","stacked_diagnostics_test",[],"void",false,0⟩,
  ⟨"declared","stats_test_func1",[],"void",false,0⟩,
  ⟨"declared","stats_test_func2",[],"void",false,0⟩,
  ⟨"declared","stricttest",[],"void",false,0⟩,
  ⟨"declared","strtest",[],"text",false,0⟩,
  ⟨"declared","tattle",["int4", "int4"],"bool",false,0⟩,
  ⟨"declared","test1bad",[],"hstore",false,0⟩,
  ⟨"declared","test1broken",[],"hstore",false,0⟩,
  ⟨"declared","test1brokenlen",[],"hstore",false,0⟩,
  ⟨"declared","test1malformed",[],"hstore",false,0⟩,
  ⟨"declared","test1short",[],"hstore",false,0⟩,
  ⟨"declared","test2arr",[],"_hstore",false,0⟩,
  ⟨"declared","test3",[],"void",false,0⟩,
  ⟨"declared","test_atomic_ops",[],"bool",false,0⟩,
  ⟨"declared","test_bytea_to_text",["bytea"],"text",false,0⟩,
  ⟨"declared","test_canonicalize_path",["text"],"text",false,0⟩,
  ⟨"declared","test_found",[],"bool",false,0⟩,
  ⟨"declared","test_strict",["text"],"text",false,0⟩,
  ⟨"declared","testavtojsonb",[],"jsonb",false,0⟩,
  ⟨"declared","testhvtojsonb",[],"jsonb",false,0⟩,
  ⟨"declared","testregexpresulttojsonb",[],"jsonb",false,0⟩,
  ⟨"declared","testsvtojsonb",[],"jsonb",false,0⟩,
  ⟨"declared","testtexttojsonbobject",["text"],"jsonb",false,0⟩,
  ⟨"declared","testuvtojsonb",[],"jsonb",false,0⟩,
  ⟨"declared","tp_ins_data",[],"void",false,0⟩,
  ⟨"declared","truncate_in_subxact",[],"void",false,0⟩,
  ⟨"declared","unreserved_test",[],"int4",false,0⟩,
  ⟨"declared","uuid_local_admin_bit",["uuid"],"bool",false,0⟩,
  ⟨"declared","uuid_multicast_bit",["uuid"],"bool",false,0⟩,
  ⟨"declared","uuid_node",["uuid"],"text",false,0⟩,
  ⟨"declared","uuid_reserved_bits",["uuid"],"varbit",false,0⟩,
  ⟨"declared","uuid_timestamp_bits",["uuid"],"varbit",false,0⟩,
  ⟨"declared","uuid_version_bits",["uuid"],"varbit",false,0⟩,
  ⟨"declared","void_return_expr",[],"void",false,0⟩,
  ⟨"declared","voidtest1",["int4"],"void",false,0⟩,
  ⟨"declared","voidtest2",["int4", "int4"],"void",false,0⟩,
  ⟨"declared","voidtest3",["int4"],"void",false,0⟩,
  ⟨"declared","voidtest4",["int4"],"void",false,0⟩,
  ⟨"declared","vol",["text"],"text",false,0⟩,
  ⟨"declared","volatile_one",[],"int4",false,0⟩,
  ⟨"declared","wait_for_hot_stats",[],"void",false,0⟩,
  ⟨"declared","warn",["text"],"bool",false,0⟩,
  ⟨"hstore","akeys",["hstore"],"_text",false,0⟩,
  ⟨"hstore","avals",["hstore"],"_text",false,0⟩,
  ⟨"hstore","defined",["hstore", "text"],"bool",false,0⟩,
  ⟨"hstore","exist",["hstore", "text"],"bool",false,0⟩,
  ⟨"hstore","hstore",["_text"],"hstore",false,0⟩,
  ⟨"hstore","hstore",["_text", "_text"],"hstore",false,0⟩,
  ⟨"hstore","hstore",["record"],"hstore",false,0⟩,
  ⟨"hstore","hstore",["text", "text"],"hstore",false,0⟩,
  ⟨"hstore","hstore_to_json",["hstore"],"json",false,0⟩,
  ⟨"hstore","hstore_to_json_loose",["hstore"],"json",false,0⟩,
  ⟨"hstore","hstore_to_jsonb",["hstore"],"jsonb",false,0⟩,
  ⟨"hstore","hstore_to_jsonb_loose",["hstore"],"jsonb",false,0⟩,
  ⟨"intarray","icount",["_int4"],"int4",false,0⟩,
  ⟨"intarray","idx",["_int4", "int4"],"int4",false,0⟩,
  ⟨"intarray","intset",["int4"],"_int4",false,0⟩,
  ⟨"intarray","sort",["_int4"],"_int4",false,0⟩,
  ⟨"intarray","sort",["_int4", "text"],"_int4",false,0⟩,
  ⟨"intarray","sort_asc",["_int4"],"_int4",false,0⟩,
  ⟨"intarray","sort_desc",["_int4"],"_int4",false,0⟩,
  ⟨"intarray","subarray",["_int4", "int4"],"_int4",false,0⟩,
  ⟨"intarray","subarray",["_int4", "int4", "int4"],"_int4",false,0⟩,
  ⟨"intarray","uniq",["_int4"],"_int4",false,0⟩,
  ⟨"ltree","lca",["_ltree"],"ltree",false,0⟩,
  ⟨"ltree","lca",["ltree", "ltree"],"ltree",false,0⟩,
  ⟨"ltree","lca",["ltree", "ltree", "ltree"],"ltree",false,0⟩,
  ⟨"ltree","lca",["ltree", "ltree", "ltree", "ltree"],"ltree",false,0⟩,
  ⟨"ltree","lca",["ltree", "ltree", "ltree", "ltree", "ltree"],"ltree",false,0⟩,
  ⟨"ltree","lca",["ltree", "ltree", "ltree", "ltree", "ltree", "ltree"],"ltree",false,0⟩,
  ⟨"ltree","lca",["ltree", "ltree", "ltree", "ltree", "ltree", "ltree", "ltree"],"ltree",false,0⟩,
  ⟨"ltree","lca",["ltree", "ltree", "ltree", "ltree", "ltree", "ltree", "ltree", "ltree"],"ltree",false,0⟩,
  ⟨"ltree","ltree2text",["ltree"],"text",false,0⟩,
  ⟨"ltree","nlevel",["ltree"],"int4",false,0⟩,
  ⟨"ltree","subltree",["ltree", "int4", "int4"],"ltree",false,0⟩,
  ⟨"ltree","text2ltree",["text"],"ltree",false,0⟩,
  ⟨"pageinspect","fsm_page_contents",["bytea"],"text",false,0⟩,
  ⟨"pageinspect","get_raw_page",["text", "int8"],"bytea",false,0⟩,
  ⟨"pageinspect","get_raw_page",["text", "text", "int8"],"bytea",false,0⟩,
  ⟨"pageinspect","gin_leafpage_items",["bytea"],"record",true,0⟩,
  ⟨"pageinspect","gin_metapage_info",["bytea"],"record",false,0⟩,
  ⟨"pageinspect","gin_page_opaque_info",["bytea"],"record",false,0⟩,
  ⟨"pageinspect","page_checksum",["bytea", "int8"],"int2",false,0⟩,
  ⟨"pageinspect","page_header",["bytea"],"record",false,0⟩,
  ⟨"pg_catalog","ascii",["text"],"int4",false,0⟩,
  ⟨"pg_catalog","brin_summarize_new_values",["regclass"],"int4",false,0⟩,
  ⟨"pg_catalog","current_setting",["text"],"text",false,0⟩,
  ⟨"pg_catalog","current_setting",["text", "bool"],"text",false,0⟩,
  ⟨"pg_catalog","currval",["regclass"],"int8",false,0⟩,
  ⟨"pg_catalog","gin_clean_pending_list",["regclass"],"int8",false,0⟩,
  ⟨"pg_catalog","nextval",["regclass"],"int8",false,0⟩,
  ⟨"pg_catalog","pg_partition_root",["regclass"],"regclass",false,0⟩,
  ⟨"pg_catalog","pg_relation_size",["regclass"],"int8",false,0⟩,
  ⟨"pg_catalog","pg_relation_size",["regclass", "text"],"int8",false,0⟩,
  ⟨"pg_stat_statements","pg_stat_statements_reset",["oid", "oid", "int8"],"void",false,3⟩,
  ⟨"pg_trgm","set_limit",["float4"],"float4",false,0⟩,
  ⟨"pg_visibility","pg_check_frozen",["regclass"],"tid",true,0⟩,
  ⟨"pg_visibility","pg_truncate_visibility_map",["regclass"],"void",false,0⟩,
  ⟨"pg_visibility","pg_visibility",["regclass"],"record",true,0⟩,
  ⟨"pg_visibility","pg_visibility",["regclass", "int8"],"record",false,0⟩,
  ⟨"pg_visibility","pg_visibility_map",["regclass"],"record",true,0⟩,
  ⟨"pg_visibility","pg_visibility_map",["regclass", "int8"],"record",false,0⟩,
  ⟨"pg_visibility","pg_visibility_map_summary",["regclass"],"record",false,0⟩,
  ⟨"pgstattuple","pg_relpages",["regclass"],"int8",false,0⟩,
  ⟨"pgstattuple","pg_relpages",["text"],"int8",false,0⟩,
  ⟨"pgstattuple","pgstatginindex",["regclass"],"record",false,0⟩,
  ⟨"pgstattuple","pgstathashindex",["regclass"],"record",false,0⟩,
  ⟨"pgstattuple","pgstatindex",["regclass"],"record",false,0⟩,
  ⟨"pgstattuple","pgstatindex",["text"],"record",false,0⟩,
  ⟨"pgstattuple","pgstattuple",["regclass"],"record",false,0⟩,
  ⟨"pgstattuple","pgstattuple",["text"],"record",false,0⟩,
  ⟨"pgstattuple","pgstattuple_approx",["regclass"],"record",false,0⟩,
  ⟨"postgres_fdw","postgres_fdw_disconnect",["text"],"bool",false,0⟩,
  ⟨"postgres_fdw","postgres_fdw_disconnect_all",[],"bool",false,0⟩,
  ⟨"uuid-ossp","uuid_generate_v1",[],"uuid",false,0⟩,
  ⟨"uuid-ossp","uuid_generate_v1mc",[],"uuid",false,0⟩,
  ⟨"uuid-ossp","uuid_generate_v4",[],"uuid",false,0⟩,
  ⟨"xml2","xpath_nodeset",["text", "text"],"text",false,0⟩,
  ⟨"xml2","xpath_nodeset",["text", "text", "text"],"text",false,0⟩,
  ⟨"xml2","xpath_nodeset",["text", "text", "text", "text"],"text",false,0⟩,
  ⟨"xml2","xslt_process",["text", "text"],"text",false,0⟩,
  ⟨"xml2","xslt_process",["text", "text", "text"],"text",false,0⟩]

inductive Atom where
  | typed (name : Name)
  | string (raw : String)
  | null
  deriving BEq, DecidableEq, Repr

def Atom.type : Atom → Name
  | .typed n => n
  | .null | .string _ => "unknown"

private def stockType : Name → Option ScalarType
  | "int4" => some .int32 | "int8" => some .int64 | "int2" => some .smallInt
  | "text" => some .text | "name" => some .name | "date" => some .date
  | "jsonb" => some .jsonb | "uuid" => some .uuid | "bytea" => some .bytea
  | "float8" => some .doublePrecision | "float4" => some .real | "bool" => some .bool
  | "numeric" => some (.numeric []) | "int2vector" => some (.catalogAtom .int2vector)
  | "_text" => some (.array .text) | "_int4" => some (.array .int32)
  | "_float8" => some (.array .doublePrecision)
  | _ => none

def accepts (arg : Atom) (expected : Name) : Bool :=
  match arg with
  | .null => true
  | .string raw =>
    match expected with
    | "regclass" => NominalContract.simpleIdentifier raw
    | "ltree" => ExtensionProjection.inputOK .ltree raw
    | "_ltree" => raw == "{}" || ExtensionProjection.inputOK .trees raw
    | "hstore" => ExtensionProjection.inputOK .hstore raw
    | _ => (stockType expected).any fun t => LiteralInput.classify t raw == .accepted
  | .typed actual =>
    actual == expected ||
    (actual == "int4" && ["int8","numeric","float8","float4","regclass"].contains expected) ||
    (actual == "numeric" && ["float8","float4"].contains expected) ||
    (actual == "_int4" && ["_float8","_float4"].contains expected) ||
    (actual == "name" && expected == "text")

structure Request where
  name : Name
  args : List Atom

/-- pgstattuple supplies both text and regclass overloads of three
routines. Unknown inputs prefer text there. Other calls require a single
compatible registered row, allowing only trailing declared defaults. -/
def Request.candidates (r : Request) : List Signature :=
  inventory.filter fun f =>
    f.name == r.name && r.args.length ≤ f.inputs.length &&
    f.inputs.length ≤ r.args.length + f.defaults &&
    !(f.provider == "pgstattuple" && ["pgstatindex","pgstattuple","pg_relpages"].contains f.name &&
       f.inputs == ["regclass"] && r.args.head?.any (·.type == "unknown")) &&
    (r.args.zip f.inputs).all fun (x,y) => accepts x y

structure Use where
  request : Request
  chosen : Signature
  unique : request.candidates = [chosen]

theorem Use.registered (u : Use) :
    u.chosen ∈ inventory ∧ u.chosen.name = u.request.name ∧
    u.request.args.length ≤ u.chosen.inputs.length ∧
    u.chosen.inputs.length ≤ u.request.args.length + u.chosen.defaults ∧
    ∀ (i : Nat) x, u.request.args[i]? = some x →
      ∃ t, u.chosen.inputs[i]? = some t ∧ accepts x t = true := by
  have h : u.chosen ∈ u.request.candidates := by rw [u.unique]; simp
  simp only [Request.candidates,List.mem_filter,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨mem,⟨⟨⟨⟨name,le⟩,defaults⟩,_⟩,all⟩⟩ := h
  refine ⟨mem,name,le,defaults,?_⟩
  intro i x atX
  have hi := List.getElem?_eq_some_iff.mp atX
  have lt := Nat.lt_of_lt_of_le hi.choose le
  have get := List.getElem?_eq_getElem lt
  exact ⟨_,get,all (x,u.chosen.inputs[i]) (List.mem_of_getElem? (i:=i) (List.getElem?_zip_eq_some.mpr ⟨atX,get⟩))⟩

theorem Use.deterministic (a b : Use) (h : a.request = b.request) : a.chosen = b.chosen := by
  have one := a.unique
  rw [h,b.unique] at one
  exact (List.cons.inj one).1.symm

def Use.relations (u : Use) : List String :=
  (u.request.args.zip u.chosen.inputs).filterMap fun
    | (.string s,"regclass") => some s
    | _ => none

structure Term where
  atom : Atom
  calls : List Use := []

def Term.scalar (t : Term) := t.calls.all fun u => !u.chosen.returnsSet

private def call (name : Name) (args : List Term) : Option Term := do
  guard (args.all Term.scalar)
  guard (name == "pg_relpages" || args.all (·.atom.type != "name"))
  let r := Request.mk name (args.map Term.atom)
  -- A type name with a lone unknown argument can be a functional cast.
  guard (!(["cube","hstore"].contains name && args.length == 1 &&
    r.args.head?.any (·.type == "unknown")))
  match eq : r.candidates with
  | [f] => return ⟨.typed f.result,args.flatMap Term.calls ++ [⟨r,f,eq⟩]⟩
  | _ => none

private def target (ty : DataType) : Option Name := do
  guard ty.modifiers.isEmpty
  match concreteType ty with
  | some .int32 => return "int4"
  | some .text => return "text"
  | some .name => return "name"
  | some .bytea => return "bytea"
  | some .doublePrecision => return "float8"
  | some (.array .text) => return "_text"
  | some (.array .doublePrecision) => return "_float8"
  | _ =>
    match ty.name with
    | .named none "float8" => return "float8"
    | .named none "int4" => return "int4"
    | .named none "bytea" => return "bytea"
    | _ => none

private def arrayAtom (items : List Term) : Option Atom := do
  guard (!items.isEmpty && items.all Term.scalar)
  let xs := items.map Term.atom
  guard (xs.all (·.type != "name"))
  if xs.all (fun a => accepts a "text") then return .typed "_text"
  if xs.all (fun a => a == .typed "int4" || a == .null) then return .typed "_int4"
  if xs.all (· == .typed "_text") then return .typed "_text"
  none

private def atom (a : Atom) : Option Term := some ⟨a,[]⟩

/-- The checker permits nested scalar calls. Set-valued calls are confined
to the top level of an output expression. A literal retains its decoded
contents until resolution, including casts to array, bytea and jsonb. -/
def expression : Nat → Advanced.Expr → Option Term
  | 0,_ => none
  | fuel+1,e => do
    match e with
    | .null => atom .null
    | .literal (.text s) => atom (.string s)
    | .literal (.bool _) => atom (.typed "bool")
    | .literal (.int n) => guard (n ≤ 2147483647); atom (.typed "int4")
    | .decimal s =>
      guard (s.length ≤ 64 && decimalLexeme s && !s.toLower.contains 'e')
      atom (.typed "numeric")
    | .call [n] args => call n (← args.mapM (expression fuel))
    | .cast arg ty =>
      let t ← expression fuel arg
      let n ← target ty
      guard (t.calls.isEmpty && t.atom.type != "name" && accepts t.atom n)
      atom (.typed n)
    | .unary op arg =>
      let t ← expression fuel arg
      guard (t.scalar && (if op == .not then t.atom.type == "bool"
        else ["int4","numeric"].contains t.atom.type))
      return t
    | .array items =>
      let ts ← items.mapM (expression fuel)
      return ⟨← arrayAtom ts,ts.flatMap Term.calls⟩
    | .isNull arg _ =>
      let t ← expression fuel arg
      guard t.scalar
      return ⟨.typed "bool",t.calls⟩
    | .inList arg entries =>
      let x ← expression fuel arg
      let xs ← entries.mapM (expression fuel)
      guard (x.scalar && ["int4","text"].contains x.atom.type && !xs.isEmpty &&
        xs.all (fun t => t.scalar && accepts t.atom x.atom.type))
      return ⟨.typed "bool",x.calls ++ xs.flatMap Term.calls⟩
    | .concat left right =>
      let a ← expression fuel left
      let b ← expression fuel right
      guard (a.atom.type != "name" && b.atom.type != "name")
      guard (a.scalar && b.scalar && accepts a.atom "text" && accepts b.atom "text")
      return ⟨.typed "text",a.calls ++ b.calls⟩
    | .binary op left right =>
      let a ← expression fuel left
      let b ← expression fuel right
      guard (a.scalar && b.scalar && [.eq,.ne,.gt,.lt,.ge,.le].contains op)
      guard ((["int4","int8"].contains a.atom.type && ["int4","int8"].contains b.atom.type) ||
        (a.atom.type == b.atom.type && ["uuid","text","bytea","varbit"].contains a.atom.type))
      return ⟨.typed "bool",a.calls ++ b.calls⟩
    | _ => none

structure Column where
  name : Name
  pgType : Name
  nullable : Bool
  deriving DecidableEq, Repr

private def project : Advanced.SelectItem → Option (Column × List Use)
  | .expression e alias => do
    guard (alias.all TableNamespace.idOK)
    let t ← expression 64 e
    guard (t.atom.type != "name")
    let ty := if t.atom.type == "unknown" then "text" else t.atom.type
    return (⟨outputName e alias,ty,!(e matches .isNull ..)⟩,t.calls)
  | _ => none

structure Plan where
  columns : List Column
  calls : List Use

def Plan.required (p : Plan) := p.calls.flatMap Use.relations

def prepare : Advanced.Query → Option Plan
  | ⟨.select ⟨items,none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ => do
    guard (!items.isEmpty && items.length ≤ 1664)
    let terms ← items.mapM project
    let calls := terms.flatMap Prod.snd
    guard (!calls.isEmpty)
    return ⟨terms.map Prod.fst,calls⟩
  | _ => none

abbrev Resolver := Request → Option Signature

def Matches (resolve : Resolver) (p : Plan) : Prop :=
  ∀ u ∈ p.calls, resolve u.request = some u.chosen

def Available (s : NominalContract.Snapshot) (p : Plan) : Prop :=
  ∀ raw ∈ p.required, ∃ nullable, NominalContract.InputValid s [] ⟨.regclass,false⟩
    (.literal (.text raw)) nullable

def Analyzed (resolve : Resolver) (s : NominalContract.Snapshot) (q : Advanced.Query)
    (columns : List Column) : Prop :=
  ∃ p, prepare q = some p ∧ columns = p.columns ∧ Matches resolve p ∧ Available s p

def reference (r : Request) : Option Signature :=
  match r.candidates with
  | [f] => some f
  | _ => none

theorem reference_matches (p : Plan) : Matches reference p := by
  intro u _
  simp [reference,u.unique]

theorem analysis_iff (ready : prepare q = some p) :
    Analyzed resolve s q columns ↔ columns = p.columns ∧ Matches resolve p ∧ Available s p := by
  constructor
  · rintro ⟨other,h,eq,ok⟩
    cases Option.some.inj (h.symm.trans ready)
    exact ⟨eq,ok⟩
  · exact fun ⟨eq,ok⟩ => ⟨p,ready,eq,ok⟩

theorem rejectedBinding (ready : prepare q = some p) (site : u ∈ p.calls)
    (wrong : resolve u.request ≠ some u.chosen) : ¬ Analyzed resolve s q cols := by
  intro valid
  exact wrong (((analysis_iff ready).mp valid).2.1 u site)

structure Missing (src : String) (p : Plan) where
  raw : String
  demanded : raw ∈ p.required
  simple : Dependencies.reference raw raw none
  lookup : ClosedAlter.Lookup src raw

def Missing.Covers (m : Missing src p) (s : NominalContract.Snapshot) : Prop :=
  ∀ id ∈ s.relations, id.name = m.raw → id.schema ∈ s.searchPath →
    ClosedAlter.Represented m.lookup.tables InitialCatalog.relationNames id.name

/-- The selected regclass input function has to find a relation even
when execution of the surrounding call can never be reached. -/
theorem Missing.excludes (m : Missing src p) (covered : m.Covers s)
    (ready : prepare q = some p) : ¬ Analyzed resolve s q cols := by
  intro success
  have input := ((analysis_iff ready).mp success).2.2 m.raw m.demanded
  obtain ⟨ns,visible,member⟩ := ScopedInputs.literalInput m.simple input
  exact m.lookup.absent.excludes (covered ⟨ns,m.raw⟩ member rfl visible)

inductive Decision (src : String) (p : Plan) where
  | success (noNames : p.required = [])
  | reject (failure : Missing src p)

structure Certificate (src : String) (q : Advanced.Query) where
  compact : IndexContract.Lookup.compact src = true
  empty : decodeCatalogJson src = .ok []
  plan : Plan
  prepared : prepare q = some plan
  decision : Decision src plan

theorem success_iff (c : Certificate src q) (noneNeeded : c.plan.required = []) :
    Analyzed resolve s q cols ↔ cols = c.plan.columns ∧ Matches resolve c.plan := by
  rw [analysis_iff c.prepared]
  have ok : Available s c.plan := by simp [Available,noneNeeded]
  simp [ok]

def check? (src : String) (q : Advanced.Query) : Option (Certificate src q) := do
  if compact : IndexContract.Lookup.compact src then
    match empty : decodeCatalogJson src with
    | .ok [] =>
      match prepared : prepare q with
      | some p =>
        match found : p.required with
        | [] => return ⟨compact,empty,p,prepared,.success found⟩
        | raw :: _ =>
          if simple : Dependencies.reference raw raw none then
            let lookup ← ClosedAlter.lookup? src none raw
            return ⟨compact,empty,p,prepared,.reject ⟨raw,by rw [found]; simp,simple,lookup⟩⟩
          else none
      | _ => none
    | _ => none
  else none

def Certificate.issue (c : Certificate src q) : Option String :=
  match c.decision with
  | .success _ => none
  | .reject _ => some "42P01"

def sqlType : Name → Name
  | "int4" => "int32" | "int8" => "bigint" | "int2" => "smallint"
  | "float4" => "real" | "float8" => "double precision"
  | "_int4" => "int32[]" | "_text" => "text[]"
  | "_float4" => "real[]" | "_float8" => "double precision[]"
  | "_hstore" => "public.hstore[]"
  | t => if ["hstore","ltree","cube"].contains t then "public." ++ t else t

def Certificate.columns (c : Certificate src q) :=
  c.plan.columns.map fun col => Json.mkObj [("name",toJson col.name),
    ("type",toJson (sqlType col.pgType)),("nullable",toJson col.nullable)]

def Certificate.collations (c : Certificate src q) : List (Option String) :=
  c.plan.columns.map fun col =>
    if ["text","_text"].contains col.pgType then some "default" else none

private def Use.json (u : Use) : Json :=
  let r := u.chosen
  Json.mkObj [("provider",toJson r.provider),("name",toJson r.name),
    ("actual",toJson (u.request.args.map Atom.type)),("arguments",toJson r.inputs),
    ("defaults",toJson r.defaults),("omitted",toJson (r.inputs.length - u.request.args.length)),
    ("returnsSet",toJson r.returnsSet),("result",toJson r.result)]

def Certificate.json (c : Certificate src q) : Json :=
  let missing := match c.decision with
    | .success _ => []
    | .reject m => [("missingRelation",toJson [m.raw])]
  Json.mkObj ([("kind",toJson "select-call-action"),("status",toJson (if c.issue.isSome then "invalid" else "valid")),
    ("bindings",toJson (c.plan.calls.map Use.json)),("conditions",toJson conditions)] ++ missing)

end SQLean.SelectContract.CallActions
