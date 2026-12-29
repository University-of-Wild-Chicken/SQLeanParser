import SQLean.InitialCatalog.ParameterNames
import SQLean.SessionGucContract.Spec

/-! The session projection for standalone settings on a freshly initialized
PG 16.15 cluster. Each returned image contains the settings consulted by
the transition and all its possible writes. It cannot justify SHOW ALL
or RESET ALL. The native comparator checks role and setting facts against
a new backend, independently of any explicit session fixture. -/
namespace SQLean.InitialCatalog
open Advanced SessionGucContract

def settingsConditions : List String :=
  ["PostgreSQL 16.15 initialized with UTF8, C locale, 8 kB blocks, LZ4 and prefetch support, and default configuration. TimeZone resets to UTC, max_stack_depth to 2MB, and no local buffers have been used. Only the stock access methods and tablespaces exist. The tr_TR locale is absent.",
   "An idle autocommit session as the bootstrap superuser sqlean_test, with stock roles and grants, read committed isolation, read-write and not deferrable.",
   "LOAD 'plpgsql' has run. There are no other loaded modules, session overrides, custom settings, or role and database defaults."]

def roleNames : List String :=
  ["pg_checkpoint", "pg_create_subscription", "pg_database_owner", "pg_execute_server_program",
   "pg_monitor", "pg_read_all_data", "pg_read_all_settings", "pg_read_all_stats",
   "pg_read_server_files", "pg_signal_backend", "pg_stat_scan_tables",
   "pg_use_reserved_connections", "pg_write_all_data", "pg_write_server_files", "sqlean_test"]

def textSearch : List String :=
  ["arabic", "armenian", "basque", "catalan", "danish", "dutch", "english", "finnish", "french",
   "german", "greek", "hindi", "hungarian", "indonesian", "irish", "italian", "lithuanian",
   "nepali", "norwegian", "portuguese", "romanian", "russian", "serbian", "simple", "spanish",
   "swedish", "tamil", "turkish", "yiddish"]

def quoteKeywords : List String :=
  ["all", "analyse", "analyze", "and", "any", "array", "as", "asc", "asymmetric", "authorization",
   "between", "bigint", "binary", "bit", "boolean", "both", "case", "cast", "char", "character",
   "check", "coalesce", "collate", "collation", "column", "concurrently", "constraint", "create",
   "cross", "current_catalog", "current_date", "current_role", "current_schema", "current_time",
   "current_timestamp", "current_user", "dec", "decimal", "default", "deferrable", "desc",
   "distinct", "do", "else", "end", "except", "exists", "extract", "false", "fetch", "float",
   "for", "foreign", "freeze", "from", "full", "grant", "greatest", "group", "grouping", "having",
   "ilike", "in", "initially", "inner", "inout", "int", "integer", "intersect", "interval",
   "into", "is", "isnull", "join", "json_array", "json_arrayagg", "json_object", "json_objectagg",
   "lateral", "leading", "least", "left", "like", "limit", "localtime", "localtimestamp",
   "national", "natural", "nchar", "none", "normalize", "not", "notnull", "null", "nullif",
   "numeric", "offset", "on", "only", "or", "order", "out", "outer", "overlaps", "overlay",
   "placing", "position", "precision", "primary", "real", "references", "returning", "right",
   "row", "select", "session_user", "setof", "similar", "smallint", "some", "substring",
   "symmetric", "system_user", "table", "tablesample", "then", "time", "timestamp", "to",
   "trailing", "treat", "trim", "true", "union", "unique", "user", "using", "values", "varchar",
   "variadic", "verbose", "when", "where", "window", "with", "xmlattributes", "xmlconcat",
   "xmlelement", "xmlexists", "xmlforest", "xmlnamespaces", "xmlparse", "xmlpi", "xmlroot",
   "xmlserialize", "xmltable"]

private def settingRole (entries : List Entry) (n : String) : Role :=
  let bootstrap := n == "sqlean_test"
  { name := n, superuser := bootstrap
    readAllSettings := bootstrap || n == "pg_monitor" || n == "pg_read_all_settings"
    settable := if bootstrap then roleNames else if n == "pg_monitor" then
      ["pg_monitor", "pg_read_all_settings", "pg_read_all_stats", "pg_stat_scan_tables"] else [n]
    parameterGrants := if bootstrap then
      (entries.filter (·.context == "superuser")).map (·.name) else []
    catalogTextSearch := textSearch }

private def setting (name context vartype display : String) (min max : Int) (unit : String)
    (enums : List String) (description : Option String) : Entry :=
  let n := name.toLower
  let image : SessionGucContract.Value := ⟨display,false⟩
  let hidden := ["role","session_authorization","is_superuser","default_with_oids"].contains n
  { name, context, vartype, min, max, unit, enums, description
    listInput := n == "search_path" || n == "datestyle", listQuote := n == "search_path"
    showAll := !hidden
    resetAll := !["role","session_authorization","is_superuser","transaction_deferrable",
      "transaction_isolation","transaction_read_only"].contains n
    readRestricted := ["jit_provider","output_plugin_libraries","session_preload_libraries"].contains n
    current := image, onCommit := image, onRollback := image, reset := image }

/-- Projection of pg_settings plus the stock variables visible only through
SHOW. Use a fixed UTC cluster and the stock Ubuntu stack and plugin configuration.
As in the session contract, only integral metadata bounds are represented. -/
private def initialEntries : List Entry :=
  [setting "TimeZone" "user" "string" "UTC" 0 0 "" []
     (some "Sets the time zone for displaying and interpreting time stamps."),
   setting "max_stack_depth" "superuser" "integer" "2MB" 100 2147483647 "kB" []
     (some "Sets the maximum stack depth, in kilobytes."),
   setting "jit_provider" "postmaster" "string" "llvmjit" 0 0 "" []
     (some "JIT provider to use."),
   setting "output_plugin_libraries" "superuser" "string" "pgoutput, test_decoding" 0 0 "" []
     (some "Lists libraries that may be named as logical decoding output plugins."),
   setting "debug_discard_caches" "superuser" "integer" "0" 0 0 "" []
     (some "Aggressively flush system caches for debugging purposes."),
   setting "DateStyle" "user" "string" "ISO, MDY" 0 0 "" []
     (some "Sets the display format for date and time values."),
   setting "IntervalStyle" "user" "enum" "postgres" 0 0 ""
     ["postgres", "postgres_verbose", "sql_standard", "iso_8601"]
     (some "Sets the display format for interval values."),
   setting "allow_in_place_tablespaces" "superuser" "bool" "off" 0 0 "" []
     (some "Allows tablespaces directly inside pg_tblspc, for testing."),
   setting "allow_system_table_mods" "superuser" "bool" "off" 0 0 "" []
     (some "Allows modifications of the structure of system tables."),
   setting "autovacuum" "sighup" "bool" "on" 0 0 "" []
     (some "Starts the autovacuum subprocess."),
   setting "autovacuum_freeze_max_age" "postmaster" "integer" "200000000" 100000 2000000000 "" []
     (some "Age at which to autovacuum a table to prevent transaction ID wraparound."),
   setting "autovacuum_work_mem" "sighup" "integer" "-1" (-1) 2147483647 "kB" []
     (some "Sets the maximum memory to be used by each autovacuum worker process."),
   setting "block_size" "internal" "integer" "8192" 8192 8192 "" []
     (some "Shows the size of a disk block."),
   setting "bytea_output" "user" "enum" "hex" 0 0 "" ["escape", "hex"]
     (some "Sets the output format for bytea."),
   setting "check_function_bodies" "user" "bool" "on" 0 0 "" []
     (some "Check routine bodies during CREATE FUNCTION and CREATE PROCEDURE."),
   setting "client_encoding" "user" "string" "UTF8" 0 0 "" []
     (some "Sets the client's character set encoding."),
   setting "client_min_messages" "user" "enum" "notice" 0 0 ""
     ["debug5", "debug4", "debug3", "debug2", "debug1", "log", "notice", "warning", "error"]
     (some "Sets the message levels that are sent to the client."),
   setting "compute_query_id" "superuser" "enum" "auto" 0 0 "" ["auto", "regress", "on", "off"]
     (some "Enables in-core computation of query identifiers."),
   setting "constraint_exclusion" "user" "enum" "partition" 0 0 "" ["partition", "on", "off"]
     (some "Enables the planner to use constraints to optimize queries."),
   setting "cpu_tuple_cost" "user" "real" "0.01" 0 0 "" []
     (some "Sets the planner's estimate of the cost of processing each tuple (row)."),
   setting "createrole_self_grant" "user" "string" "" 0 0 "" []
     (some "Sets whether a CREATEROLE user automatically grants the role to themselves, and with which options."),
   setting "deadlock_timeout" "superuser" "integer" "1s" 1 2147483647 "ms" []
     (some "Sets the time to wait on a lock before checking for deadlock."),
   setting "debug_parallel_query" "user" "enum" "off" 0 0 "" ["off", "on", "regress"]
     (some "Forces the planner's use parallel query nodes."),
   setting "default_statistics_target" "user" "integer" "100" 1 10000 "" []
     (some "Sets the default statistics target."),
   setting "default_table_access_method" "user" "string" "heap" 0 0 "" []
     (some "Sets the default table access method for new tables."),
   setting "default_tablespace" "user" "string" "" 0 0 "" []
     (some "Sets the default tablespace to create tables and indexes in."),
   setting "default_text_search_config" "user" "string" "pg_catalog.english" 0 0 "" []
     (some "Sets default text search configuration."),
   setting "default_toast_compression" "user" "enum" "pglz" 0 0 "" ["pglz", "lz4"]
     (some "Sets the default compression method for compressible values."),
   setting "default_transaction_deferrable" "user" "bool" "off" 0 0 "" []
     (some "Sets the default deferrable status of new transactions."),
   setting "default_transaction_isolation" "user" "enum" "read committed" 0 0 ""
     ["serializable", "repeatable read", "read committed", "read uncommitted"]
     (some "Sets the transaction isolation level of each new transaction."),
   setting "default_transaction_read_only" "user" "bool" "off" 0 0 "" []
     (some "Sets the default read-only status of new transactions."),
   setting "effective_io_concurrency" "user" "integer" "1" 0 1000 "" []
     (some "Number of simultaneous requests that can be handled efficiently by the disk subsystem."),
   setting "enable_bitmapscan" "user" "bool" "on" 0 0 "" []
     (some "Enables the planner's use of bitmap-scan plans."),
   setting "enable_hashagg" "user" "bool" "on" 0 0 "" []
     (some "Enables the planner's use of hashed aggregation plans."),
   setting "enable_hashjoin" "user" "bool" "on" 0 0 "" []
     (some "Enables the planner's use of hash join plans."),
   setting "enable_incremental_sort" "user" "bool" "on" 0 0 "" []
     (some "Enables the planner's use of incremental sort steps."),
   setting "enable_indexonlyscan" "user" "bool" "on" 0 0 "" []
     (some "Enables the planner's use of index-only-scan plans."),
   setting "enable_indexscan" "user" "bool" "on" 0 0 "" []
     (some "Enables the planner's use of index-scan plans."),
   setting "enable_material" "user" "bool" "on" 0 0 "" []
     (some "Enables the planner's use of materialization."),
   setting "enable_memoize" "user" "bool" "on" 0 0 "" []
     (some "Enables the planner's use of memoization."),
   setting "enable_mergejoin" "user" "bool" "on" 0 0 "" []
     (some "Enables the planner's use of merge join plans."),
   setting "enable_nestloop" "user" "bool" "on" 0 0 "" []
     (some "Enables the planner's use of nested-loop join plans."),
   setting "enable_parallel_append" "user" "bool" "on" 0 0 "" []
     (some "Enables the planner's use of parallel append plans."),
   setting "enable_parallel_hash" "user" "bool" "on" 0 0 "" []
     (some "Enables the planner's use of parallel hash plans."),
   setting "enable_partition_pruning" "user" "bool" "on" 0 0 "" []
     (some "Enables plan-time and execution-time partition pruning."),
   setting "enable_partitionwise_aggregate" "user" "bool" "off" 0 0 "" []
     (some "Enables partitionwise aggregation and grouping."),
   setting "enable_partitionwise_join" "user" "bool" "off" 0 0 "" []
     (some "Enables partitionwise join."),
   setting "enable_presorted_aggregate" "user" "bool" "on" 0 0 "" []
     (some "Enables the planner's ability to produce plans that provide presorted input for ORDER BY / DISTINCT aggregate functions."),
   setting "enable_seqscan" "user" "bool" "on" 0 0 "" []
     (some "Enables the planner's use of sequential-scan plans."),
   setting "enable_sort" "user" "bool" "on" 0 0 "" []
     (some "Enables the planner's use of explicit sort steps."),
   setting "escape_string_warning" "user" "bool" "on" 0 0 "" []
     (some "Warn about backslash escapes in ordinary string literals."),
   setting "extra_float_digits" "user" "integer" "1" (-15) 3 "" []
     (some "Sets the number of digits displayed for floating-point values."),
   setting "from_collapse_limit" "user" "integer" "8" 1 2147483647 "" []
     (some "Sets the FROM-list size beyond which subqueries are not collapsed."),
   setting "geqo" "user" "bool" "on" 0 0 "" []
     (some "Enables genetic query optimization."),
   setting "geqo_threshold" "user" "integer" "12" 2 2147483647 "" []
     (some "Sets the threshold of FROM items beyond which GEQO is used."),
   setting "gin_fuzzy_search_limit" "user" "integer" "0" 0 2147483647 "" []
     (some "Sets the maximum allowed result for exact search by GIN."),
   setting "hash_mem_multiplier" "user" "real" "2" 1 1000 "" []
     (some "Multiple of work_mem to use for hash tables."),
   setting "icu_validation_level" "user" "enum" "warning" 0 0 ""
     ["disabled", "debug5", "debug4", "debug3", "debug2", "debug1", "log", "notice", "warning", "error"]
     (some "Log level for reporting invalid ICU locale strings."),
   setting "ignore_system_indexes" "backend" "bool" "off" 0 0 "" []
     (some "Disables reading from system indexes."),
   setting "jit" "user" "bool" "on" 0 0 "" []
     (some "Allow JIT compilation."),
   setting "jit_above_cost" "user" "real" "100000" (-1) 0 "" []
     (some "Perform JIT compilation if query is more expensive."),
   setting "jit_debugging_support" "superuser-backend" "bool" "off" 0 0 "" []
     (some "Register JIT-compiled functions with debugger."),
   setting "lc_messages" "superuser" "string" "C" 0 0 "" []
     (some "Sets the language in which messages are displayed."),
   setting "lc_numeric" "user" "string" "C" 0 0 "" []
     (some "Sets the locale for formatting numbers."),
   setting "lc_time" "user" "string" "C" 0 0 "" []
     (some "Sets the locale for formatting date and time values."),
   setting "lo_compat_privileges" "superuser" "bool" "off" 0 0 "" []
     (some "Enables backward compatibility mode for privilege checks on large objects."),
   setting "maintenance_work_mem" "user" "integer" "64MB" 1024 2147483647 "kB" []
     (some "Sets the maximum memory to be used for maintenance operations."),
   setting "max_parallel_maintenance_workers" "user" "integer" "2" 0 1024 "" []
     (some "Sets the maximum number of parallel processes per maintenance operation."),
   setting "max_parallel_workers" "user" "integer" "8" 0 1024 "" []
     (some "Sets the maximum number of parallel workers that can be active at one time."),
   setting "max_parallel_workers_per_gather" "user" "integer" "2" 0 1024 "" []
     (some "Sets the maximum number of parallel processes per executor node."),
   setting "min_parallel_index_scan_size" "user" "integer" "512kB" 0 715827882 "8kB" []
     (some "Sets the minimum amount of index data for a parallel scan."),
   setting "min_parallel_table_scan_size" "user" "integer" "8MB" 0 715827882 "8kB" []
     (some "Sets the minimum amount of table data for a parallel scan."),
   setting "parallel_leader_participation" "user" "bool" "on" 0 0 "" []
     (some "Controls whether Gather and Gather Merge also run subplans."),
   setting "parallel_setup_cost" "user" "real" "1000" 0 0 "" []
     (some "Sets the planner's estimate of the cost of starting up worker processes for parallel query."),
   setting "parallel_tuple_cost" "user" "real" "0.1" 0 0 "" []
     (some "Sets the planner's estimate of the cost of passing each tuple (row) from worker to leader backend."),
   setting "password_encryption" "user" "enum" "scram-sha-256" 0 0 "" ["md5", "scram-sha-256"]
     (some "Chooses the algorithm for encrypting passwords."),
   setting "plan_cache_mode" "user" "enum" "auto" 0 0 ""
     ["auto", "force_generic_plan", "force_custom_plan"]
     (some "Controls the planner's selection of custom or generic plan."),
   setting "plpgsql.check_asserts" "user" "bool" "on" 0 0 "" []
     (some "Perform checks given in ASSERT statements."),
   setting "plpgsql.extra_errors" "user" "string" "none" 0 0 "" []
     (some "List of programming constructs that should produce an error."),
   setting "plpgsql.extra_warnings" "user" "string" "none" 0 0 "" []
     (some "List of programming constructs that should produce a warning."),
   setting "plpgsql.print_strict_params" "user" "bool" "off" 0 0 "" []
     (some "Print information about parameters in the DETAIL part of the error messages generated on INTO ... STRICT failures."),
   setting "plpgsql.variable_conflict" "superuser" "enum" "error" 0 0 ""
     ["error", "use_variable", "use_column"]
     (some "Sets handling of conflicts between PL/pgSQL variable names and table column names."),
   setting "quote_all_identifiers" "user" "bool" "off" 0 0 "" []
     (some "When generating SQL fragments, quote all identifiers."),
   setting "random_page_cost" "user" "real" "4" 0 0 "" []
     (some "Sets the planner's estimate of the cost of a nonsequentially fetched disk page."),
   setting "restrict_nonsystem_relation_kind" "user" "string" "" 0 0 "" []
     (some "Prohibits access to non-system relations of specified kinds."),
   setting "row_security" "user" "bool" "on" 0 0 "" []
     (some "Enable row security."),
   setting "scram_iterations" "user" "integer" "4096" 1 2147483647 "" []
     (some "Sets the iteration count for SCRAM secret generation."),
   setting "search_path" "user" "string" "\"$user\", public" 0 0 "" []
     (some "Sets the schema search order for names that are not schema-qualified."),
   setting "seq_page_cost" "user" "real" "1" 0 0 "" []
     (some "Sets the planner's estimate of the cost of a sequentially fetched disk page."),
   setting "session_preload_libraries" "superuser" "string" "" 0 0 "" []
     (some "Lists shared libraries to preload into each backend."),
   setting "session_replication_role" "superuser" "enum" "origin" 0 0 "" ["origin", "replica", "local"]
     (some "Sets the session's behavior for triggers and rewrite rules."),
   setting "standard_conforming_strings" "user" "bool" "on" 0 0 "" []
     (some "Causes '...' strings to treat backslashes literally."),
   setting "server_version" "internal" "string" "16.15 (Ubuntu 16.15-0ubuntu0.24.04.1)" 0 0 "" []
     (some "Shows the server version."),
   setting "server_version_num" "internal" "integer" "160015" 160015 160015 "" []
     (some "Shows the server version as an integer."),
   setting "lock_timeout" "user" "integer" "0" 0 2147483647 "ms" []
     (some "Sets the maximum allowed duration of any wait for a lock."),
   setting "timezone_abbreviations" "user" "string" "Default" 0 0 "" []
     (some "Selects a file of time zone abbreviations."),
   setting "statement_timeout" "user" "integer" "0" 0 2147483647 "ms" []
     (some "Sets the maximum allowed duration of any statement."),
   setting "stats_fetch_consistency" "user" "enum" "cache" 0 0 "" ["none", "cache", "snapshot"]
     (some "Sets the consistency of accesses to statistics data."),
   setting "synchronous_commit" "user" "enum" "on" 0 0 ""
     ["local", "remote_write", "remote_apply", "on", "off"]
     (some "Sets the current transaction's synchronization level."),
   setting "temp_buffers" "user" "integer" "8MB" 100 1073741823 "8kB" []
     (some "Sets the maximum number of temporary buffers used by each session."),
   setting "track_commit_timestamp" "postmaster" "bool" "off" 0 0 "" []
     (some "Collects transaction commit time."),
   setting "track_counts" "superuser" "bool" "on" 0 0 "" []
     (some "Collects statistics on database activity."),
   setting "track_functions" "superuser" "enum" "none" 0 0 "" ["none", "pl", "all"]
     (some "Collects function-level statistics on database activity."),
   setting "track_io_timing" "superuser" "bool" "off" 0 0 "" []
     (some "Collects timing statistics for database I/O activity."),
   setting "transaction_deferrable" "user" "bool" "off" 0 0 "" []
     (some "Whether to defer a read-only serializable transaction until it can be executed with no possible serialization failures."),
   setting "transaction_isolation" "user" "enum" "read committed" 0 0 ""
     ["serializable", "repeatable read", "read committed", "read uncommitted"]
     (some "Sets the current transaction's isolation level."),
   setting "transaction_read_only" "user" "bool" "off" 0 0 "" []
     (some "Sets the current transaction's read-only status."),
   setting "vacuum_cost_delay" "user" "real" "0" 0 100 "ms" []
     (some "Vacuum cost delay in milliseconds."),
   setting "vacuum_freeze_min_age" "user" "integer" "50000000" 0 1000000000 "" []
     (some "Minimum age at which VACUUM should freeze a table row."),
   setting "vacuum_multixact_freeze_min_age" "user" "integer" "5000000" 0 1000000000 "" []
     (some "Minimum age at which VACUUM should freeze a MultiXactId in a table row."),
   setting "wal_skip_threshold" "user" "integer" "2MB" 0 2147483647 "kB" []
     (some "Minimum size of new file to fsync instead of writing WAL."),
   setting "work_mem" "user" "integer" "4MB" 64 2147483647 "kB" []
     (some "Sets the maximum memory to be used for query workspaces."),
   setting "xmlbinary" "user" "enum" "base64" 0 0 "" ["base64", "hex"]
     (some "Sets how binary values are to be encoded in XML."),
   setting "xmloption" "user" "enum" "content" 0 0 "" ["content", "document"]
     (some "Sets whether XML data in implicit parsing and serialization operations is to be considered as documents or content fragments."),
   setting "default_with_oids" "user" "bool" "off" 0 0 "" [] none,
   setting "is_superuser" "internal" "bool" "on" 0 0 "" [] none,
   setting "role" "user" "string" "none" 0 0 "" [] none,
   setting "session_authorization" "user" "string" "sqlean_test" 0 0 "" [] none]

private def settingName : GucCommand → Option String
  | .set _ name _ | .show name | .reset name => some name.toLower
  | .assign _ path _ | .readPath _ path => some (String.intercalate "." path).toLower
  | .special _ form => match form with
    | .timeZone _ => some "timezone"
    | .role _ => some "role"
    | .authorization _ => some "session_authorization"
    | .transaction _ _ | .snapshot _ => some "transaction_isolation"
    | .schema _ => some "search_path"
    | .names _ => some "client_encoding"
    | .xmlOption _ => some "xmloption"
    | .catalog _ => none
  | .showAll | .resetAll => none

/-- initdb accepts signed and unsigned colon-delimited hours and
minutes as zone names. SHOW preserves the spelling in this range. -/
private def colonZone (v : String) : Bool := Id.run do
  let body := if v.startsWith "-" || v.startsWith "+" then (v.drop 1).toString else v
  let [h,m] := body.splitOn ":" | return false
  return h.length == 2 && m.length == 2 && h.toNat?.any (· ≤ 15) && m.toNat?.any (· < 60)

/-- Stock POSIX zone specifications with an alphabetic abbreviation,
underscore and single decimal offset are returned in uppercase.
The fixed zone inventory contains no matching file. -/
private def posixSpelling : GucCommand → List String
  | .assign _ _ (.values [.text v]) => if colonZone v then [v] else []
  | .special _ (.timeZone (.value (.text v))) => Id.run do
    if colonZone v then return [v]
    let [word,h] := v.splitOn "_" | return []
    if 3 ≤ word.length && word.length ≤ 9 && word.toList.all Char.isAlpha &&
        h.length == 1 && h.toList.all Char.isDigit then return [v.toUpper]
    return []
  | _ => []

/-- The idle profile includes both identities even for commands that do
not change roles. A name omitted from the scalar projection is unknown.
Before any extension loads, dotted names outside PL/pgSQL are custom
placeholders. PL/pgSQL itself reserves its prefix on LOAD. -/
def settings (cmd : GucCommand) : Option State := do
  let raw ← settingName cmd
  let name := match raw with
    | "sort_mem" => "work_mem" | "vacuum_mem" => "maintenance_work_mem" | n => n
  let transaction := name.startsWith "transaction_" || name.startsWith "default_transaction_"
  let entries := initialEntries.filter fun e =>
    let n := e.name.toLower
    n == name || ["role","session_authorization","is_superuser","quote_all_identifiers","search_path"].contains n ||
      (transaction && (n.startsWith "transaction_" || n.startsWith "default_transaction_"))
  let present := entries.any (fun e => e.name.toLower == name)
  guard (present || name.contains '.' || ParameterNames.registered? name == some false)
  let zones := if name == "timezone" then
      ["UTC","Europe/Helsinki","Europe/London","Europe/Moscow","America/New_York","America/Chicago","Asia/Tokyo",
       "UTC-2","CST7CDT,M4.1.0,M10.5.0"] ++ posixSpelling cmd
    else []
  return { phase := "idle", snapshotTaken := false, recovery := false
           authenticated := "sqlean_test", roles := roleNames.map (settingRole entries)
           entries, allSettings := false, closedNames := if present then [] else [name]
           reservedPrefixes := ["plpgsql"], quoteKeywords, timeZones := zones }

/-- A second projection is used only after the ordinary initial command
has no derivation. Reuse the same hooks and list scanner as a complete
supplied snapshot. No module is loaded by session_preload_libraries. -/
def settingsWithHooks (cmd : GucCommand) : Option State := do
  let n ← settingName cmd
  guard (["debug_discard_caches","wal_skip_threshold","max_stack_depth",
    "session_preload_libraries","output_plugin_libraries",
    "createrole_self_grant","restrict_nonsystem_relation_kind"].contains n)
  let s ← settings cmd
  let entries := s.entries.map fun e =>
    let quoted := ["session_preload_libraries","output_plugin_libraries"].contains e.name.toLower
    let keywords := ["createrole_self_grant","restrict_nonsystem_relation_kind"].contains e.name.toLower
    if quoted || keywords then {e with listInput := true, listQuote := quoted} else e
  let hooks : HookCatalog := ⟨["heap"],["btree","hash","gist","gin","spgist","brin"],
    ["pg_default","pg_global"],[],8388608,false⟩
  return {s with entries, hooks? := some hooks}

/-- Only three stock names have mixed case. All three have full projected
entries already. Dotted placeholders and optional build flags stay open. -/
def registryColumn (cmd : GucCommand) : Option String := do
  let raw ← match cmd with
    | .show name | .readPath true [name] => some name
    | _ => none
  guard (ParameterNames.registered? raw == some true)
  let name := ParameterNames.canonical raw
  return match name with
    | "timezone" => "TimeZone" | "datestyle" => "DateStyle"
    | "intervalstyle" => "IntervalStyle" | n => n

def registryColumn? (cmd : GucCommand) : Option {name : String // registryColumn cmd = some name} :=
  match registryColumn cmd with
  | some name => some ⟨name,rfl⟩
  | none => none

end SQLean.InitialCatalog
