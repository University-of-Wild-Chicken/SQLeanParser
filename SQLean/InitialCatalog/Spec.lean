import SQLean.InitialCatalog.Query
import SQLean.InitialCatalog.RoutineLookup
import SQLean.DDLContract.TableStorageSpec
import SQLean.MaintenanceContract.IndexSpec

/-! PostgreSQL 16.15 before any application DDL. Only the implicit catalog
uses these facts. An explicit catalog may omit dependencies that exist, so
failure to find an object there is not a proof of absence.

The rules describe processing through the first mandatory lookup. In
particular, IF EXISTS only discharges the operation if every requested
object is absent. An existing relation requires its full command contract. -/
namespace SQLean.InitialCatalog
open Advanced

def profileName := "sqlean-pg16-initial-catalog-v0.1"

/-- Project the implicit search path and stock namespaces onto the table
creation model. pg_temp denotes this session's temporary schema. Its
backend-specific physical identifier is not part of the logical catalog. -/
def tableNamespace (temporary : Bool) : TableNamespace.State :=
  let temp := if temporary then ["pg_temp"] else []
  { creationSchema := "public"
    namespaces := ["pg_catalog"] ++ temp ++ ["public"]
    searchPath := temp ++ ["pg_catalog","public"]
    createSchemas := ["pg_catalog"] ++ temp ++ ["public"]
    relations := relationNames.map fun n => ("pg_catalog", n)
    types := catalogNames.map fun n => ("pg_catalog", n) }

def storage (temporary : Bool) : DDLContract.TableStorage.State :=
  { schemas := schemas ++ (if temporary then ["pg_temp"] else [])
    tempSchema := if temporary then some "pg_temp" else none
    tempPrivilege := true
    builtinNamespace := true
    accessMethods := ["heap"]
    indexAccessMethods := some ["brin","btree","gin","gist","hash","spgist"]
    tablespaces := ["pg_default","pg_global"]
    simpleParents := [], partitionTrees := [], compositeTypes := [], stored := [] }

/-- The lookup result fixes whether a command is skipped or rejected.
The relation and missing-schema errors have distinct SQLSTATEs. -/
inductive Outcome where
  | skipped
  | rejected (code detail : String)
  deriving Repr, BEq

private def namespaceError (ns : Name) : Outcome :=
  .rejected "3F000" s!"Schema '{ns}' does not exist"

private def reference (schema : Option Name) (name : Name) := schema.toList ++ [name]

private def nameParts : List Name → Option (Option Name × Name)
  | [n] => if TableNamespace.idOK n then some (none,n) else none
  | [ns,n] => if TableNamespace.idOK ns && TableNamespace.idOK n then some (some ns,n) else none
  | _ => none

private def missingRelation (path : List Name) (code := "42P01") : Option Outcome := do
  let (ns,n) ← nameParts path
  if let some schema := ns then
    if unknownSchema schema then return namespaceError schema
    guard (schema == "public" || schema == "pg_catalog")
  guard (ns == some "public" || !relationNames.contains n)
  return .rejected code s!"Relation '{String.intercalate "." path}' does not exist"

private def missingType (t : RoutineTargetType) : Option Outcome := do
  let .named raw := t | none
  let ⟨.named ns n,[]⟩ := raw.base | none
  if let some schema := ns then
    if unknownSchema schema then return namespaceError schema
  guard (!(← hasType? ns n))
  return .rejected "42704" s!"Type '{n}' does not exist"

private def missingSchema (n : Name) : Option Outcome :=
  if unknownSchema n then some (namespaceError n) else none

private def whenMissing (guarded : Bool) (absence : Option Outcome) : Option Outcome := do
  let error ← absence
  return if guarded then .skipped else error

private def allMissing {α : Type} (guarded : Bool) (targets : List α) (lookup : α → Option Outcome) :
    Option Outcome := do
  let first :: rest := targets | none
  let error ← lookup first
  if !guarded then return error
  guard (rest.all (fun t => (lookup t).isSome))
  return .skipped

private def removal (c : ObjectRemoval) : Option Outcome := do
  match c.targets with
  | .relations kind concurrently paths =>
    if concurrently && (paths.length != 1 || c.cascade) then
      return .rejected "0A000" "DROP INDEX CONCURRENTLY requires one index and RESTRICT"
    let code := if kind == .index || kind == .foreignTable then "42704" else "42P01"
    allMissing c.ifExists paths (missingRelation · code)
  | .attached _ table _ => whenMissing c.ifExists (missingRelation table)
  | .types _ types => allMissing c.ifExists types missingType
  | .extensions ns => allMissing c.ifExists ns fun n =>
    if n == "plpgsql" then none else some (.rejected "42704" s!"Extension '{n}' is not installed")
  | .named .schema paths => allMissing c.ifExists paths fun
    | [ns] => missingSchema ns
    | _ => none
  | .named kind paths =>
    -- All these catalogs have no entries in a freshly initialized database.
    guard (kind matches .publication | .server | .fdw | .eventTrigger | .statistics)
    allMissing c.ifExists paths fun path => do
      let (ns,n) ← nameParts path
      if let some schema := ns then
        guard (kind == .statistics)
        if unknownSchema schema then return namespaceError schema
        guard (schemas.contains schema)
      return .rejected "42704" s!"Object '{n}' does not exist"

private def dropRoutines (cmd : RoutineRemoval) : Option Outcome := do
  if cmd.ifExists then
    if (cmd.first :: cmd.rest).all RoutineLookup.skippable then return .skipped
    none
  let code ← RoutineLookup.failure cmd.first
  let detail := match code with
    | "42883" => "No visible routine matches the requested identity"
    | "3F000" => "A schema in the requested routine signature does not exist"
    | "42704" => "An input type in the requested routine signature does not exist"
    | _ => "Invalid routine signature"
  return .rejected code detail

theorem guarded_drop_requires_all_targets (cmd : RoutineRemoval) (guarded : cmd.ifExists = true)
    (h : dropRoutines cmd = some .skipped) :
    ∀ t ∈ cmd.first :: cmd.rest, RoutineLookup.skippable t = true := by
  by_cases all : (cmd.first :: cmd.rest).all RoutineLookup.skippable = true
  · exact List.all_eq_true.mp all
  · simp only [dropRoutines, guarded, all, ↓reduceIte] at h
    contradiction

/-- Name-only DROP FUNCTION needs the number and kind of all homonyms.
The closed pg_proc name inventory minus these two lists consists of unique
pinned ordinary functions. Each list is checked in check_initial_access_cli.py. -/
private def otherRoutineNames : List Name :=
  ["any_value","array_agg","avg","bit_and","bit_or","bit_xor",
   "bool_and","bool_or","corr","count","covar_pop","covar_samp",
   "cume_dist","dense_rank","dsnowball_init","dsnowball_lexize","every","first_value",
   "json_agg","json_agg_strict","json_object_agg","json_object_agg_strict","json_object_agg_unique","json_object_agg_unique_strict",
   "jsonb_agg","jsonb_agg_strict","jsonb_object_agg","jsonb_object_agg_strict","jsonb_object_agg_unique","jsonb_object_agg_unique_strict",
   "lag","last_value","lead","max","min","mode",
   "nth_value","ntile","percent_rank","percentile_cont","percentile_disc","plpgsql_call_handler",
   "plpgsql_inline_handler","plpgsql_validator","range_agg","range_intersect_agg","rank","regr_avgx",
   "regr_avgy","regr_count","regr_intercept","regr_r2","regr_slope","regr_sxx",
   "regr_sxy","regr_syy","row_number","stddev","stddev_pop","stddev_samp",
   "string_agg","sum","var_pop","var_samp","variance","xmlagg"]

private def overloadedFunctions : List Name :=
  ["abbrev","abs","age","area","array_fill","array_position",
   "array_to_json","array_to_string","bit","bit_count","bit_length","bool",
   "box","bpchar","btrim","ceil","ceiling","center",
   "char","char_length","character_length","circle","current_setting","date",
   "date_add","date_bin","date_part","date_subtract","date_trunc","datemultirange",
   "daterange","enum_range","exp","extract","float4","float8",
   "floor","format","gcd","generate_series","generate_subscripts","get_bit",
   "gin_extract_tsquery","gin_extract_tsvector","gin_tsquery_consistent","ginarrayextract","gtsquery_consistent","gtsvector_consistent",
   "has_any_column_privilege","has_column_privilege","has_database_privilege","has_foreign_data_wrapper_privilege","has_function_privilege","has_language_privilege",
   "has_parameter_privilege","has_schema_privilege","has_sequence_privilege","has_server_privilege","has_table_privilege","has_tablespace_privilege",
   "has_type_privilege","in_range","int2","int4","int4multirange","int4range",
   "int8","int8multirange","int8range","interval","isempty","isfinite",
   "ishorizontal","isparallel","isperp","isvertical","json_build_array","json_build_object",
   "json_object","json_to_tsvector","jsonb_build_array","jsonb_build_object","jsonb_delete","jsonb_object",
   "jsonb_to_tsvector","lcm","length","like","like_escape","ln",
   "lo_get","lo_import","log","log10","lower","lower_inc",
   "lower_inf","lpad","lseg","ltrim","make_timestamptz","md5",
   "mod","money","name","notlike","npoints","numeric",
   "nummultirange","numrange","obj_description","octet_length","overlaps","overlay",
   "pg_advisory_lock","pg_advisory_lock_shared","pg_advisory_unlock","pg_advisory_unlock_shared","pg_advisory_xact_lock","pg_advisory_xact_lock_shared",
   "pg_copy_logical_replication_slot","pg_copy_physical_replication_slot","pg_current_logfile","pg_database_size","pg_get_constraintdef","pg_get_expr",
   "pg_get_indexdef","pg_get_ruledef","pg_get_triggerdef","pg_get_viewdef","pg_has_role","pg_logical_emit_message",
   "pg_ls_dir","pg_ls_tmpdir","pg_read_binary_file","pg_read_file","pg_relation_size","pg_size_pretty",
   "pg_stat_file","pg_tablespace_size","pg_try_advisory_lock","pg_try_advisory_lock_shared","pg_try_advisory_xact_lock","pg_try_advisory_xact_lock_shared",
   "phraseto_tsquery","plainto_tsquery","point","polygon","position","pow",
   "power","quote_literal","quote_nullable","range_merge","regexp_count","regexp_instr",
   "regexp_like","regexp_match","regexp_matches","regexp_replace","regexp_split_to_array","regexp_split_to_table",
   "regexp_substr","round","row_security_active","row_to_json","rpad","rtrim",
   "set_bit","set_masklen","setval","setweight","sign","similar_to_escape",
   "sqrt","string_to_array","string_to_table","substr","substring","text",
   "time","timestamp","timestamptz","timetz","timezone","to_ascii",
   "to_char","to_hex","to_timestamp","to_tsquery","to_tsvector","trunc",
   "ts_debug","ts_delete","ts_headline","ts_parse","ts_rank","ts_rank_cd",
   "ts_rewrite","ts_stat","ts_token_type","tsmultirange","tsquery_phrase","tsrange",
   "tstzmultirange","tstzrange","unnest","upper","upper_inc","upper_inf",
   "varchar","websearch_to_tsquery","width_bucket","xpath","xpath_exists"]

private def removeRoutine (cmd : RoutineRemoval) : Option Outcome := do
  if cmd.kind == .function && cmd.rest.isEmpty && cmd.first.arguments.isNone &&
      cmd.first.indirection.isEmpty then
    let (schema,n) ← nameParts cmd.first.path
    if schema.all (· == "pg_catalog") && routineNames.contains n && !otherRoutineNames.contains n then
      if overloadedFunctions.contains n then
        return .rejected "42725" s!"Function name '{n}' is not unique"
      return .rejected "2BP01" s!"Function '{n}' is required by the database system"
  dropRoutines cmd

private def onRef (r : ConstraintRef) : Option Outcome := do
  guard r.database.isNone
  missingRelation (reference r.schema r.name)

private def onTarget (r : TruncateTarget) (guarded := false) : Option Outcome := do
  guard r.database.isNone
  whenMissing guarded (missingRelation (reference r.schema r.name))

private def comment (kind : CommentKind) (path : List Name) : Option Outcome := do
  match kind with
  | .table | .sequence | .view | .foreignTable | .materializedView | .index => missingRelation path
  | .column =>
    if path.length == 1 then return .rejected "42601" "Column name must be qualified"
    missingRelation path.dropLast
  | .database =>
    let [n] := path | none
    guard (TableNamespace.idOK n && !["postgres","template0","template1"].contains n)
    -- CommentObject returns early after a warning for an absent database.
    return .skipped
  | .tablespace =>
    let [n] := path | none
    guard (TableNamespace.idOK n && !["pg_default","pg_global"].contains n)
    return .rejected "42704" s!"Tablespace '{n}' does not exist"
  | _ => none

/-- CREATE TABLE AS EXECUTE resolves the creation namespace before
looking up the prepared statement. With no prepared statements, neither
the argument expressions nor the requested storage placement is used. -/
private def executeInto (cmd : ExecuteInto) : Option Outcome := do
  guard (cmd.target.database.isNone && TableNamespace.idOK cmd.target.name &&
    TableNamespace.idOK cmd.prepared && cmd.target.schema.all TableNamespace.idOK)
  if let some ns := cmd.target.schema then
    if unknownSchema ns then return namespaceError ns
    -- pg_temp refers to this session's empty destination namespace.
    -- Resolve it before prepared lookup. Physical ON COMMIT checks are later.
    guard ((ns == "public" && cmd.persistence != .temporary) ||
      (ns == "pg_temp" && cmd.persistence != .unlogged))
  return .rejected "26000" s!"Prepared statement '{cmd.prepared}' does not exist"

/-- REINDEX looks up a named tablespace before opening the target relation.
Keep the ordinary flag parser and defer repeated or non-name arguments. -/
private def reindex (options : List MaintenanceOption) (target : RebuildTarget) : Option Outcome := do
  let (spaces,flags) := options.partition (·.name == "tablespace")
  let settings ← (MaintenanceContract.Indexes.flags false flags).toOption
  unless spaces.isEmpty do
    let [⟨_,.text space⟩] := spaces | none
    guard (TableNamespace.idOK space)
    if !["pg_default","pg_global"].contains space then
      return .rejected "42704" s!"Tablespace '{space}' does not exist"
  match target with
  | .index ref | .table ref => onRef ref
  | .schema ns => missingSchema ns
  | .database system db =>
    if system && settings.concurrently then
      return .rejected "0A000" "REINDEX SYSTEM cannot run concurrently"
    let some name := db | none
    guard (TableNamespace.idOK name && name != "postgres")
    return .rejected "0A000" "Only the connected database can be reindexed"

/-- PostgreSQL resolves a relation before transforming expressions, index
keys, rule bodies or trigger functions. Do not cross a command-specific
earlier check without an explicit premise. -/
def decideStatement : Advanced.Statement → Option Outcome
  | .query q => do
    let error ← QueryLookup.refute? q
    return .rejected error.code error.detail
  | .alterTable n _ => missingRelation [n]
  | .relationAlteration cmd => do
    guard (ConstraintActions.relation cmd).isNone
    let .relation guarded _ name _ := cmd.target | none
    guard name.indirection.isEmpty
    whenMissing guarded (missingRelation name.path)
  | .relationSettings cmd => onTarget cmd.relation cmd.ifExists
  | .objectRename (.rename (.relation _ guarded relation _) _) => onTarget relation guarded
  | .objectRename (.rename (.attached _ guarded path _) _) => whenMissing guarded (missingRelation path)
  | .alterObject ⟨.relation _ target guarded, .setSchema _⟩ => onTarget target guarded
  | .createIndex c => missingRelation (reference c.schema c.table)
  | .indexDefinition c => onTarget c.target
  | .createTrigger c => onRef c.relation
  | .rule c => onRef c.relation
  | .objectRemoval c => removal c
  | .dropRoutine c => dropRoutines c.asRemoval
  | .routineRemoval c => removeRoutine c
  | .dropTable n guarded _ => whenMissing guarded (missingRelation [n])
  | .copyCommand c => do
    guard ((c.endpoint == .stdin && c.fromInput) || (c.endpoint == .stdout && !c.fromInput))
    let .relation ref _ := c.subject | none
    onRef ref
  | .statistics (.create names _ _ _ (.table n _ _ ns)) => do
    -- The source relation is opened before the statistics creation
    -- namespace, including when the requested destination is pg_temp.
    guard (names.length ≤ 2)
    missingRelation (reference ns n)
  | .statistics (.alter names guarded target) => do
    -- PG16 checks the target before looking up the statistics object.
    -- A high target is clamped with a warning. Neither an absent object
    -- nor an absent schema is an error with IF EXISTS.
    guard (-2147483648 ≤ target && target ≤ 2147483647)
    if target < -1 then return .rejected "22023" "Statistics target is too low"
    let (ns,n) ← nameParts names
    if let some schema := ns then
      if unknownSchema schema || schema == "pg_temp" then
        return if guarded then .skipped else namespaceError schema
      guard (schemas.contains schema)
    return if guarded then .skipped else .rejected "42704" s!"Statistics object '{n}' does not exist"
  | .sequenceDDL c => do
    guard (!c.create)
    whenMissing c.conditional (missingRelation (reference c.target.schema c.target.name))
  | .indexMaintenance (.cluster [] (some (r,_))) => onRef r
  | .indexMaintenance (.reindex opts target) => reindex opts target
  | .maintenance cmd => do
    let _ ← (MaintenanceContract.interpret cmd).toOption
    let first :: _ := cmd.targets | none
    onRef first.relation
  | .materialization (.refresh _ ns n _) => missingRelation (reference ns n)
  | .executeInto cmd => executeInto cmd
  | .explainCommand opts (.executeInto cmd) => do
    guard (decide (ExplainContract.OptionsValid opts))
    executeInto cmd
  | .rowPolicy p => do
    -- A named role can fail before RangeVarGetRelid.
    guard (p.roles.all fun roles => roles.all fun role => !(role matches .named _))
    missingRelation (reference p.schema p.table)
  | .commentOn c => comment c.kind c.path
  | .catalogObject (.comment (.attached _ path _) _) => missingRelation path
  | .catalogObject (.comment (.constraint false path _) _) => missingRelation path
  | .objectPrivileges c => do
    guard c.grantor.isNone
    match c.targets with
    | .objects .table (r :: _) | .objects .sequence (r :: _) => onRef r
    | .objects .schema (r :: _) =>
      guard (r.schema.isNone && r.database.isNone)
      missingSchema r.name
    | _ => none
  | .securityLabel _ => some (.rejected "22023" "No security label provider is loaded")
  | _ => none

/-- No new object can appear through a skipped operation. -/
def Unchanged (stmt : Advanced.Statement) (before after : Advanced.Catalog) : Prop :=
  before = [] ∧ decideStatement stmt = some .skipped ∧ after = before

inductive Decision (stmt : Advanced.Statement) where
  | unchanged (proof : Unchanged stmt [] [])
  | rejected (code detail : String)
      (proof : decideStatement stmt = some (.rejected code detail))

def analyze (stmt : Advanced.Statement) : Option (Decision stmt) :=
  match result : decideStatement stmt with
  | some .skipped => some (.unchanged ⟨rfl,result,rfl⟩)
  | some (.rejected code detail) => some (.rejected code detail result)
  | none => none

theorem rejected_not_unchanged {stmt code detail}
    (h : decideStatement stmt = some (.rejected code detail)) :
    ¬ ∃ after, Unchanged stmt [] after := by
  rintro ⟨_, _, success, _⟩
  rw [h] at success
  cases success

end SQLean.InitialCatalog
