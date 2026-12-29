import SQLean.InitialCatalog.SystemRelations
import SQLean.PostgresEncoding
import SQLean.InitialCatalog.Stock
import SQLean.InitialCatalog.HostLocales
import SQLean.InitialCatalog.Roles
import SQLean.DatabaseContract.Checker
import SQLean.ConversionContract.Checker
import SQLean.InitialCatalog.TypeCreation
import SQLean.InitialCatalog.Spec
import SQLean.InitialCatalog.ParameterNames
import SQLean.RelationAlterContract.Spec
import SQLean.SystemConfigContract.Spec
import SQLean.TablespaceContract.Spec

/-! Standalone administration in the pinned PostgreSQL installation. Each
command starts a new session in postgres. The extension control-file set is
separate from pg_extension. Maintenance certifies command admission and its
target, without predicting physical page layout or planner statistics. -/
namespace SQLean.InitialCatalog.Administration
open Advanced
open ConversionContract (Lookup)

def profileName := "sqlean-pg16-initial-administration-v0.1"

def conditions := ["Standalone command in an idle session as bootstrap superuser sqlean_test in postgres, with template0, template1 and postgres as the complete database inventory.",
  "Only pg_default and pg_global exist in pg_tablespace. Both allow_in_place_tablespaces and allow_system_table_mods are off.",
  "PostgreSQL 16.15 Ubuntu installation with the stock extension control files including PL/Python, only plpgsql installed, no preloaded modules, an empty postgresql.auto.conf and sufficient disk space.",
  "The C-locale UTF8 database templates are idle and copyable. ICU and libc locale support, canonical spellings and versions match the pinned Ubuntu 24.04 host observations."]

def conditionsFor (stmt : Statement) : List String :=
  conditions ++ match stmt with
  | .truncate _ | .objectRemoval _ | .dropTable .. =>
    ["The stock pg_class heap and index inventory is unchanged. The session has no temporary namespace, and allow_system_table_mods is off."]
  | .tablespaceDDL ⟨_, .create _ "/srv/other" _⟩ =>
    ["POSIX tablespace support. The filesystem root and /srv are searchable. /srv/other is absent, including symlinks."]
  | .tablespaceDDL cmd =>
    if ["pg_default","pg_global"].contains cmd.name then
      ["Both bootstrap tablespaces have NULL spcoptions."]
    else if cmd.edit matches .create .. then
      ["POSIX tablespace support. The filesystem root and /srv are searchable. The paths /no, /unverified, /different, /something_else and /srv/sample are absent, including symlinks."]
    else []
  | .databaseDDL ⟨_, .create opts⟩ =>
    if opts.contains (.template "postgres") then
      ["No other backends or prepared transactions use postgres. Its files, encoding and locale are copyable."]
    else if opts.contains (.template "template0") && opts.any (· matches .argument "encoding" _) then
      ["The pristine initdb template0 uses the libc C locale and can be copied with a PostgreSQL server encoding."]
    else []
  | .databaseDDL ⟨"postgres", .owner (.named "sqlean_test")⟩ | .databaseDDL ⟨"postgres", .refreshVersion⟩ =>
    ["The database owner is sqlean_test. Both the stored and actual libc C collation versions are NULL. There are no external object access hooks."]
  | .databaseDDL ⟨"postgres", .settings (.set "application_name" _)⟩ =>
    ["Empty pg_db_role_setting and the stock application_name GUC. The assignment affects future sessions."]
  | .databaseDDL ⟨_, .settings _⟩ =>
    ["Empty pg_db_role_setting and the stock Boolean planner GUC definitions. A database setting changes future sessions."]
  | .extensionDDL _ =>
    ["The Ubuntu 16.15 control files, install and update scripts, dictionaries and modules match the reviewed artifacts. The selected script chains complete in the stock database. Extension output projects pg_extension and its prerequisites. Member definitions are external."]
  | .systemConfig (.set [key] _) =>
    if key.toLower == "max_stack_depth" then ["The server has an 8 MiB soft stack limit."] else []
  | .loadLibrary filename =>
    ["LOAD starts in a fresh POSIX backend with dynamic_library_path=$libdir, no shadow files or preloaded libraries, the reviewed module identities and initialization behavior, the pinned shared object inventory, no extra files under $libdir or matching fallback names in the data directory, and no /unverified directory. Module hooks and GUC side effects are external."] ++
    if filename.startsWith "/other/" then
      ["The filesystem root is searchable and /other is absent, including symlinks."] else []
  | _ => []

inductive Effect where
  | typeCreation (created : TypeCreation.Created)
  | databaseSettings (name : Name) (entries : List (String × String))
  | configuration (entries : List (String × String))
  | maintenance (action target : String)
  | database (name owner : Name) (layout : DatabaseLayout) (template allowConnections : Bool) (limit : Int)
  | collation (name : Name) (locale : CollationDefinitionContract.Locale)
  | absentDatabase (name : Name)
  | absentTablespace (name : Name)
  | tablespaceSettings (name : Name) (entries : List (String × String))
  | integerCasts (casts : List ConversionContract.CastRow)
  | extension (installed : List ExtensionContract.Installed)
  | library (identity : String)
  deriving BEq, Repr

private def need (test : Bool) : Lookup Unit := unless test do throw .outside
private def failure (code : String) : Lookup α := throw (.sql code)

def packages : List Name :=
  ["adminpack", "amcheck", "autoinc",
   "bloom", "btree_gin", "btree_gist",
   "citext", "cube", "dblink",
   "dict_int", "dict_xsyn", "earthdistance",
   "file_fdw", "fuzzystrmatch", "hstore",
   "hstore_plpython3u", "insert_username", "intagg",
   "intarray", "isn", "jsonb_plpython3u",
   "lo", "ltree", "ltree_plpython3u",
   "moddatetime", "old_snapshot", "pageinspect",
   "pg_buffercache", "pg_freespacemap", "pg_prewarm",
   "pg_stat_statements", "pg_surgery", "pg_trgm",
   "pg_visibility", "pg_walinspect", "pgcrypto",
   "pgrowlocks", "pgstattuple", "plpgsql",
   "plpython3u", "postgres_fdw", "refint",
   "seg", "sslinfo", "tablefunc",
   "tcn", "tsm_system_rows", "tsm_system_time",
   "unaccent", "uuid-ossp", "xml2"]

def heaps : List Name :=
  ["pg_aggregate", "pg_am", "pg_amop",
   "pg_amproc", "pg_attrdef", "pg_attribute",
   "pg_auth_members", "pg_authid", "pg_cast",
   "pg_class", "pg_collation", "pg_constraint",
   "pg_conversion", "pg_database", "pg_db_role_setting",
   "pg_default_acl", "pg_depend", "pg_description",
   "pg_enum", "pg_event_trigger", "pg_extension",
   "pg_foreign_data_wrapper", "pg_foreign_server", "pg_foreign_table",
   "pg_index", "pg_inherits", "pg_init_privs",
   "pg_language", "pg_largeobject", "pg_largeobject_metadata",
   "pg_namespace", "pg_opclass", "pg_operator",
   "pg_opfamily", "pg_parameter_acl", "pg_partitioned_table",
   "pg_policy", "pg_proc", "pg_publication",
   "pg_publication_namespace", "pg_publication_rel", "pg_range",
   "pg_replication_origin", "pg_rewrite", "pg_seclabel",
   "pg_sequence", "pg_shdepend", "pg_shdescription",
   "pg_shseclabel", "pg_statistic", "pg_statistic_ext",
   "pg_statistic_ext_data", "pg_subscription", "pg_subscription_rel",
   "pg_tablespace", "pg_transform", "pg_trigger",
   "pg_ts_config", "pg_ts_config_map", "pg_ts_dict",
   "pg_ts_parser", "pg_ts_template", "pg_type",
   "pg_user_mapping"]

def indexes : List Name :=
  ["pg_aggregate_fnoid_index", "pg_am_name_index", "pg_am_oid_index",
   "pg_amop_fam_strat_index", "pg_amop_oid_index", "pg_amop_opr_fam_index",
   "pg_amproc_fam_proc_index", "pg_amproc_oid_index", "pg_attrdef_adrelid_adnum_index",
   "pg_attrdef_oid_index", "pg_attribute_relid_attnam_index", "pg_attribute_relid_attnum_index",
   "pg_auth_members_grantor_index", "pg_auth_members_member_role_index", "pg_auth_members_oid_index",
   "pg_auth_members_role_member_index", "pg_authid_oid_index", "pg_authid_rolname_index",
   "pg_cast_oid_index", "pg_cast_source_target_index", "pg_class_oid_index",
   "pg_class_relname_nsp_index", "pg_class_tblspc_relfilenode_index", "pg_collation_name_enc_nsp_index",
   "pg_collation_oid_index", "pg_constraint_conname_nsp_index", "pg_constraint_conparentid_index",
   "pg_constraint_conrelid_contypid_conname_index", "pg_constraint_contypid_index", "pg_constraint_oid_index",
   "pg_conversion_default_index", "pg_conversion_name_nsp_index", "pg_conversion_oid_index",
   "pg_database_datname_index", "pg_database_oid_index", "pg_db_role_setting_databaseid_rol_index",
   "pg_default_acl_oid_index", "pg_default_acl_role_nsp_obj_index", "pg_depend_depender_index",
   "pg_depend_reference_index", "pg_description_o_c_o_index", "pg_enum_oid_index",
   "pg_enum_typid_label_index", "pg_enum_typid_sortorder_index", "pg_event_trigger_evtname_index",
   "pg_event_trigger_oid_index", "pg_extension_name_index", "pg_extension_oid_index",
   "pg_foreign_data_wrapper_name_index", "pg_foreign_data_wrapper_oid_index", "pg_foreign_server_name_index",
   "pg_foreign_server_oid_index", "pg_foreign_table_relid_index", "pg_index_indexrelid_index",
   "pg_index_indrelid_index", "pg_inherits_parent_index", "pg_inherits_relid_seqno_index",
   "pg_init_privs_o_c_o_index", "pg_language_name_index", "pg_language_oid_index",
   "pg_largeobject_loid_pn_index", "pg_largeobject_metadata_oid_index", "pg_namespace_nspname_index",
   "pg_namespace_oid_index", "pg_opclass_am_name_nsp_index", "pg_opclass_oid_index",
   "pg_operator_oid_index", "pg_operator_oprname_l_r_n_index", "pg_opfamily_am_name_nsp_index",
   "pg_opfamily_oid_index", "pg_parameter_acl_oid_index", "pg_parameter_acl_parname_index",
   "pg_partitioned_table_partrelid_index", "pg_policy_oid_index", "pg_policy_polrelid_polname_index",
   "pg_proc_oid_index", "pg_proc_proname_args_nsp_index", "pg_publication_namespace_oid_index",
   "pg_publication_namespace_pnnspid_pnpubid_index", "pg_publication_oid_index", "pg_publication_pubname_index",
   "pg_publication_rel_oid_index", "pg_publication_rel_prpubid_index", "pg_publication_rel_prrelid_prpubid_index",
   "pg_range_rngmultitypid_index", "pg_range_rngtypid_index", "pg_replication_origin_roiident_index",
   "pg_replication_origin_roname_index", "pg_rewrite_oid_index", "pg_rewrite_rel_rulename_index",
   "pg_seclabel_object_index", "pg_sequence_seqrelid_index", "pg_shdepend_depender_index",
   "pg_shdepend_reference_index", "pg_shdescription_o_c_index", "pg_shseclabel_object_index",
   "pg_statistic_ext_data_stxoid_inh_index", "pg_statistic_ext_name_index", "pg_statistic_ext_oid_index",
   "pg_statistic_ext_relid_index", "pg_statistic_relid_att_inh_index", "pg_subscription_oid_index",
   "pg_subscription_rel_srrelid_srsubid_index", "pg_subscription_subname_index", "pg_tablespace_oid_index",
   "pg_tablespace_spcname_index", "pg_transform_oid_index", "pg_transform_type_lang_index",
   "pg_trigger_oid_index", "pg_trigger_tgconstraint_index", "pg_trigger_tgrelid_tgname_index",
   "pg_ts_config_cfgname_index", "pg_ts_config_map_index", "pg_ts_config_oid_index",
   "pg_ts_dict_dictname_index", "pg_ts_dict_oid_index", "pg_ts_parser_oid_index",
   "pg_ts_parser_prsname_index", "pg_ts_template_oid_index", "pg_ts_template_tmplname_index",
   "pg_type_oid_index", "pg_type_typname_nsp_index", "pg_user_mapping_oid_index",
   "pg_user_mapping_user_server_index"]

/-- ALTER FUNCTION resolves the identity before applying the properties.
An omitted argument list differs from a written empty list. -/
private def routine (cmd : AlterRoutineProperties) : Lookup Effect := do
  let f := cmd.identity
  let args := f.arguments.map fun ts => ts.map fun t =>
    (⟨none,.unspecified,.named ⟨t,false,false,[]⟩⟩ : RoutineTargetArg)
  RoutineLookup.missing ⟨f.schema.toList ++ [f.name],args,[]⟩
  failure "42883"

private def packageName (n : Name) :=
  TableNamespace.idOK n && n.toList.all (fun c => c.toNat < 128 && (c.isAlphanum || c == '_' || c == '-')) &&
    !n.startsWith "-" && !n.endsWith "-" && !n.contains "--"

private def extension (cmd : ExtensionDDL) : Lookup Effect := do
  need (packageName cmd.name)
  match cmd.edit with
  -- ALTER EXTENSION resolves the installed extension before decoding
  -- UPDATE options. Even duplicate TO clauses cannot mask its absence.
  | .update [] | .update ["1.0"] => if cmd.name == "plpgsql" then return .extension []
  | .update _ => need (cmd.name != "plpgsql")
  | .member .. => need (cmd.name != "plpgsql")
  | .create guarded options =>
    if cmd.name == "plpgsql" then
      if guarded then return .extension []
      failure "42710"
    unless ExtensionContract.uniqueOptions options do failure "42601"
    if !packages.contains cmd.name then failure "0A000"
    return .extension (← Stock.create cmd.name options)
  failure "42704"

private def inventory : DatabaseInventory :=
  let layout : DatabaseLayout := ⟨"UTF8","pg_default","c","C","C",none,none,none,none⟩
  let entry := fun n => (⟨n,"sqlean_test",n != "postgres",n != "template0",-1,n == "postgres",layout,
      true,true,true⟩ : DatabaseEntry)
  ⟨"postgres",["postgres","template0","template1"].map entry⟩

/-- PostgreSQL's copy checks count *other* backends, not the current
connection. The connected database may therefore be used as a template
when the cluster is otherwise idle. -/
private def databaseRoles : RoleContract.Catalog :=
  {roleState.roles with settings := roleState.roles.settings.map fun cfg =>
    {cfg with databaseInfo := some inventory}}

private def checkedDatabase (cmd : DatabaseDDL) : Lookup Effect := do
  let .ok cert := DatabaseContract.check (some roleState.schema) (some databaseRoles) cmd | throw .outside
  let some cfg := cert.output.roles.settings | throw .outside
  if cmd.edit matches .settings _ then
    return .databaseSettings cmd.name (cfg.config none (some cmd.name))
  let some row := cfg.databaseInfo.bind (DatabaseContract.lookup · cmd.name) | throw .outside
  return .database row.name row.owner row.layout row.isTemplate row.allowConnections row.connectionLimit

/-- An identical projection alone is insufficient. Reasserting a flag
can still write pg_database. The same-owner branch skips the update, as
does REFRESH when neither the catalog nor libc supplies a version. -/
def unchangedDatabase (stmt : Statement) (effect : Effect) : Bool := Id.run do
  let .databaseDDL cmd := stmt | return false
  let some row := DatabaseContract.lookup inventory cmd.name | return false
  unless effect == .database row.name row.owner row.layout row.isTemplate row.allowConnections row.connectionLimit do
    return false
  match cmd.edit with
  | .owner (.named owner) => return owner == row.owner
  | .refreshVersion => return row.layout.collationVersion.isNone && row.layout.actualVersion.isNone
  | _ => return false

/-- Typed ALTER flags are decoded before opening pg_database. Do not
apply a target-missing error to a conflicting or illegal option list. -/
private def flags (opts : List DatabaseOption) : Lookup Unit := do
  need (DatabaseContract.flagsOnly opts && opts.all fun
    | .connectionLimit n => -2147483647 ≤ n && n ≤ 2147483647
    | _ => true)
  if !(opts.map DatabaseContract.optionName).Nodup then failure "42601"
  unless DatabaseContract.validLimits opts do failure "22023"

/-- Only the pristine template0 permits an encoding change. The ordinary
clone derivation checks the template, owner, privileges, readiness and fresh
target. Under libc C, recoding changes only the projected encoding field.
In particular no arbitrary user-supplied inventory gains this assumption. -/
private def templateEncoding (name : Name) (raw : String) : Lookup Effect := do
  let some (index,encoding) := PostgresEncoding.resolve raw | throw .outside
  need (raw.toList.all (fun c => c.toNat < 128) && raw.toUpper == encoding)
  if index > 34 then failure "42704" -- client-only encoding
  let .database target owner layout template allow limit ←
    checkedDatabase ⟨name,.create [.template "template0"]⟩ | throw .outside
  need (layout.provider == "c" && layout.collate == "C" && layout.ctype == "C")
  return .database target owner {layout with encoding} template allow limit

private def clone (cmd : DatabaseDDL) (opts : List DatabaseOption) : Lookup Effect := do
  match opts with
  | [.template "template0",.argument "encoding" (.text raw)]
  | [.argument "encoding" (.text raw),.template "template0"] =>
    return ← templateEncoding cmd.name raw
  | _ => pure ()
  -- An explicit server encoding different from UTF8 is incompatible
  -- with the default template1. template0 has a separate layout rule.
  if let [.argument "encoding" (.text raw)] := opts then
    if let some (index,encoding) := PostgresEncoding.resolve raw then
      if index ≤ 34 && encoding != "UTF8" then failure "22023"
  if let [.argument "tablespace" (.text name)] := opts then
    need (TableNamespace.idOK name)
    if name == "pg_global" then failure "22023"
    if name != "pg_default" then failure "42704"
    -- The bootstrap role can use the template's own default tablespace.
    -- Explicitly naming it requires no additional file relocation.
    let effect ← checkedDatabase ⟨cmd.name,.create []⟩
    let .database _ _ layout _ _ _ := effect | throw .outside
    need (layout.tablespace == name)
    return effect
  need (opts.all fun o => match o with
    | .template n | .owner (.named n) => TableNamespace.idOK n
    | .argument k (.text _) => ["encoding","lc_ctype","lc_collate","locale"].contains k
    | .connectionLimit n => -1 ≤ n && n ≤ 2147483647
    | .allowConnections _ | .isTemplate _ => true
    | _ => false)
  need (decide (opts.map DatabaseContract.optionName).Nodup)
  -- Exclude option conversion and layout failures when using role
  -- or source absence. A missing owner is resolved before the template.
  if !opts.any (· matches .argument ..) then
    let some owner := DatabaseContract.ownerName roleState opts | throw .outside
    if !roleNames.contains owner then failure "42704"
    need (owner == "sqlean_test")
    if (DatabaseContract.lookup inventory (DatabaseContract.templateName opts)).isNone then failure "3D000"
  else
    need (!opts.any (· matches .owner _))
  checkedDatabase cmd

private def current (cmd : DatabaseDDL) : Lookup Effect := do
  match cmd.edit with
  | .alter options =>
    flags options
    if options.contains (.allowConnections false) then failure "22023"
  | .settings (.set "application_name" (some value)) =>
    need (value.utf8ByteSize < 64 && value.toList.all (fun c => c.toNat ≥ 32 && c.toNat < 127))
  | .settings (.set n (some _)) =>
    need (["enable_seqscan","enable_indexscan","enable_hashjoin"].contains n)
  | .refreshVersion => pure ()
  | .rename target =>
    need (TableNamespace.idOK target && (DatabaseContract.lookup inventory target).isNone)
    failure "0A000"
  | .move space =>
    need (TableNamespace.idOK space)
    -- movedb rejects the current database before looking up the destination.
    failure "55006"
  | .drop _ false => failure "55006"
  | .owner (.named owner) =>
    need (TableNamespace.idOK owner)
    if !roleNames.contains owner then failure "42704"
    need (owner == "sqlean_test")
  | _ => throw .outside
  checkedDatabase cmd

/-- CREATE checks unknown options before cloning. ALTER accepts a smaller
set and validates it before looking up the target database. A TABLESPACE
option with a numeric token is converted to text before that lookup. -/
private def createOptionNames := ["owner","template","encoding","locale","lc_collate","lc_ctype",
  "icu_locale","icu_rules","locale_provider","collation_version","tablespace","strategy",
  "connection_limit","allow_connections","is_template","location","oid"]

private def missingDatabaseOptions (opts : List DatabaseOption) : Lookup Unit := do
  if DatabaseContract.flagsOnly opts then return ← flags opts
  match opts with
  | [.argument "tablespace" (.numeric _)] => pure ()
  | [.argument "tablespace" .defaultValue] => failure "42601"
  | [.argument "connection_limit" (.numeric n)] =>
    need (n.contains '.')
    failure "42601"
  | [.argument "connection_limit" (.text v)] =>
    need (["true","false","on","off"].contains v.toLower)
    failure "42601"
  | .argument k _ :: _ =>
    need (TableNamespace.idOK k &&
      !["connection_limit","allow_connections","is_template","tablespace"].contains k.toLower)
    failure "42601"
  | .owner _ :: _ | .template _ :: _ => failure "42601"
  | _ => throw .outside

private def database (c : DatabaseDDL) : Lookup Effect := do
  if c.name == "postgres" then return ← current c
  if ["template0","template1"].contains c.name && c.edit == .alter [.isTemplate true] then
    return ← checkedDatabase c
  need (TableNamespace.idOK c.name && !["template0","template1"].contains c.name)
  match c.edit with
  | .create opts =>
    if let .argument k _ :: _ := opts then
      if TableNamespace.idOK k && !createOptionNames.contains k.toLower then failure "42601"
    return ← clone c opts
  | .owner (.named n) =>
    need (TableNamespace.idOK n)
    if !roleNames.contains n then failure "42704"
  | .owner .publicRole => throw .outside
  | .owner _ => pure ()
  | .drop true _ => return .absentDatabase c.name
  | .alter opts => missingDatabaseOptions opts
  | .move space => need (TableNamespace.idOK space)
  | .rename n => need (TableNamespace.idOK n)
  | _ => pure ()
  failure "3D000"

private def tablespaces : List Name := ["pg_default","pg_global"]

/-- A plain nonnegative decimal page cost is in the supported real range.
Requiring a canonical integer part keeps the stored reloption spelling
independent of integer-token normalization in the raw parser. -/
private def pageCost (f : TablespaceOption) : Bool := Id.run do
  unless ["seq_page_cost","random_page_cost"].contains f.name &&
    TablespaceContract.optionOK 1000 f == some true do return false
  let some raw := f.value | return false
  unless raw.utf8ByteSize ≤ 12 do return false
  let parts := raw.splitOn "."
  let some integer := parts.head? | return false
  let some n := integer.toNat? | return false
  return toString n == integer && parts.all (fun part => !part.isEmpty && part.toList.all Char.isDigit)

/-- Resolve only decisions prior to tablespace insertion or filesystem access.
CREATE resolves the owner before inspecting LOCATION, then checks the
path before the reserved name and options. ALTER looks up the existing
tablespace before interpreting options, even for RESET with a value. -/
private def tablespace (cmd : TablespaceDDL) : Lookup Effect := do
  need (TableNamespace.idOK cmd.name)
  if tablespaces.contains cmd.name then
    match cmd.edit with
    | .drop _ => failure "42501"
    | .options true fields =>
      -- RESET with unqualified, valueless names removes options from
      -- the initial empty list, leaving spcoptions NULL.
      need (!fields.isEmpty && fields.all fun f => f.optionNamespace.isNone && f.value.isNone &&
        ["seq_page_cost","random_page_cost","effective_io_concurrency","maintenance_io_concurrency"].contains f.name)
      return .tablespaceSettings cmd.name []
    | .options false fields =>
      need (!fields.isEmpty && decide (fields.map TablespaceOption.name).Nodup && fields.all pageCost)
      let after := TablespaceContract.options [] fields false
      return .tablespaceSettings cmd.name (after.map (fun f => (f.name,f.value.getD "")))
    | _ => throw .outside
  match cmd.edit with
  | .create owner loc options =>
    match owner with
    | some .publicRole => throw .outside
    | some (.named n) =>
      need (TableNamespace.idOK n)
      if !roleNames.contains n then failure "42704"
    | _ => pure ()
    need (!loc.contains (Char.ofNat 0))
    if loc.contains '\'' then
      need (!(loc.splitOn "/").contains "..")
      failure "42602"
    if !loc.startsWith "/" then failure "42P17"
    if cmd.name.startsWith "pg_" then
      need (TablespaceContract.canonicalLocation loc)
      failure "42939"
    -- Canonicalization precedes chmod. Restrict cancellation to ordinary
    -- components, with no filesystem lookup of the removed prefix.
    let mut stack : List String := []
    need (loc.utf8ByteSize ≤ 900)
    for part in (loc.splitOn "/").drop 1 do
      if part == ".." then
        need (!stack.isEmpty)
        stack := stack.tail
      else if !part.isEmpty && part != "." then
        need (part.utf8ByteSize ≤ 255 && part.toList.all (fun c => c.isAlphanum || c == '_' || c == '-'))
        stack := part :: stack
    let path := stack.reverse
    need (path.head?.any (["no","unverified","different","something_else"].contains ·) ||
      path.take 2 == ["srv","sample"] || loc == "/srv/other")
    need (options.length ≤ 1 && options.all (fun o => o.name == "seq_page_cost" &&
      TablespaceContract.optionOK 1000 o == some true))
    failure "58P01"
  | .drop true => return .absentTablespace cmd.name
  | .options .. | .drop false => failure "42704"
  | .rename n =>
    need (TableNamespace.idOK n)
    failure "42704"
  | .owner (.named n) =>
    -- ExecAlterOwnerStmt resolves the new owner first.
    need (TableNamespace.idOK n)
    failure "42704"
  | .owner .publicRole => throw .outside
  | .owner _ => failure "42704"

/-- Resolve the role filter before looking up either tablespace. Missing
spaces, pg_global and identical source and destination are decided before
scanning relations, so the resolved filter cannot affect these branches. -/
private def moveAll (cmd : RelationAlteration) : Lookup Effect := do
  let .allInTablespace src roles dest nowait := cmd.target | throw .outside
  need ([RelationCommandKind.table,.index,.materializedView].contains cmd.kind &&
    TableNamespace.idOK src && TableNamespace.idOK dest)
  for role in roles do
    match role with
    | .named n =>
      need (TableNamespace.idOK n)
      if !roleNames.contains n then failure "42704"
    | .publicRole => throw .outside
    | _ => pure ()
  let state : RelationAlterContract.State :=
    ⟨"postgres",[],[],[],[],[],tablespaces,tablespaces,"pg_default",[],true,none⟩
  let resolved := {cmd with target := .allInTablespace src [] dest nowait}
  match RelationAlterContract.evaluate state resolved with
  | .error (.rejected code) => failure code
  | .ok _ =>
    need (src == "pg_default" && dest == src)
    return .maintenance "move all (same tablespace)" src
  | _ => throw .outside

private def stockRelation (index : Bool) (r : ConstraintRef) : Bool :=
  r.database.isNone &&
    if r.schema == some "pg_toast" then
      ["pg_toast_1260","pg_toast_826"].any fun n => r.name == if index then n ++ "_index" else n
    else r.schema.all (· == "pg_catalog") && (if index then indexes else heaps).contains r.name

private def indexCommand (cmd : IndexMaintenance) : Lookup Effect := do
  -- The option list is decoded before opening any relation. Check
  -- the first key independently of its value, omitting arguments so
  -- that only an unrecognized name can produce this syntax error.
  let (cluster,opts) := match cmd with
    | .cluster opts _ => (true,opts)
    | .reindex opts _ => (false,opts)
  if let first :: _ := opts then
    if let .error .syntax := MaintenanceContract.Indexes.flags cluster [⟨first.name.toLower,.omitted⟩] then
      failure "42601"
  if cluster then
    if let .error .syntax := MaintenanceContract.Indexes.flags true opts then failure "42601"
  match cmd with
  | .cluster flags none => do
    let .ok _ := MaintenanceContract.Indexes.flags true flags | throw .outside
    return .maintenance "cluster" ""
  | .cluster [] (some (rel,some idx)) => do
    need (stockRelation false rel &&
      ((rel.name == "pg_class" && idx == "pg_class_oid_index") ||
       (rel.schema == some "pg_toast" && idx == rel.name ++ "_index")))
    return .maintenance "cluster" rel.name
  | .cluster flags (some (rel,_)) => do
    let .ok _ := MaintenanceContract.Indexes.flags true flags | throw .outside
    need (rel.database.isNone && (QueryLookup.relation rel.schema rel.name).isSome)
    failure "42P01"
  | .reindex [] (.database system none) =>
    pure (.maintenance (if system then "reindex system" else "reindex database") "postgres")
  | .reindex options target => do
    let (spaces,flags) := options.partition (·.name == "tablespace")
    let .ok settings := MaintenanceContract.Indexes.flags false flags | throw .outside
    match target with
    | .index r | .table r =>
      let index := target matches .index _
      need (stockRelation index r)
      if settings.concurrently then failure "0A000"
      if let [⟨_,.text "pg_global"⟩] := spaces then
        if r.name == "pg_authid" then failure "0A000"
      need spaces.isEmpty
      return .maintenance (if index then "reindex index" else "reindex table") r.name
    | .schema "pg_catalog" =>
      need spaces.isEmpty
      return .maintenance (if settings.concurrently then "reindex schema concurrently" else "reindex schema") "pg_catalog"
    | _ => throw .outside

/-- The size reader also accepts a space separating the integer from
the unit. Only decimal magnitudes are passed to the existing option rules. -/
private def normalizeSize (o : MaintenanceOption) : MaintenanceOption :=
  if o.name != "buffer_usage_limit" then o else
  match o.value with
  | .text s =>
    match s.splitOn " " with
    | [n,u] => if !n.isEmpty && n.toList.all Char.isDigit && ["kB","MB","GB"].contains u then
        {o with value := .text (n ++ u)} else o
    | _ => o
  | .numeric s =>
    if s.toList.all Char.isDigit && !s.startsWith "0" then {o with value := .text s} else o
  | _ => o

private def vacuum (m : Maintenance) : Lookup Effect := do
  if !m.vacuum && m.options.isEmpty then
    for t in m.targets do
      let ⟨rel,[]⟩ := t | throw .outside
      if rel.database.isNone && (QueryLookup.relation rel.schema rel.name).isSome then failure "42P01"
      need (stockRelation false rel && rel.schema != some "pg_toast")
  let [⟨r,[]⟩] := m.targets | throw .outside
  let opts := m.options.map normalizeSize
  need (opts.all (fun o => ["buffer_usage_limit","analyze","full"].contains o.name) &&
    (opts.map (·.name)).eraseDups.length == opts.length)
  match MaintenanceContract.interpret {m with options := opts} with
  | .error .combination => failure "0A000"
  | .error .value => failure "22023"
  | .error _ => throw .outside
  | .ok s =>
    if r.database.isNone && (QueryLookup.relation r.schema r.name).isSome then failure "42P01"
    need (stockRelation false r && r.schema != some "pg_toast")
    return .maintenance (if !m.vacuum then "analyze" else if s.full then "vacuum full"
      else if s.analyze then "vacuum analyze" else "vacuum") r.name

/-- Project the file-input domain for a single reviewed GUC operation. -/
def parameter (name : Name) (args : Option (List ConfigValue)) :
    Lookup SystemConfigContract.Parameter := do
  let fixed := ["block_size","config_file","ssl_renegotiation_limit"].contains name
  let domain : SystemConfigContract.Domain ← match name with
    | "work_mem" => pure (.integer 64 2147483647)
    | "autovacuum_freeze_max_age" => pure (.integer 100000 2000000000)
    | "shared_buffers" => pure (.integer 16 1073741823)
    | "ignore_system_indexes" | "autovacuum" | "jit_debugging_support"
    | "enable_seqscan" | "enable_indexscan" => pure .boolean
    | "log_min_messages" =>
      -- debug is a hidden alias of debug2. ALTER SYSTEM preserves the
      -- supplied spelling even though SHOW canonicalizes the enum.
      pure (.enumerated ["debug5","debug4","debug3","debug2","debug1","debug",
        "info","notice","warning","error","log","fatal","panic"])
    | "autovacuum_work_mem" =>
      -- GUC rejects nonnegative values below 64 at runtime for work_mem,
      -- while ALTER SYSTEM checks this parameter's file-input domain.
      pure (.integer (-1) 2147483647)
    | "application_name" =>
      if let some xs := args then
        let [v] := xs | throw .outside
        let s := SystemConfigContract.spelling v
        need (s.utf8ByteSize < 64 && s.toList.all (fun c => c.toNat ≥ 32 && c.toNat < 127))
        pure (.enumerated [s])
      else pure .opaque
    | "lc_messages" | "datestyle" | "max_stack_depth" =>
      -- Under the profile's 8 MiB stack limit and PostgreSQL's
      -- 512 KiB slop, larger whole-MiB settings fail the assignment hook.
      if name == "max_stack_depth" then
        if let some [.text s] := args then
          if s.endsWith "MB" then
            if let some n := (s.dropEnd 2).toString.toNat? then
              if toString n ++ "MB" == s && n ≥ 8 then failure "22023"
      let values := match name with
        | "lc_messages" => ["C","POSIX"]
        | "datestyle" => ["ISO, MDY","ISO, DMY","ISO, YMD"]
        | _ => ["100kB","128kB","256kB"] ++
          (List.range 7).map (fun n => toString (n + 1) ++ "MB")
      if let some xs := args then
        let [.text value] := xs | throw .outside
        need (values.contains value)
      pure (.enumerated values)
    | _ =>
      need (fixed || (args.isNone && ["autovacuum_multixact_freeze_max_age","temp_file_limit","application_name"].contains name))
      pure .opaque
  return ⟨name,!fixed,true,domain⟩

private def configuration (cmd : SystemConfig) : Lookup Effect := do
  let mut params := []
  if cmd != .resetAll then
    let (parts,values) := match cmd with
      | .set path xs => (path,xs)
      | .reset path => (path,none)
      | .resetAll => ([],none)
    need (parts.all TableNamespace.idOK)
    if parts.length > 1 then
      need ((parts.head?.map String.toLower) != some "plpgsql")
      failure "42704"
    let [key] := parts | throw .outside
    let name := key.toLower
    if ParameterNames.registered? name == some false then failure "42704"
    params := [← parameter name values]
  let before : SystemConfigContract.State := ⟨true,params,[]⟩
  need (SystemConfigContract.wellFormed before)
  match SystemConfigContract.transition before .idle cmd with
  | .ok after =>
    need (SystemConfigContract.wellFormed after)
    return .configuration after.entries
  | .error .fixed => failure "55P02"
  | .error .value => failure "22023"
  | _ => throw .outside

namespace IntegerCasts
open ConversionContract

/-- Restrict lookup to the two stock types and their cast addresses.
Both endpoints are pinned, so the dependency projection is empty. -/
def before : State :=
  ⟨true,["pg_catalog","public"],["pg_catalog","public"],["int4","_int4"],[],
    [⟨23,"pg_catalog","int4","b",true,true,true,true,some 1007,false,4,true,"i"⟩,
     ⟨1007,"pg_catalog","_int4","b",true,true,true,true,none,true,-1,false,"i"⟩],[],[],[],[],none⟩

private def integerName : RoutineTargetType → Bool
  | .named t => t.base.name == .int && t.base.modifiers.isEmpty
  | _ => false

theorem noBinaryTransition {s : State} {a b : RoutineTargetType} {x y : TypeEntry}
    (ha : resolveType s a = .ok x) (hb : resolveType s b = .ok y) (bad : binaryCompatible x y = false) :
    ¬ Transition s (.createCast a b .binary ctx) after := by
  intro step
  cases step with
  | createCast _ _ _ _ _ _ _ how => cases how <;> simp_all

private def incompatible (a b : RoutineTargetType) (ctx : CastContext) :
    Option (PLift (∀ after, ¬ Transition before (.createCast a b .binary ctx) after)) := do
  match ha : resolveType before a, hb : resolveType before b with
  | .ok x, .ok y =>
    if bad : binaryCompatible x y = false then return ⟨fun _ => noBinaryTransition ha hb bad⟩
    none
  | _,_ => none

def decide (cmd : ConversionDDL) : Lookup Effect := do
  match cmd with
  | .createCast a b .binary ctx =>
    need (integerName a && integerName b)
    if (incompatible a b ctx).isSome then failure "42P17"
  | .createCast a b .inout _ | .dropCast _ a b _ => need (integerName a && integerName b)
  | _ => throw .outside
  if (refuteIdentity? before cmd "42P17").isSome then failure "42P17"
  if (refuteIdentity? before cmd "42704").isSome then failure "42704"
  let .ok cert := check (some before) cmd | throw .outside
  return .integerCasts cert.after.casts

end IntegerCasts

/-- Once the requested kind has been excluded, a known stock view,
index or table is a wrong-kind reference. The information schema also
contains real heaps, so consult just its projected view descriptors. -/
private def otherRelation (ns : Option Name) (n : Name) :=
  (ns.all (· == "pg_catalog") && relationNames.contains n) ||
  (ns == some "information_schema" &&
    SystemRelations.informationViews.any (fun v => v.kind == "v" && v.name == n))

/-- DROP checks each relation in written order. An absent predecessor
can be skipped only under IF EXISTS. Ordinary tables and indexes cannot
be removed from the system catalogs with allow_system_table_mods off. -/
private def protectedDrop (cmd : ObjectRemoval) : Lookup Effect := do
  let .relations k concurrent paths := cmd.targets | throw .outside
  need (k == .table || k == .index)
  -- Only the top-level single-index RESTRICT form reaches ordinary
  -- relation lookup. A transaction block changes the first SQLSTATE.
  need (!concurrent || (k == .index && paths.length == 1 && !cmd.cascade))
  for p in paths do
    let (ns,n) ← match p with
      | [n] => pure (none,n)
      | [ns,n] => pure (some ns,n)
      | _ => throw .outside
    need (TableNamespace.idOK n && ns.all TableNamespace.idOK)
    if stockRelation (k == .index) ⟨n,ns,none⟩ then failure "42501"
    -- A mismatched relation kind is reported before the privilege
    -- check, even under IF EXISTS. The inventory contains only heaps,
    -- views and indexes in pg_catalog.
    if otherRelation ns n then failure "42809"
    need (cmd.ifExists && (ns == some "public" ||
      (ns.all (· == "pg_catalog") && !relationNames.contains n)))
  throw .outside

/-- Close only the first relation. Database and schema resolution
precede table lookup, then truncate_check_rel rejects system heaps. -/
private def protectedTruncate (cmd : TruncateTable) : Lookup Effect := do
  let t := cmd.first
  need (TableNamespace.idOK t.name && t.schema.all TableNamespace.idOK && t.database.all TableNamespace.idOK)
  if t.database.any (· != "postgres") then failure "0A000"
  if t.schema.any (fun n => unknownSchema n || n == "pg_temp") then failure "3F000"
  if stockRelation false ⟨t.name,t.schema,none⟩ then failure "42501"
  if otherRelation t.schema t.name then failure "42809"
  throw .outside

private def resolve : Statement → Lookup Effect
  | .routineProperties cmd => routine cmd
  | .extensionDDL cmd => extension cmd
  | .loadLibrary filename => Effect.library <$> Stock.load filename
  | .databaseDDL cmd => database cmd
  | .dropTable n guarded cascade =>
    protectedDrop ⟨.relations .table false [[n]],guarded,cascade⟩
  | .objectRemoval cmd => protectedDrop cmd
  | .truncate cmd => protectedTruncate cmd
  | .tablespaceDDL cmd => tablespace cmd
  | .relationAlteration cmd => moveAll cmd
  | .conversionDDL cmd => IntegerCasts.decide cmd
  | .systemConfig cmd => configuration cmd
  | .indexMaintenance cmd => indexCommand cmd
  | .maintenance cmd => vacuum cmd
  | _ => throw .outside

def evaluate (stmt : Statement) : Option (Except String Effect) :=
  match stmt with
  | .createCollation c => (HostLocales.evaluate c).map (·.map fun p => .collation p.1 p.2)
  | .baseType c => (TypeCreation.base c).map (·.map Effect.typeCreation)
  | .structuredType c => (TypeCreation.check c).map (·.map Effect.typeCreation)
  | _ => match resolve stmt with
    | .ok effect => some (.ok effect)
    | .error (.sql code) => some (.error code)
    | .error .outside => none

end SQLean.InitialCatalog.Administration
