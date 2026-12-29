import SQLean.MaintenanceContract.Targets
import SQLean.MaintenanceContract.Prerequisites
import SQLean.RoutineContract.SQLInstallation
import SQLean.InitialCatalog.Spec

/-! Single-statement maintenance in an explicitly hypothesized system catalog.
The application table list provides neither pg_index rows nor cluster markers.
Do not use this projection when any other input inventory is present. -/
namespace SQLean.MaintenanceContract.Catalog
open Advanced
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15, standalone in postgres as bootstrap superuser sqlean_test with pg_catalog before public. Stock pg_catalog and pg_toast identities, no temporary relations or user tables. Only pg_default and pg_global are installed.",
  "System indexes are live, ready, valid, clusterable and nonpartial. No clustered markers, competing sessions, event triggers or concurrent DDL. Stable catalog OIDs and sufficient storage and locks.",
  "Bulk commands report admission and scope. Direct index lists exclude TOAST companion work. Page layout, statistics, physical file replacement and the amount of work are external."]

def bodyConditions := InitialCatalog.creationConditions ++ conditions ++ [
  "The SQL body is checked at registration and its ANALYZE target is checked for a call as the same superuser. Execution, sampled values and statistics remain external."]

structure IndexRow where
  oid : Nat
  name : Name
  deriving Lean.ToJson

structure Heap where
  schema : Name
  oid : Nat
  name : Name
  shared : Bool
  indexes : List IndexRow
  deriving Lean.ToJson

/-- PostgreSQL 16.15 system heaps and their direct indexes in OID order
within each heap. Include the shared authentication and local default ACL
TOAST targets. The replay checks every row independently on a fresh cluster. -/
def inventory : List Heap :=
  [⟨"pg_catalog",2600,"pg_aggregate",false,[⟨2650,"pg_aggregate_fnoid_index"⟩]⟩,
   ⟨"pg_catalog",2601,"pg_am",false,[⟨2651,"pg_am_name_index"⟩,⟨2652,"pg_am_oid_index"⟩]⟩,
   ⟨"pg_catalog",2602,"pg_amop",false,[⟨2653,"pg_amop_fam_strat_index"⟩,⟨2654,"pg_amop_opr_fam_index"⟩,⟨2756,"pg_amop_oid_index"⟩]⟩,
   ⟨"pg_catalog",2603,"pg_amproc",false,[⟨2655,"pg_amproc_fam_proc_index"⟩,⟨2757,"pg_amproc_oid_index"⟩]⟩,
   ⟨"pg_catalog",2604,"pg_attrdef",false,[⟨2656,"pg_attrdef_adrelid_adnum_index"⟩,⟨2657,"pg_attrdef_oid_index"⟩]⟩,
   ⟨"pg_catalog",1249,"pg_attribute",false,[⟨2658,"pg_attribute_relid_attnam_index"⟩,⟨2659,"pg_attribute_relid_attnum_index"⟩]⟩,
   ⟨"pg_catalog",1261,"pg_auth_members",true,[⟨2694,"pg_auth_members_role_member_index"⟩,⟨2695,"pg_auth_members_member_role_index"⟩,⟨6302,"pg_auth_members_grantor_index"⟩,⟨6303,"pg_auth_members_oid_index"⟩]⟩,
   ⟨"pg_catalog",1260,"pg_authid",true,[⟨2676,"pg_authid_rolname_index"⟩,⟨2677,"pg_authid_oid_index"⟩]⟩,
   ⟨"pg_catalog",2605,"pg_cast",false,[⟨2660,"pg_cast_oid_index"⟩,⟨2661,"pg_cast_source_target_index"⟩]⟩,
   ⟨"pg_catalog",1259,"pg_class",false,[⟨2662,"pg_class_oid_index"⟩,⟨2663,"pg_class_relname_nsp_index"⟩,⟨3455,"pg_class_tblspc_relfilenode_index"⟩]⟩,
   ⟨"pg_catalog",3456,"pg_collation",false,[⟨3085,"pg_collation_oid_index"⟩,⟨3164,"pg_collation_name_enc_nsp_index"⟩]⟩,
   ⟨"pg_catalog",2606,"pg_constraint",false,[⟨2579,"pg_constraint_conparentid_index"⟩,⟨2664,"pg_constraint_conname_nsp_index"⟩,⟨2665,"pg_constraint_conrelid_contypid_conname_index"⟩,⟨2666,"pg_constraint_contypid_index"⟩,⟨2667,"pg_constraint_oid_index"⟩]⟩,
   ⟨"pg_catalog",2607,"pg_conversion",false,[⟨2668,"pg_conversion_default_index"⟩,⟨2669,"pg_conversion_name_nsp_index"⟩,⟨2670,"pg_conversion_oid_index"⟩]⟩,
   ⟨"pg_catalog",1262,"pg_database",true,[⟨2671,"pg_database_datname_index"⟩,⟨2672,"pg_database_oid_index"⟩]⟩,
   ⟨"pg_catalog",2964,"pg_db_role_setting",true,[⟨2965,"pg_db_role_setting_databaseid_rol_index"⟩]⟩,
   ⟨"pg_catalog",826,"pg_default_acl",false,[⟨827,"pg_default_acl_role_nsp_obj_index"⟩,⟨828,"pg_default_acl_oid_index"⟩]⟩,
   ⟨"pg_catalog",2608,"pg_depend",false,[⟨2673,"pg_depend_depender_index"⟩,⟨2674,"pg_depend_reference_index"⟩]⟩,
   ⟨"pg_catalog",2609,"pg_description",false,[⟨2675,"pg_description_o_c_o_index"⟩]⟩,
   ⟨"pg_catalog",3501,"pg_enum",false,[⟨3502,"pg_enum_oid_index"⟩,⟨3503,"pg_enum_typid_label_index"⟩,⟨3534,"pg_enum_typid_sortorder_index"⟩]⟩,
   ⟨"pg_catalog",3466,"pg_event_trigger",false,[⟨3467,"pg_event_trigger_evtname_index"⟩,⟨3468,"pg_event_trigger_oid_index"⟩]⟩,
   ⟨"pg_catalog",3079,"pg_extension",false,[⟨3080,"pg_extension_oid_index"⟩,⟨3081,"pg_extension_name_index"⟩]⟩,
   ⟨"pg_catalog",2328,"pg_foreign_data_wrapper",false,[⟨112,"pg_foreign_data_wrapper_oid_index"⟩,⟨548,"pg_foreign_data_wrapper_name_index"⟩]⟩,
   ⟨"pg_catalog",1417,"pg_foreign_server",false,[⟨113,"pg_foreign_server_oid_index"⟩,⟨549,"pg_foreign_server_name_index"⟩]⟩,
   ⟨"pg_catalog",3118,"pg_foreign_table",false,[⟨3119,"pg_foreign_table_relid_index"⟩]⟩,
   ⟨"pg_catalog",2610,"pg_index",false,[⟨2678,"pg_index_indrelid_index"⟩,⟨2679,"pg_index_indexrelid_index"⟩]⟩,
   ⟨"pg_catalog",2611,"pg_inherits",false,[⟨2187,"pg_inherits_parent_index"⟩,⟨2680,"pg_inherits_relid_seqno_index"⟩]⟩,
   ⟨"pg_catalog",3394,"pg_init_privs",false,[⟨3395,"pg_init_privs_o_c_o_index"⟩]⟩,
   ⟨"pg_catalog",2612,"pg_language",false,[⟨2681,"pg_language_name_index"⟩,⟨2682,"pg_language_oid_index"⟩]⟩,
   ⟨"pg_catalog",2613,"pg_largeobject",false,[⟨2683,"pg_largeobject_loid_pn_index"⟩]⟩,
   ⟨"pg_catalog",2995,"pg_largeobject_metadata",false,[⟨2996,"pg_largeobject_metadata_oid_index"⟩]⟩,
   ⟨"pg_catalog",2615,"pg_namespace",false,[⟨2684,"pg_namespace_nspname_index"⟩,⟨2685,"pg_namespace_oid_index"⟩]⟩,
   ⟨"pg_catalog",2616,"pg_opclass",false,[⟨2686,"pg_opclass_am_name_nsp_index"⟩,⟨2687,"pg_opclass_oid_index"⟩]⟩,
   ⟨"pg_catalog",2617,"pg_operator",false,[⟨2688,"pg_operator_oid_index"⟩,⟨2689,"pg_operator_oprname_l_r_n_index"⟩]⟩,
   ⟨"pg_catalog",2753,"pg_opfamily",false,[⟨2754,"pg_opfamily_am_name_nsp_index"⟩,⟨2755,"pg_opfamily_oid_index"⟩]⟩,
   ⟨"pg_catalog",6243,"pg_parameter_acl",true,[⟨6246,"pg_parameter_acl_parname_index"⟩,⟨6247,"pg_parameter_acl_oid_index"⟩]⟩,
   ⟨"pg_catalog",3350,"pg_partitioned_table",false,[⟨3351,"pg_partitioned_table_partrelid_index"⟩]⟩,
   ⟨"pg_catalog",3256,"pg_policy",false,[⟨3257,"pg_policy_oid_index"⟩,⟨3258,"pg_policy_polrelid_polname_index"⟩]⟩,
   ⟨"pg_catalog",1255,"pg_proc",false,[⟨2690,"pg_proc_oid_index"⟩,⟨2691,"pg_proc_proname_args_nsp_index"⟩]⟩,
   ⟨"pg_catalog",6104,"pg_publication",false,[⟨6110,"pg_publication_oid_index"⟩,⟨6111,"pg_publication_pubname_index"⟩]⟩,
   ⟨"pg_catalog",6237,"pg_publication_namespace",false,[⟨6238,"pg_publication_namespace_oid_index"⟩,⟨6239,"pg_publication_namespace_pnnspid_pnpubid_index"⟩]⟩,
   ⟨"pg_catalog",6106,"pg_publication_rel",false,[⟨6112,"pg_publication_rel_oid_index"⟩,⟨6113,"pg_publication_rel_prrelid_prpubid_index"⟩,⟨6116,"pg_publication_rel_prpubid_index"⟩]⟩,
   ⟨"pg_catalog",3541,"pg_range",false,[⟨2228,"pg_range_rngmultitypid_index"⟩,⟨3542,"pg_range_rngtypid_index"⟩]⟩,
   ⟨"pg_catalog",6000,"pg_replication_origin",true,[⟨6001,"pg_replication_origin_roiident_index"⟩,⟨6002,"pg_replication_origin_roname_index"⟩]⟩,
   ⟨"pg_catalog",2618,"pg_rewrite",false,[⟨2692,"pg_rewrite_oid_index"⟩,⟨2693,"pg_rewrite_rel_rulename_index"⟩]⟩,
   ⟨"pg_catalog",3596,"pg_seclabel",false,[⟨3597,"pg_seclabel_object_index"⟩]⟩,
   ⟨"pg_catalog",2224,"pg_sequence",false,[⟨5002,"pg_sequence_seqrelid_index"⟩]⟩,
   ⟨"pg_catalog",1214,"pg_shdepend",true,[⟨1232,"pg_shdepend_depender_index"⟩,⟨1233,"pg_shdepend_reference_index"⟩]⟩,
   ⟨"pg_catalog",2396,"pg_shdescription",true,[⟨2397,"pg_shdescription_o_c_index"⟩]⟩,
   ⟨"pg_catalog",3592,"pg_shseclabel",true,[⟨3593,"pg_shseclabel_object_index"⟩]⟩,
   ⟨"pg_catalog",2619,"pg_statistic",false,[⟨2696,"pg_statistic_relid_att_inh_index"⟩]⟩,
   ⟨"pg_catalog",3381,"pg_statistic_ext",false,[⟨3379,"pg_statistic_ext_relid_index"⟩,⟨3380,"pg_statistic_ext_oid_index"⟩,⟨3997,"pg_statistic_ext_name_index"⟩]⟩,
   ⟨"pg_catalog",3429,"pg_statistic_ext_data",false,[⟨3433,"pg_statistic_ext_data_stxoid_inh_index"⟩]⟩,
   ⟨"pg_catalog",6100,"pg_subscription",true,[⟨6114,"pg_subscription_oid_index"⟩,⟨6115,"pg_subscription_subname_index"⟩]⟩,
   ⟨"pg_catalog",6102,"pg_subscription_rel",false,[⟨6117,"pg_subscription_rel_srrelid_srsubid_index"⟩]⟩,
   ⟨"pg_catalog",1213,"pg_tablespace",true,[⟨2697,"pg_tablespace_oid_index"⟩,⟨2698,"pg_tablespace_spcname_index"⟩]⟩,
   ⟨"pg_catalog",3576,"pg_transform",false,[⟨3574,"pg_transform_oid_index"⟩,⟨3575,"pg_transform_type_lang_index"⟩]⟩,
   ⟨"pg_catalog",2620,"pg_trigger",false,[⟨2699,"pg_trigger_tgconstraint_index"⟩,⟨2701,"pg_trigger_tgrelid_tgname_index"⟩,⟨2702,"pg_trigger_oid_index"⟩]⟩,
   ⟨"pg_catalog",3602,"pg_ts_config",false,[⟨3608,"pg_ts_config_cfgname_index"⟩,⟨3712,"pg_ts_config_oid_index"⟩]⟩,
   ⟨"pg_catalog",3603,"pg_ts_config_map",false,[⟨3609,"pg_ts_config_map_index"⟩]⟩,
   ⟨"pg_catalog",3600,"pg_ts_dict",false,[⟨3604,"pg_ts_dict_dictname_index"⟩,⟨3605,"pg_ts_dict_oid_index"⟩]⟩,
   ⟨"pg_catalog",3601,"pg_ts_parser",false,[⟨3606,"pg_ts_parser_prsname_index"⟩,⟨3607,"pg_ts_parser_oid_index"⟩]⟩,
   ⟨"pg_catalog",3764,"pg_ts_template",false,[⟨3766,"pg_ts_template_tmplname_index"⟩,⟨3767,"pg_ts_template_oid_index"⟩]⟩,
   ⟨"pg_catalog",1247,"pg_type",false,[⟨2703,"pg_type_oid_index"⟩,⟨2704,"pg_type_typname_nsp_index"⟩]⟩,
   ⟨"pg_catalog",1418,"pg_user_mapping",false,[⟨174,"pg_user_mapping_oid_index"⟩,⟨175,"pg_user_mapping_user_server_index"⟩]⟩,
   ⟨"pg_toast",4175,"pg_toast_1260",true,[⟨4176,"pg_toast_1260_index"⟩]⟩,
   ⟨"pg_toast",4143,"pg_toast_826",false,[⟨4144,"pg_toast_826_index"⟩]⟩]

private def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return Targets.compact source && obj.get? "tables" == some (.arr #[])

private def heap? (r : ConstraintRef) : Option Heap := do
  guard r.database.isNone
  inventory.find? fun h => h.schema == r.schema.getD "pg_catalog" && h.name == r.name

private def index? (r : ConstraintRef) : Option (Heap × IndexRow) := do
  guard r.database.isNone
  inventory.findSome? fun h => do
    guard (h.schema == r.schema.getD "pg_catalog")
    return (h, ← h.indexes.find? (·.name == r.name))

/-- For a named index, retain the selected index separately from the
table's full list. A table-level rebuild operates on the full direct list.
Database and schema work is deliberately represented by its scope. -/
structure Plan where
  action : String
  scope : String
  target : Option Name
  heap : Option Heap := none
  index : Option IndexRow := none
  issue : Option String := none

private def vacuum? (m : Maintenance) : Option Plan := do
  let [⟨r,[]⟩] := m.targets | none
  guard (m.options.all (fun o => ["full","analyze","verbose"].contains o.name) &&
    (m.options.map (·.name)).Nodup)
  let settings ← (interpret m).toOption
  let h ← heap? r
  guard (h.schema == "pg_catalog")
  let action := if !m.vacuum then "analyze"
    else if settings.full then (if settings.analyze then "vacuum full analyze" else "vacuum full")
    else if settings.analyze then "vacuum analyze" else "vacuum"
  return {action, scope := "table", target := some h.name, heap := some h}

private def cluster? (opts : List MaintenanceOption) (target : Option (ConstraintRef × Option Name)) :
    Option Plan := do
  let _ ← (Indexes.flags true opts).toOption
  let some (r,idx) := target | return {action := "cluster", scope := "all", target := none}
  let h ← heap? r
  let base : Plan := {action := "cluster", scope := "table", target := some h.name, heap := some h}
  -- This inventory has no previously marked candidate. An explicit
  -- index is looked up in the namespace of the specified table.
  let some name := idx | return {base with issue := some "42704"}
  let some ix := h.indexes.find? (·.name == name) | do
    guard (h.schema == "pg_catalog")
    let code := if InitialCatalog.relationNames.contains name then "42809" else "42704"
    return {base with issue := some code}
  return {base with index := some ix, issue := if h.shared then some "0A000" else none}

/-- Resolve TABLESPACE before the relation lookup and concurrent-index
restriction. In particular a missing tablespace still fails with 42704
when the target is a system relation. Other placements are left open. -/
private def reindex? (options : List MaintenanceOption) (target : RebuildTarget) : Option Plan := do
  let (spaces,flags) := options.partition (·.name == "tablespace")
  let settings ← (Indexes.flags false flags).toOption
  let placement ← match spaces with
    | [] => some none
    | [⟨_,.text n⟩] => do
      guard (TableNamespace.idOK n)
      pure (some n)
    | _ => none
  let base : Plan := match target with
    | .index r => {action := "reindex", scope := "index", target := some r.name}
    | .table r => {action := "reindex", scope := "table", target := some r.name}
    | .schema n => {action := "reindex", scope := "schema", target := some n}
    | .database system n => {
        action := "reindex", scope := if system then "system" else "database"
        target := some (n.getD "postgres")}
  if placement.any (fun n => !["pg_default","pg_global"].contains n) then
    return {base with issue := some "42704"}
  match target with
  | .table r | .index r =>
    let (h,ix) ← match target with
      | .index _ => do
        let (parent,idx) ← index? r
        pure (parent,some idx)
      | _ => do pure (← heap? r,none)
    -- REINDEX cannot move a system relation, even if the chosen
    -- tablespace coincides with the existing physical placement.
    return { base with
      heap := some h, index := ix
      issue := if settings.concurrently || placement.isSome then some "0A000" else none}
  | .schema n =>
    guard placement.isNone
    if ["pg_catalog","pg_toast","public"].contains n then return base
    let some (.rejected "3F000" _) := InitialCatalog.decideStatement (.indexMaintenance (.reindex options target))
      | none
    return {base with issue := some "3F000"}
  | .database system name =>
    guard placement.isNone
    if name.any (· != "postgres") || (system && settings.concurrently) then
      return {base with issue := some "0A000"}
    return base

def resolve? : Advanced.Statement → Option Plan
  | .maintenance m => vacuum? m
  | .indexMaintenance (.cluster opts t) => cluster? opts t
  | .indexMaintenance (.reindex opts t) => reindex? opts t
  | _ => none

structure Certificate (source : String) (stmt : Advanced.Statement) where
  closed : compact source = true
  plan : Plan
  classified : resolve? stmt = some plan

theorem Certificate.unique {s stmt} (a b : Certificate s stmt) : a.plan = b.plan :=
  Option.some.inj (a.classified.symm.trans b.classified)

def check? (source : String) (stmt : Advanced.Statement) : Option (Certificate source stmt) := do
  if h : compact source then
    match eq : resolve? stmt with
    | some p => some ⟨h,p,eq⟩
    | none => none
  else none

def Plan.clusteredAfter (p : Plan) : Option Nat :=
  if p.action == "cluster" && p.issue.isNone then p.index.map (·.oid) else none

theorem Plan.noMarkerOnFailure (p : Plan) (h : p.issue = some state) : p.clusteredAfter = none := by
  simp [clusteredAfter,h]

theorem Plan.markerIdentifiesIndex (p : Plan) (h : p.clusteredAfter = some oid) :
    p.action = "cluster" ∧ p.issue = none ∧ ∃ ix, p.index = some ix ∧ ix.oid = oid := by
  unfold clusteredAfter at h
  split at h
  · rename_i selected
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at selected
    exact ⟨selected.1,selected.2,Option.map_eq_some_iff.mp h⟩
  · contradiction

def Plan.json (p : Plan) : Json := Json.mkObj [
  ("action",toJson p.action),("scope",toJson p.scope),("target",toJson p.target),
  ("heap",toJson p.heap),("index",toJson p.index),("sqlstate",toJson p.issue),
  ("clusteredBefore",Json.null),("clusteredAfter",toJson p.clusteredAfter)]

def Certificate.json {s stmt} (c : Certificate s stmt) := c.plan.json

open RoutineContract.SQLInstallation

/-- The original source must register successfully. ANALYZE admission
is a further check on the relation seen by the caller of that routine. -/
structure Body {source stmt} (schema : String) (req : Request source stmt) where
  ns : Option Name
  name : Name
  identified : req.need = .analyze ns name
  row : LanguageRoutineContract.ProcRow
  registered : req.answer = .valid row
  work : Certificate schema (.maintenance ⟨false,[],[⟨⟨name,ns,none⟩,[]⟩]⟩)
  accepted : work.plan.issue = none

def analyzeBody? {source stmt} (schema : String) (req : Request source stmt) :
    Option (Body schema req) := do
  match identified : req.need with
  | .analyze ns name =>
    match registered : req.answer with
    | .valid row =>
      let work ← check? schema (.maintenance ⟨false,[],[⟨⟨name,ns,none⟩,[]⟩]⟩)
      if ok : work.plan.issue = none then
        return ⟨ns,name,identified,row,registered,work,ok⟩
      else none
    | _ => none
  | _ => none

def Body.json {source stmt schema} {req : Request source stmt} (b : Body schema req) :=
  b.work.json.setObjVal! "stage" (toJson "sql-body")

end SQLean.MaintenanceContract.Catalog
