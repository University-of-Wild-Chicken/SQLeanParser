import SQLean.InitialCatalog.Access

/-! PostgreSQL 16.15 functions with explicit initial ACLs. For each
listed name this inventory covers every overload in pg_catalog. A NULL
proacl elsewhere cannot be inferred from an absent entry here. -/
namespace SQLean.InitialCatalog.RoutineAcl
open Advanced
open ConversionContract (Lookup)

structure Entry where
  oid : Nat
  name : Name
  inputs : List Nat
  outputs : List Nat
  recipient : Option Name

/-- All 62 functions have the bootstrap owner as grantor and first
recipient. The ten functions with another grantee grant EXECUTE only,
without grant option. In these definitions all OUT modes follow IN. -/
def inventory : List Entry :=
  [⟨765,"lo_export",[26,25],[],none⟩,
   ⟨764,"lo_import",[25],[],none⟩,
   ⟨767,"lo_import",[25,26],[],none⟩,
   ⟨2172,"pg_backup_start",[25,16],[],none⟩,
   ⟨2739,"pg_backup_stop",[16],[3220,25,25],none⟩,
   ⟨3400,"pg_config",[],[25,25],none⟩,
   ⟨3098,"pg_create_restore_point",[25],[],none⟩,
   ⟨3800,"pg_current_logfile",[],[],none⟩,
   ⟨3801,"pg_current_logfile",[25],[],none⟩,
   ⟨2282,"pg_get_backend_memory_contexts",[],[25,25,25,23,20,20,20,20,20],some "pg_read_all_stats"⟩,
   ⟨5052,"pg_get_shmem_allocations",[],[25,20,20,20],some "pg_read_all_stats"⟩,
   ⟨3401,"pg_hba_file_rules",[],[23,25,23,25,1009,1009,25,25,25,1009,25],none⟩,
   ⟨6250,"pg_ident_file_mappings",[],[23,25,23,25,25,25,25],none⟩,
   ⟨4543,"pg_log_backend_memory_contexts",[23],[],none⟩,
   ⟨6305,"pg_log_standby_snapshot",[],[],none⟩,
   ⟨5031,"pg_ls_archive_statusdir",[],[25,20,1184],some "pg_monitor"⟩,
   ⟨2625,"pg_ls_dir",[25],[],none⟩,
   ⟨3297,"pg_ls_dir",[25,16,16],[],none⟩,
   ⟨3353,"pg_ls_logdir",[],[25,20,1184],some "pg_monitor"⟩,
   ⟨6271,"pg_ls_logicalmapdir",[],[25,20,1184],some "pg_monitor"⟩,
   ⟨6270,"pg_ls_logicalsnapdir",[],[25,20,1184],some "pg_monitor"⟩,
   ⟨6272,"pg_ls_replslotdir",[25],[25,20,1184],some "pg_monitor"⟩,
   ⟨5029,"pg_ls_tmpdir",[],[25,20,1184],some "pg_monitor"⟩,
   ⟨5030,"pg_ls_tmpdir",[26],[25,20,1184],some "pg_monitor"⟩,
   ⟨3354,"pg_ls_waldir",[],[25,20,1184],some "pg_monitor"⟩,
   ⟨3436,"pg_promote",[16,23],[],none⟩,
   ⟨3295,"pg_read_binary_file",[25,20,20,16],[],none⟩,
   ⟨3827,"pg_read_binary_file",[25,20,20],[],none⟩,
   ⟨3828,"pg_read_binary_file",[25],[],none⟩,
   ⟨6209,"pg_read_binary_file",[25,16],[],none⟩,
   ⟨2624,"pg_read_file",[25,20,20],[],none⟩,
   ⟨3293,"pg_read_file",[25,20,20,16],[],none⟩,
   ⟨3826,"pg_read_file",[25],[],none⟩,
   ⟨6208,"pg_read_file",[25,16],[],none⟩,
   ⟨2621,"pg_reload_conf",[],[],none⟩,
   ⟨6012,"pg_replication_origin_advance",[25,3220],[],none⟩,
   ⟨6003,"pg_replication_origin_create",[25],[],none⟩,
   ⟨6004,"pg_replication_origin_drop",[25],[],none⟩,
   ⟨6005,"pg_replication_origin_oid",[25],[],none⟩,
   ⟨6013,"pg_replication_origin_progress",[25,16],[],none⟩,
   ⟨6008,"pg_replication_origin_session_is_setup",[],[],none⟩,
   ⟨6009,"pg_replication_origin_session_progress",[16],[],none⟩,
   ⟨6007,"pg_replication_origin_session_reset",[],[],none⟩,
   ⟨6006,"pg_replication_origin_session_setup",[25],[],none⟩,
   ⟨6011,"pg_replication_origin_xact_reset",[],[],none⟩,
   ⟨6010,"pg_replication_origin_xact_setup",[3220,1184],[],none⟩,
   ⟨2622,"pg_rotate_logfile",[],[],none⟩,
   ⟨3329,"pg_show_all_file_settings",[],[25,23,23,25,25,16,25],none⟩,
   ⟨6014,"pg_show_replication_origin_status",[],[26,25,3220,3220],none⟩,
   ⟨2623,"pg_stat_file",[25],[20,1184,1184,1184,1184,16],none⟩,
   ⟨3307,"pg_stat_file",[25,16],[20,1184,1184,1184,1184,16],none⟩,
   ⟨6230,"pg_stat_have_stats",[25,26,26],[],none⟩,
   ⟨2274,"pg_stat_reset",[],[],none⟩,
   ⟨6170,"pg_stat_reset_replication_slot",[25],[],none⟩,
   ⟨3775,"pg_stat_reset_shared",[25],[],none⟩,
   ⟨3777,"pg_stat_reset_single_function_counters",[26],[],none⟩,
   ⟨3776,"pg_stat_reset_single_table_counters",[26],[],none⟩,
   ⟨2307,"pg_stat_reset_slru",[25],[],none⟩,
   ⟨6232,"pg_stat_reset_subscription_stats",[26],[],none⟩,
   ⟨2848,"pg_switch_wal",[],[],none⟩,
   ⟨3071,"pg_wal_replay_pause",[],[],none⟩,
   ⟨3072,"pg_wal_replay_resume",[],[],none⟩]

def Entry.row (r : Entry) : Access.Row :=
  {kind := "routine", name := toString r.oid, grantor := Access.actor
   rights := (Access.actor :: r.recipient.toList).map fun role => ⟨some role,"execute",false⟩}

theorem Entry.direct (r : Entry) (g : DefaultPrivilegeContract.Right) (h : g ∈ r.row.rights) :
    g.privilege = "execute" ∧ g.grantable = false ∧ g.grantee.isSome = true := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact ⟨rfl,rfl,rfl⟩

/-- An omitted argument list admits every overload of the requested kind.
An explicit list always attempts an input-only match. ROUTINE additionally
matches the full signature if every argument mode is unspecified. No
function in the inventory is a procedure. -/
def matchesTarget (kind : DroppedRoutineKind) (target : RoutineTarget) (ids : List Nat)
    (r : Entry) : Bool :=
  match target.arguments with
  | none => kind != .procedure
  | some args =>
    r.inputs == ids || (kind == .routine && args.all (·.mode == .unspecified) &&
      r.inputs ++ r.outputs == ids)

def resolve (kind : DroppedRoutineKind) (t : RoutineTarget) : Lookup Access.Row := do
  let inputs := (t.arguments.getD []).filter (·.mode != .output)
  Access.known (inputs.length ≤ 100) "54023"
  let ids ← inputs.mapM RoutineLookup.inputOid
  let (ns,name) ← RoutineLookup.namespaceOf t.path
  Access.known (ns != some "public") "42883"
  let candidates := inventory.filter (·.name == name)
  -- Preserve previously modeled overloads in mixed target lists.
  if candidates.isEmpty then return ← Access.routine kind t
  let hits := candidates.filter (matchesTarget kind t ids)
  let some hit := hits.head? | throw (.sql "42883")
  Access.known (hits.length == 1) "42725"
  Access.known (kind != .procedure) "42809"
  return hit.row

def relevant (t : RoutineTarget) : Bool :=
  t.path.getLast?.any fun n => inventory.any (·.name == n)

def update (edit : PrivilegeEdit) (rights : List Name) (users : List (Option Name))
    (r : Access.Row) : Lookup Access.Row := do
  let next ← Access.change edit rights users r.rights
  return {r with rights := next}

def rowIdentity (r : Access.Row) := (r.kind,r.name,r.column,r.grantor)

/-- A successful edit leaves every target address and grantor in
place, even when revocation removes the last ACL item. -/
theorem update_identities {edit : PrivilegeEdit} {rights : List Name} {users : List (Option Name)}
    {before after : List Access.Row} (ok : before.mapM (update edit rights users) = .ok after) :
    after.map rowIdentity = before.map rowIdentity := by
  induction before generalizing after with
  | nil => cases ok; rfl
  | cons r rs ih =>
    rw [List.mapM_cons] at ok
    cases h : Access.change edit rights users r.rights <;>
      cases t : rs.mapM (update edit rights users) <;>
      simp only [update, Bind.bind, Except.bind, pure, Except.pure, h, t] at ok
    all_goals try contradiction
    cases ok
    exact congrArg (List.cons (rowIdentity r)) (ih t)

/-- Resolve the grantor, targets, recipients and privilege mask in that
order. Multiple references to one pg_proc OID affect a single direct
ACL. Retain unaffected grantees and preserve the first target order. -/
def evaluate (cmd : ExtendedPrivileges) : Lookup (List Access.Row × List Access.Row) := do
  let .routines kind refs := cmd.targets | throw .outside
  Access.within (refs.any relevant)
  Access.issuer cmd.grantor
  Access.known (refs.all (·.indirection.isEmpty)) "42601"
  let resolved ← refs.mapM (resolve kind)
  let before := resolved.eraseDupsBy (fun a b => a.name == b.name)
  let users ← cmd.grantees.mapM Access.recipient
  let rights := (← Access.lookupResult (ExtendedPrivilegeContract.requested cmd)).map String.toLower
  let after ← before.mapM (update cmd.edit rights users)
  return (before,after)

end SQLean.InitialCatalog.RoutineAcl
