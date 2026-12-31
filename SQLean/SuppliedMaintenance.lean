import SQLean.MaintenanceContract.Targets
import SQLean.SuppliedCreationCatalog

/-! Permission-parametric maintenance for one ordinary table. Resolve
the target before distinguishing work from a warning-only skip. Neither
the role nor an ownership or ACL inventory is inferred from the table. -/
namespace SQLean.SuppliedMaintenance
open Advanced SuppliedCreationCatalog
open MaintenanceContract (Phase Settings)
open MaintenanceContract.Targets (Access Plan)
open Lean (Json toJson)

def profileName := "sqlean-pg16-supplied-maintenance-v0.1"

def conditions := [
  "PostgreSQL 16.15 runs this command at top level on an idle primary backend. The supplied ordinary permanent heaps are visible in public with schema USAGE, implicit pg_catalog precedence and no competing relations, partitions, descendants or concurrent DDL.",
  "A superuser or a role with the privileges of the table owner or database owner is eligible. Otherwise PostgreSQL issues warning 01000 and skips the target. The input does not establish ownership or choose a branch.",
  "The projection preserves table definitions. Page contents, locks, index work, statistics, sampling and execution resources are external."]

private def plain (cmd : Maintenance) :=
  cmd.options.isEmpty || (cmd.vacuum && cmd.options == [⟨"analyze",.omitted⟩])

structure Certificate (schema : String) (cmd : Maintenance) (session : Phase) where
  idle : session = .idle
  snapshot : Snapshot
  decoded : snapshot? schema = some snapshot
  environment : SelectContract.EnvironmentEvidence .basicV37 snapshot.catalog []
  options : plain cmd = true
  settings : Settings
  effective : MaintenanceContract.interpret cmd = .ok settings
  ref : ConstraintRef
  single : cmd.targets = [⟨ref,[]⟩]
  localDB : ref.database = none
  namespaceOK : ref.schema = none ∨ ref.schema = some "public"
  ordinary : InitialCatalog.relationNames.contains ref.name = false
  table : CatalogTable
  bound : snapshot.catalog.filter (fun t => t.matchesReference ref.name ref.schema) = [table]
  identity : table.schema = some "public" ∧ table.name = ref.name

def Certificate.relation (c : Certificate schema cmd session) : PrivilegeContract.ObjectId :=
  ⟨.table,c.table.name,c.table.schema⟩

def Certificate.plan (c : Certificate schema cmd session) (allowed : Bool) : Plan :=
  if allowed then ⟨c.settings.analyze,[(c.relation,[])],[]⟩
  else ⟨c.settings.analyze,[],[c.relation]⟩

/-- Rich inventories refine the compact schema only when the separate
privilege lookup names the same physical table. No eligibility premise
is required. In particular the database owner need not own the table. -/
structure Compatible (c : Certificate schema cmd session) (s : PrivilegeContract.State)
    (a : Access) (obj : PrivilegeContract.Object) : Prop where
  coherent : MaintenanceContract.Targets.legal s a = true
  closed : a.closedRelations.contains c.ref.name = true
  existsNS : s.namespaces.contains "public" = true
  usable : s.usableSchemas.contains "public" = true
  noSequence : s.objects.any (fun o => o.id.name == c.ref.name && o.id.kind == .sequence) = false
  found : PrivilegeContract.resolve s .table c.ref = some obj
  identity : obj.id = c.relation
  columns : obj.columns = c.table.columns.map (·.name)

def Certificate.specialize (c : Certificate schema cmd session) (h : Compatible c s a obj) :
    MaintenanceContract.Targets.Certificate s a session cmd where
  plan := c.plan (MaintenanceContract.Targets.eligible s a obj)
  coherent := h.coherent
  selection := by
    have eq := MaintenanceContract.Targets.singleTable c.options c.single c.effective
      c.localDB c.namespaceOK c.ordinary h.closed h.existsNS h.usable h.noSequence h.found
    rw [h.identity] at eq
    exact (congrArg (fun p => MaintenanceContract.Targets.schedule s a p cmd) c.idle).trans eq

theorem Certificate.agrees (c : Certificate schema cmd session) (h : Compatible c s a obj)
    (rich : MaintenanceContract.Targets.Certificate s a session cmd) :
    rich.plan = c.plan (MaintenanceContract.Targets.eligible s a obj) :=
  MaintenanceContract.Targets.unique rich (c.specialize h)

def check? (schema : String) (cmd : Maintenance) (session : Phase := .idle) :
    Option (Certificate schema cmd session) := do
  if admitted : session = .idle ∧ plain cmd = true then
    match single : cmd.targets with
    | [⟨r,[]⟩] =>
      if valid : r.database = none ∧ (r.schema = none ∨ r.schema = some "public") ∧
          InitialCatalog.relationNames.contains r.name = false then
        let some ⟨snap,decoded⟩ := (snapshot? schema).attach | none
        match bound : snap.catalog.filter (fun t => t.matchesReference r.name r.schema) with
        | [t] =>
          if identity : t.schema = some "public" ∧ t.name = r.name then
            let env ← (SelectContract.checkEnvironment .basicV37 snap.catalog []).toOption
            match effective : MaintenanceContract.interpret cmd with
            | .ok settings =>
              return ⟨admitted.1,snap,decoded,env.down,admitted.2,settings,effective,r,single,
                valid.1,valid.2.1,valid.2.2,t,bound,identity⟩
            | .error _ => none
        | _ => none
    | _ => none
  none

def Certificate.report (c : Certificate schema cmd session) : Json :=
  Json.mkObj [("vacuum",toJson cmd.vacuum),
    ("ifEligible",Json.mkObj (MaintenanceContract.Targets.fields (c.plan true))),
    ("otherwise",Json.mkObj (("warning",toJson "01000") :: MaintenanceContract.Targets.fields (c.plan false)))]

structure Checked (schema source : String) where
  grammar : PostgresGrammar.Parsed source
  actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none
  cmd : Maintenance
  parsed : Advanced.parse source = .ok (.maintenance cmd)
  proof : Certificate schema cmd .idle

def parsePostgreSQL? (schema source : String) : Option (Checked schema source) := do
  let grammar ← (PostgresGrammar.parse source 1000000).toOption
  if actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none then
    match parsed : Advanced.parse source with
    | .ok (.maintenance cmd) => return ⟨grammar,actions,cmd,parsed,← check? schema cmd⟩
    | _ => none
  else none

end SQLean.SuppliedMaintenance
