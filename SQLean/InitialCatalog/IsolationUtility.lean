import SQLean.InitialCatalog.StandaloneUtility

/-! Standalone maintenance and guarded utility commands on the stock cluster.
A compact schema by itself does not imply the cluster assumptions below.
In particular the pg_toast names in an isolation step can have been renamed
by a previous step. Those effects are outside this independent judgment. -/
namespace SQLean.InitialCatalog.IsolationUtility
open Advanced
open Lean (Json toJson)

def conditions := [
  "Standalone top-level command as bootstrap superuser sqlean_test in postgres on a fresh PostgreSQL 16.15 primary. Stock namespaces, catalog heaps and search path, no temporary or application objects.",
  "Every relation and index in pg_toast has a name starting with pg_toast_. No earlier session commands, renames or concurrent DDL are applied.",
  "VACUUM admission excludes lock availability, physical work, statistics and page contents."]

def relevant : Advanced.Statement → Bool
  | .maintenance _ | .indexMaintenance (.reindex ..) | .dropRoutine _ => true
  | _ => false

/-- Validate the option using the same decoder as the ordinary-table
contract. Limit the work to one stock heap, with no column restriction. -/
def freezeTarget? (cmd : Maintenance) : Option Name := do
  let [⟨r,[]⟩] := cmd.targets | none
  let [⟨"freeze",_⟩] := cmd.options | none
  let settings ← (MaintenanceContract.interpret cmd).toOption
  guard (cmd.vacuum && settings.freeze && r.database.isNone &&
    r.schema.all (· == "pg_catalog"))
  return r.name

/-- A tablespace option would require an earlier lookup. -/
private def concurrent (opts : List MaintenanceOption) (r : ConstraintRef) : Bool :=
  (MaintenanceContract.Indexes.flags false opts).toOption.any (·.concurrently) &&
    r.database.isNone && TableNamespace.idOK r.name

inductive Rule : Advanced.Statement → Type where
  | freeze (cmd : Maintenance) (name : Name) (target : freezeTarget? cmd = some name)
      (stock : Administration.heaps.contains name = true) : Rule (.maintenance cmd)
  | missing (opts : List MaintenanceOption) (t : RebuildTarget) (r : ConstraintRef)
      (target : MaintenanceContract.Indexes.requiredRelation? (.reindex opts t) = some r)
      (eligible : concurrent opts r = true) (toast : r.schema = some "pg_toast")
      (outside : r.name.startsWith "pg_toast_" = false) :
      Rule (.indexMaintenance (.reindex opts t))
  | skip (cmd : DropRoutine) (proof : Unchanged (.dropRoutine cmd) [] []) : Rule (.dropRoutine cmd)

private def classify? (stmt : Advanced.Statement) : Option (Rule stmt) :=
  match stmt with
  | .maintenance cmd =>
    match h : freezeTarget? cmd with
    | some n => if stock : Administration.heaps.contains n then some (.freeze cmd n h stock) else none
    | none => none
  | .indexMaintenance (.reindex opts t) =>
    match h : MaintenanceContract.Indexes.requiredRelation? (.reindex opts t) with
    | some r =>
      if valid : concurrent opts r = true ∧ r.schema = some "pg_toast" ∧
          r.name.startsWith "pg_toast_" = false then
        some (.missing opts t r h valid.1 valid.2.1 valid.2.2)
      else none
    | none => none
  | .dropRoutine cmd => do
    guard (cmd.kind == .function && cmd.ifExists && cmd.types.isEmpty && cmd.schema.any unknownSchema)
    let .unchanged proof ← analyze (.dropRoutine cmd) | none
    return .skip cmd proof
  | _ => none

structure Certificate (schema : Option String) (stmt : Advanced.Statement) where
  compact : schema.all StandaloneUtility.accepts = true
  rule : Rule stmt

def check? (schema : Option String) (stmt : Advanced.Statement) : Option (Certificate schema stmt) := do
  if h : schema.all StandaloneUtility.accepts then
    return ⟨h, ← classify? stmt⟩
  none

/-- Both kinds of target require a successful lookup in the same namespace.
No completion of ownership, index or transaction facts can rescue this
command while the stock pg_toast naming invariant holds. -/
theorem Certificate.no_reindex {schema opts t}
    (c : Certificate schema (.indexMaintenance (.reindex opts t)))
    (s : PrivilegeContract.State) (reg : MaintenanceContract.Indexes.Registry) (phase)
    (stock : ∀ r : ConstraintRef, r.schema = some "pg_toast" →
      MaintenanceContract.Indexes.lookup s reg r ≠ none → r.name.startsWith "pg_toast_" = true) :
    ¬ Nonempty (MaintenanceContract.Indexes.Certificate (some s) (some reg) phase (.reindex opts t)) := by
  rintro ⟨cert⟩
  cases c.rule with
  | missing _ _ r required _ toast outside =>
    have hit := MaintenanceContract.Indexes.lookupRequired cert required
    exact Bool.false_ne_true (outside.symm.trans (stock r toast hit))

theorem Certificate.drop_unchanged {s cmd} (c : Certificate s (.dropRoutine cmd)) :
    Unchanged (.dropRoutine cmd) [] [] := by
  cases c.rule with
  | skip _ proof => exact proof

def Certificate.issue {s stmt} (c : Certificate s stmt) : Option SelectContract.Diagnostic :=
  match c.rule with
  | .missing _ _ r .. => some ⟨"postgresql.42P01",s!"Relation 'pg_toast.{r.name}' does not exist"⟩
  | _ => none

def Certificate.unchanged {s stmt} (c : Certificate s stmt) : Bool :=
  c.rule matches .skip ..

def Certificate.fields {s stmt} (c : Certificate s stmt) : List (String × Json) :=
  let (action,ns,name) := match c.rule with
    | .freeze _ n .. => ("vacuum freeze","pg_catalog",n)
    | .missing _ t r .. =>
      (if t matches .index _ then "reindex index" else "reindex table","pg_toast",r.name)
    | .skip cmd _ => ("drop function",cmd.schema.getD "",cmd.name)
  let detail := Json.mkObj [("action",toJson action),("schema",toJson ns),("name",toJson name)]
  [("isolationUtility",detail)] ++ (if c.unchanged then [("skipped",toJson true)] else [])

end SQLean.InitialCatalog.IsolationUtility
