import SQLean.MaintenanceContract.Catalog

/-! Standalone stock maintenance. A named CLUSTER or REINDEX reuses the
system pg_index selection judgment. ANALYZE may fail on the database or
namespace component before any relation, column or privilege lookup. -/
namespace SQLean.InitialCatalog.MaintenanceAnalysis
open Advanced
open Lean (Json toJson)

def profileName := "sqlean-pg16-initial-maintenance-v0.1"

def conditions := MaintenanceContract.Catalog.conditions ++ [
  "Each command runs independently at top level outside a transaction block. The session has never initialized a temporary namespace, so pg_temp does not exist. The public schema contains no relations.",
  "The catalog effect records the selected CLUSTER marker. REINDEX SCHEMA public selects no indexes. An error schedules no work."]

def relevant : Advanced.Statement → Bool
  | .indexMaintenance _ | .maintenance _ => true
  | _ => false

private def path (r : ConstraintRef) := r.database.toList ++ r.schema.toList ++ [r.name]

/-- Cross-database qualification is checked before interpreting pg_temp.
An initialized, even empty, temporary namespace has a different outcome. -/
inductive LookupFailure (r : ConstraintRef) where
  | database (foreignName : r.database.all (· == "postgres") = false)
  | temporary (localName : r.database.all (· == "postgres") = true) (aliasName : r.schema = some "pg_temp")

private def failure? (r : ConstraintRef) : Option (LookupFailure r) := do
  guard ((path r).all TableNamespace.idOK && (r.database.isNone || r.schema.isSome))
  if localName : r.database.all (· == "postgres") then
    if temporary : r.schema = some "pg_temp" then return .temporary localName temporary
    none
  else return .database (Bool.eq_false_iff.mpr localName)

def LookupFailure.state {r} : LookupFailure r → String
  | .database _ => "0A000"
  | .temporary .. => "3F000"

def analyze (r : ConstraintRef) : Maintenance := ⟨false,[],[⟨r,[]⟩]⟩

/-- Neither failure can coexist with an ordinary maintenance selection,
regardless of the objects, roles or ownership in the local inventory. -/
theorem LookupFailure.noSelection {r} (failure : LookupFailure r)
    (s : PrivilegeContract.State) (database : s.database = "postgres")
    (noTemp : s.usableSchemas.contains "pg_temp" = false) (phase) :
    ¬ Nonempty (MaintenanceContract.Certificate (some s) phase (analyze r)) := by
  have absent : PrivilegeContract.resolve s .table r = none := by
    cases failure with
    | database h =>
      simp only [PrivilegeContract.resolve,database,h]
      rfl
    | temporary h name =>
      simp only [PrivilegeContract.resolve,database,h,name]
      simp only [Option.all,noTemp]
      rfl
  rintro ⟨cert⟩
  have choice := cert.selected
  generalize cert.work = work at choice
  cases choice with
  | entire h => contradiction
  | listed _ _ h => simp [analyze,MaintenanceContract.resolve,absent] at h

private def catalogRef (r : ConstraintRef) : Bool :=
  r.database.isNone && r.schema.all (· == "pg_catalog") && TableNamespace.idOK r.name

/-- Scope only stock heaps and their direct indexes, plus the known empty
public schema. Option interpretation and target identity remain obligations
of Catalog.resolve?. Other placements or user inventories stay external. -/
def eligible : IndexMaintenance → Bool
  | .cluster opts (some (r,idx)) =>
    catalogRef r && idx.all TableNamespace.idOK && opts.length ≤ 1
  | .reindex opts (.schema n) => n == "public" && opts.all (·.name == "verbose") && opts.length ≤ 1
  | .reindex opts (.table r) | .reindex opts (.index r) =>
    catalogRef r && match opts with
      | [⟨"tablespace",.text n⟩] => ["pg_default","pg_global"].contains n
      | _ => false
  | _ => false

inductive Evidence : Advanced.Statement → Type where
  | index (cmd : IndexMaintenance) (scope : eligible cmd = true)
      (plan : MaintenanceContract.Catalog.Plan)
      (selected : MaintenanceContract.Catalog.resolve? (.indexMaintenance cmd) = some plan) :
      Evidence (.indexMaintenance cmd)
  | missing (r : ConstraintRef) (failed : LookupFailure r) : Evidence (.maintenance (analyze r))

def derive? : (stmt : Advanced.Statement) → Option (Evidence stmt)
  | .indexMaintenance cmd => do
    if scope : eligible cmd then
      match h : MaintenanceContract.Catalog.resolve? (.indexMaintenance cmd) with
      | some p => return .index cmd scope p h
      | none => none
    else none
  | .maintenance ⟨false,[],[⟨r,[]⟩]⟩ => do return .missing r (← failure? r)
  | _ => none

def Evidence.plan {s} : Evidence s → MaintenanceContract.Catalog.Plan
  | .index _ _ p _ => p
  | .missing r f =>
    {action := "analyze", scope := "table", target := some r.name, issue := some f.state}

/-- A successful marker transition selects precisely the index in the
resolved pg_class and pg_index plan. No failure may install a marker. -/
theorem Evidence.marker {s oid} (e : Evidence s) (newMarker : e.plan.clusteredAfter = some oid) :
    e.plan.action = "cluster" ∧ e.plan.issue = none ∧
      ∃ ix, e.plan.index = some ix ∧ ix.oid = oid :=
  e.plan.markerIdentifiesIndex newMarker

theorem Evidence.noMarker {s code} (e : Evidence s) (failure : e.plan.issue = some code) :
    e.plan.clusteredAfter = none :=
  e.plan.noMarkerOnFailure failure

structure Result where
  issue : Option SelectContract.Diagnostic
  unchanged : Bool
  json : Json

private def Evidence.request {s} : Evidence s → List String × Option String × Option String
  | .missing r _ => (path r,none,none)
  | .index (.cluster _ (some (r,i))) .. => (path r,i,none)
  | .index (.reindex _ (.schema n)) .. => ([n],none,none)
  | .index (.reindex [⟨_,.text n⟩] (.table r)) ..
  | .index (.reindex [⟨_,.text n⟩] (.index r)) .. => (path r,none,some n)
  | _ => ([],none,none)

def Evidence.report {s} (e : Evidence s) : Result :=
  let p := e.plan
  let (names,idx,space) := e.request
  let json := (((p.json.setObjVal! "path" (toJson names)).setObjVal! "requestedIndex" (toJson idx))
    |>.setObjVal! "tablespace" (toJson space)).setObjVal! "topLevelRequired" (toJson (p.scope == "schema"))
  let issue := p.issue.map fun code =>
    ⟨"postgresql." ++ code,"PostgreSQL rejects maintenance on the reported stock target"⟩
  ⟨issue,p.issue.isNone && p.clusteredAfter.isNone,json⟩

def check? (reason : String) (stmt : Advanced.Statement) : Option Result := do
  let applicable : Bool := match stmt with
    | .indexMaintenance _ => reason == "index_maintenance.state"
    | .maintenance _ => reason == "maintenance.catalog"
    | _ => false
  guard applicable
  return (← derive? stmt).report

end SQLean.InitialCatalog.MaintenanceAnalysis
