import SQLean.MaintenanceContract.Checker
import SQLean.PrivilegeContract.Json
import SQLean.InitialCatalog.Relations
import SQLean.PostgresScript.AstJson

namespace SQLean.MaintenanceContract.Targets
open Advanced SelectContract
open Lean (Json toJson)

def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return (obj.get? "tables").any (·.getArr?.isOk) &&
    obj.toList.all (fun (k,v) => k == "tables" || (k == "rawModeVariables" && v == Json.arr #[]))

structure Access where
  superuser : Bool
  ownedRoles : List Name
  closedRelations : List Name
  deriving Repr, Lean.FromJson, Lean.ToJson

/-- Plain maintenance and the bare VACUUM ANALYZE flag use the same
ordinary-table eligibility check. Column validation only applies once
the relation is selected. Other options keep their original contract. -/
private def supportedOptions (cmd : Maintenance) : Bool :=
  cmd.options.isEmpty || (cmd.vacuum && cmd.options == [⟨"analyze", .omitted⟩])

def decode (source : String) (cmd : Maintenance) : Except String (Option Access) := do
  if !supportedOptions cmd || cmd.targets.isEmpty then return none
  let some j := (← (← Json.parse source).getObj?).get? "maintenanceAccess" | return none
  let a : Access ← Lean.fromJson? j
  unless toJson a == j do throw "Unexpected maintenanceAccess fields"
  return some a

def legal (s : PrivilegeContract.State) (a : Access) : Bool :=
  PrivilegeContract.wellFormed s && a.ownedRoles.Nodup && a.ownedRoles.all s.roles.contains &&
  a.ownedRoles.contains s.currentUser && a.closedRelations.Nodup && a.closedRelations.all PrivilegeContract.nameOK &&
  s.objects.any (fun o => o.id.kind == .database && o.id.name == s.database)

def eligible (s : PrivilegeContract.State) (a : Access) (o : PrivilegeContract.Object) :=
  a.superuser || a.ownedRoles.contains o.owner ||
    s.objects.any (fun db => db.id.kind == .database && db.id.name == s.database && a.ownedRoles.contains db.owner)

structure Plan where
  analyze : Bool
  selected : List (PrivilegeContract.ObjectId × List Name)
  skipped : List PrivilegeContract.ObjectId
  deriving Repr, BEq

inductive Issue where
  | sql (code : String)
  | outside
  deriving Repr, BEq

private def lookup (s : PrivilegeContract.State) (a : Access) (target : MaintenanceTarget) :
    Except Issue (PrivilegeContract.Object × List Name) := do
  let r := target.relation
  if !r.database.all (· == s.database) || !a.closedRelations.contains r.name then throw .outside
  if let some ns := r.schema then
    if ns.startsWith "pg_" || ns == "information_schema" then throw .outside
    if !s.namespaces.contains ns then throw (.sql "3F000")
    if !s.usableSchemas.contains ns then throw .outside
  else if InitialCatalog.relationNames.contains r.name then throw .outside
  if s.objects.any (fun o => o.id.name == r.name && o.id.kind == .sequence) then throw .outside
  let some obj := PrivilegeContract.resolve s .table r | throw (.sql "42P01")
  return (obj,target.columns)

/-- Resolve all names before scheduling work. A warning-only skip
precedes column validation, even for a repeated or nonexistent column.
Authorized requests retain their original order and multiplicity. -/
def schedule (s : PrivilegeContract.State) (a : Access) (phase : Phase) (cmd : Maintenance) :
    Except Issue Plan := do
  if phase == .failed then throw (.sql "25P02")
  if !supportedOptions cmd || cmd.targets.isEmpty then throw .outside
  let .ok settings := interpret cmd | throw .outside
  if cmd.vacuum && phase != .idle then throw (.sql "25001")
  let targets ← cmd.targets.mapM (lookup s a)
  let mut plan : Plan := ⟨settings.analyze,[],[]⟩
  for (obj,cols) in targets do
    if eligible s a obj then
      let mut seen : List Name := []
      for c in cols do
        if !obj.columns.contains c then throw (.sql "42703")
        if seen.contains c then throw (.sql "42701")
        seen := c :: seen
      plan := {plan with selected := plan.selected ++ [(obj.id,cols)]}
    else
      plan := {plan with skipped := plan.skipped ++ [obj.id]}
  return plan

structure Certificate (s : PrivilegeContract.State) (a : Access) (phase : Phase) (cmd : Maintenance) where
  plan : Plan
  coherent : legal s a = true
  selection : schedule s a phase cmd = .ok plan

theorem unique {s a phase cmd} (one two : Certificate s a phase cmd) : one.plan = two.plan := by
  exact Except.ok.inj (one.selection.symm.trans two.selection)

theorem noSelection {s a phase cmd e} (failed : schedule s a phase cmd = .error e) :
    ¬ Nonempty (Certificate s a phase cmd) := by
  rintro ⟨c⟩
  have selected := c.selection
  rw [failed] at selected
  contradiction

def check (s : PrivilegeContract.State) (a : Access) (phase : Phase) (cmd : Maintenance) (fuel : Nat) :
    Except Failure (Certificate s a phase cmd) := do
  if fuel == 0 then throw exhausted
  if wf : legal s a then
    match h : schedule s a phase cmd with
    | .ok plan => return ⟨plan,wf,h⟩
    | .error .outside => throw (unsupported "maintenance.target" "Need plain named targets with complete ordinary table metadata")
    | .error (.sql code) => throw (invalid ("postgresql." ++ code) "Maintenance target or session rejected")
  else throw (invalid "maintenance.access" "Inconsistent ownership or namespace inventory")

def conditions := [
  "Closed relation spellings denote ordinary standalone tables or absent relations. The inventory contains all relevant schemas, the database owner, effective role memberships and superuser status.",
  "A non-owner may receive a warning and skip a target without inspecting its columns. Locks, concurrent activity, page statistics and data remain external."]

def fields (r : Plan) : List (String × Json) :=
  [("analyze",toJson r.analyze),("skippedMaintenance",toJson r.skipped),
   ("maintenanceWork",toJson (r.selected.map fun (obj,cols) =>
     Json.mkObj [("relation",toJson obj),("columns",toJson cols)]))]

def report (cmd : Maintenance) : Json :=
  Json.mkObj [("kind","maintenance-target-prerequisites"),("command",toJson cmd),("conditions",toJson conditions),
    ("obligations",toJson ["privilegeState","maintenanceAccess","ordinary-targets","owner-or-warning",
      "columns-of-selected-tables",if cmd.vacuum then "top-level-backend" else "nonfailed-transaction"])]

private theorem resolved {s a t pair} (ok : lookup s a t = .ok pair) :
    PrivilegeContract.resolve s .table t.relation ≠ none := by
  intro miss
  simp only [lookup,miss,Bind.bind,Except.bind] at ok
  repeat' first | contradiction | split at ok

private theorem allResolved {s a targets pairs}
    (ok : List.mapM (lookup s a) targets = .ok pairs) :
    ∀ t ∈ targets, PrivilegeContract.resolve s .table t.relation ≠ none := by
  induction targets generalizing pairs with
  | nil => simp
  | cons x xs ih =>
    cases one : lookup s a x with
    | error => simp [List.mapM_cons,one,Bind.bind,Except.bind] at ok
    | ok _ =>
      cases tail : xs.mapM (lookup s a) with
      | error => simp [List.mapM_cons,one,tail,Bind.bind,Except.bind] at ok
      | ok _ =>
        intro t mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact resolved one
        exact ih tail t later

/-- Permission warnings skip work only after successful name resolution. -/
theorem lookupRequired {s a session cmd} (cert : Certificate s a session cmd) :
    ∀ t ∈ cmd.targets, PrivilegeContract.resolve s .table t.relation ≠ none := by
  have h := cert.selection
  cases found : cmd.targets.mapM (lookup s a) with
  | ok _ => exact allResolved found
  | error e =>
    simp only [schedule,found,Bind.bind,Except.bind] at h
    repeat' first | contradiction | split at h

end SQLean.MaintenanceContract.Targets

namespace SQLean.MaintenanceContract.Targets
open Advanced

/-- A single ordinary table with no column list has exactly two plans.
An unsuccessful lookup cannot be masked by a permission warning. The
permission test is the same one used by the full session scheduler. -/
theorem singleTable {s : PrivilegeContract.State} {a : Access} {obj : PrivilegeContract.Object}
    {cmd : Maintenance} {r : ConstraintRef} {settings : Settings}
    (plain : (cmd.options.isEmpty || (cmd.vacuum && cmd.options == [⟨"analyze",.omitted⟩])) = true)
    (single : cmd.targets = [⟨r,[]⟩]) (effective : interpret cmd = .ok settings)
    (localDB : r.database = none) (ns : r.schema = none ∨ r.schema = some "public")
    (ordinary : InitialCatalog.relationNames.contains r.name = false)
    (closed : a.closedRelations.contains r.name = true)
    (existsNS : s.namespaces.contains "public" = true)
    (usable : s.usableSchemas.contains "public" = true)
    (noSequence : s.objects.any (fun o => o.id.name == r.name && o.id.kind == .sequence) = false)
    (found : PrivilegeContract.resolve s .table r = some obj) :
    schedule s a .idle cmd = .ok (if eligible s a obj then
      ⟨settings.analyze,[(obj.id,[])],[]⟩ else ⟨settings.analyze,[],[obj.id]⟩) := by
  have looked : lookup s a ⟨r,[]⟩ = .ok (obj,[]) := by
    rcases ns with unqualified | qualified
    · simp only [lookup,localDB,closed,unqualified,ordinary,noSequence,found] <;> rfl
    · have prefixOK : "public".startsWith "pg_" = false := by
        rw [String.startsWith_string_eq_false_iff]
        decide
      have ordinaryNS : ("public" == "information_schema") = false := by decide
      simp only [lookup,localDB,closed,qualified,existsNS,usable,noSequence,found,prefixOK,ordinaryNS] <;> rfl
  have resolved : cmd.targets.mapM (lookup s a) = .ok [(obj,[])] := by
    simp only [single,List.mapM_cons,looked] <;> rfl
  have options : supportedOptions cmd = true := plain
  have named : cmd.targets.isEmpty = false := by simp [single]
  have live : ((.idle : Phase) == .failed) = false := rfl
  have outside : ((.idle : Phase) != .idle) = false := rfl
  cases h : eligible s a obj <;>
    simp [schedule,live,outside,options,named,effective,resolved,h,bind,Except.bind,pure,Except.pure]

end SQLean.MaintenanceContract.Targets
