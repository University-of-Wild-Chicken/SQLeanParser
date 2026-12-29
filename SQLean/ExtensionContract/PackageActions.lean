import SQLean.InitialCatalog.Administration
import SQLean.ExtensionContract.Json
import SQLean.ExtensionContract.Prerequisites
import SQLean.IndexContract.Lookup

/-! Project pg_extension separately from the control-file inventory.
A stock script may create members. Its completion is an explicit external
condition, never a witness for ExtensionContract.ScriptStep (empty scripts). -/
namespace SQLean.ExtensionContract.PackageActions
open Advanced InitialCatalog
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 with the pinned Ubuntu package inventory and unchanged reviewed control, script and library files. The bootstrap superuser sqlean_test runs one command with public as the creation schema.",
  "Only plpgsql and the reported prior extensions are installed. No application namespaces, shadow objects, extra dependencies or hooks interfere. Requested non-stock schemas are absent.",
  "The indicated stock script chains complete under these conditions. The result projects pg_extension, prerequisite edges and versions only. Script members, object OIDs, event triggers and concurrent catalog or file changes are outside this judgment."]

structure Plan where
  before : List Installed
  after : List Installed
  paths : List (Name × List String)
  issue : Option String
  deriving DecidableEq

private def refused (code : String) : Plan := ⟨[],[],[],some code⟩

private def prefix? (row : Installed) : Option (Name × List String) := do
  let path ← Stock.versionPath? row.name
  guard (path.contains row.version)
  return (row.name,path.takeWhile (· != row.version) ++ [row.version])

/-- Install each prerequisite before the target. The pinned stock controls
provide a direct installation followed by a linear chain of updates. -/
private def create? (n : Name) (opts : List ExtensionOption) : Option Plan := do
  guard (uniqueOptions opts)
  if !Administration.packages.contains n then return refused "0A000"
  match Stock.create n opts with
  | .error .outside => none
  | .error (.sql code) => return refused code
  | .ok rows =>
    guard (rows.getLast?.any (·.name == n) && (rows.map (·.name)).Nodup)
    return ⟨[],rows,← rows.mapM prefix?,none⟩

/-- For an explicit update, exhibit the immediately preceding installed
version and a single reviewed update edge. The requested target must be
reachable from a stock install in the same namespace without other packages. -/
private def update? (n v : Name) : Option Plan := do
  let path ← Stock.versionPath? n
  let old ← (path.takeWhile (· != v)).getLast?
  guard (path.contains v)
  let [before] ← (Stock.create n [.version old]).toOption | none
  let [after] ← (Stock.create n [.version v]).toOption | none
  guard (before.name == n && before.version == old && old != v && after == {before with version := v})
  return ⟨[before],[after],[(n,[old,v])],none⟩

/-- initdb installs PL/pgSQL in pg_catalog. Its control file selects the
same version, so neither a bare UPDATE nor an explicit request for that
version requires an update script. -/
def language : Installed :=
  ⟨"plpgsql","sqlean_test","pg_catalog","1.0",false,[],some "PL/pgSQL procedural language",[]⟩

def currentVersion (vs : List String) : Bool := vs.isEmpty || vs == [language.version]

theorem languageUnchanged (s : State) (p : Package) (vs : List String)
    (installed : language ∈ s.installed) (owner : owns s language.owner = true)
    (package : p ∈ s.packages) (name : p.name = language.name)
    (version : p.defaultVersion = some language.version) (same : currentVersion vs = true) :
    Transition s ⟨language.name,.update vs⟩ s := by
  simp [currentVersion] at same
  rcases same with rfl | rfl
  · exact .current installed owner package name (by decide) version
  · exact .current installed owner package name (by decide) rfl

def plan? (cmd : ExtensionDDL) : Option Plan := do
  let n := cmd.name
  if n == language.name then
    let .update vs := cmd.edit | none
    guard (currentVersion vs)
    return ⟨[language],[language],[(n,[language.version])],none⟩
  guard (TableNamespace.idOK n && filePart n &&
    n.toList.all (fun c => c.toNat < 128 && (c.isAlphanum || c == '_' || c == '-')))
  match cmd.edit with
  | .create _ options => create? n options
  | .update vs =>
    guard (vs.length ≤ 1)
    if !Administration.packages.contains n then return refused "42704"
    let [v] := vs | none
    update? n v
  | .member .. => return refused "42704"

structure Checked (source : String) (cmd : ExtensionDDL) where
  compact : IndexContract.Lookup.compact source = true
  empty : decodeCatalogJson source = .ok []
  plan : Plan
  resolved : plan? cmd = some plan
  unchangedOnFailure : plan.issue.isSome = true → plan.after = plan.before
  installedOnSuccess : plan.issue = none → ∃ e ∈ plan.after, e.name = cmd.name

def check? (source : String) (cmd : ExtensionDDL) : Option (Checked source cmd) := do
  if h : IndexContract.Lookup.compact source then
    match empty : decodeCatalogJson source with
    | .ok [] =>
      match resolved : plan? cmd with
      | some plan =>
        if bad : plan.issue.isSome = true → plan.after = plan.before then
          if good : plan.issue = none → ∃ e ∈ plan.after, e.name = cmd.name then
            return ⟨h,empty,plan,resolved,bad,good⟩
        none
      | none => none
    | _ => none
  else none

theorem Checked.unique (c d : Checked source cmd) : c.plan = d.plan :=
  Option.some.inj (c.resolved.symm.trans d.resolved)

/-- Neither a guard nor a CREATE privilege can supply an absent control
file when the requested extension is also absent from pg_extension. -/
theorem no_control {s : State} {n : Name}
    (uninstalled : ∀ e ∈ s.installed, e.name ≠ n)
    (absent : ∀ p ∈ s.packages, p.name ≠ n)
    (cert : Certificate s ⟨n,.create guarded os⟩) : False := by
  have req := Prerequisites.required cert
  simp only [Prerequisites.Required] at req
  rcases req with ⟨_,_,e,he,hn⟩ | ⟨_,_,_,p,_,_,⟨hp,hn⟩,_⟩
  · exact uninstalled e he hn
  · exact absent p hp hn

/-- ALTER needs an installed target, even with a control file present. -/
theorem no_target {s : State} {cmd : ExtensionDDL}
    (alter : ∀ b os, cmd.edit ≠ .create b os)
    (absent : ∀ e ∈ s.installed, e.name ≠ cmd.name)
    (cert : Certificate s cmd) : False := by
  have step := cert.step
  generalize cert.after = after at step
  cases step with
  | existing | create => exact alter _ _ rfl
  | current found | update found | member found => exact absent _ found rfl

def Checked.json (c : Checked source cmd) : Json := Json.mkObj [
  ("kind",toJson "extension-version-path"),("name",toJson cmd.name),
  ("controlAvailable",toJson (Administration.packages.contains cmd.name)),
  ("before",toJson c.plan.before),("after",toJson c.plan.after),("paths",toJson c.plan.paths)]

end SQLean.ExtensionContract.PackageActions
