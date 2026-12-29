import SQLean.InitialCatalog.Administration
import SQLean.InitialCatalog.Definitions
import SQLean.InitialCatalog.Settings
import SQLean.SessionGucContract.Checker
import SQLean.IndexContract.Lookup

/-! Conditional standalone checks for cluster DDL, LOAD and session
parameters. The empty table argument does not establish that a cluster
is fresh. Retain the actual cluster or session conditions in each answer. -/
namespace SQLean.InitialCatalog.StandaloneUtility
open Advanced
open Lean (Json toJson)

def accepts (schema : String) : Bool := Id.run do
  unless IndexContract.Lookup.compact schema do return false
  let .ok obj := Json.parse schema >>= Json.getObj? | return false
  return obj.get? "tables" == some (.arr #[])

def cluster? (schema : String) (stmt : Advanced.Statement) :
    Option (Definitions.Decision (Administration.evaluate stmt)) := do
  guard (accepts schema)
  guard (stmt matches .databaseDDL _ | .tablespaceDDL _ | .loadLibrary _)
  Definitions.decide? (Administration.evaluate stmt)

def unchanged (stmt : Advanced.Statement) (e : Administration.Effect) :=
  Administration.unchangedDatabase stmt e ||
    (e matches .absentDatabase _ | .absentTablespace _ | .tablespaceSettings _ [])

open SessionGucContract

/-- Even when a setting needs its check hook, no successful certificate
can have a different successor for this input and site. -/
theorem determinate {s cmd site} (a b : Certificate s cmd site) :
    a.output = b.output :=
  Except.ok.inj (a.step.symm.trans b.step)

structure SessionReport where
  issue : Option SelectContract.Diagnostic
  json : Json
  tag : Option String
  warnings : List String

private def session? (cmd : GucCommand) (s : State) (site : Site) : Option SessionReport := do
  let before := [("before",toJson s),("hooks",toJson s.hooks?.isSome)]
  match check s cmd 1024 site with
  | .ok c =>
    -- SHOW of a known value goes through the descriptor-producing path.
    guard (c.descriptor.isEmpty && c.output.rows.isEmpty)
    return ⟨none,Json.mkObj (before ++ [("after",toJson c.output.state),("sqlstate",.null)]),
      some c.output.tag,c.output.warnings⟩
  | .error (.invalid d) =>
    guard (d.code.startsWith "postgresql.")
    return ⟨some d,Json.mkObj (before ++ [("after",.null),
      ("sqlstate",toJson (d.code.dropPrefix "postgresql.").toString)]),none,[]⟩
  | _ => none

def settings? (schema : String) (cmd : GucCommand) : Option SessionReport := do
  guard (accepts schema)
  if let some s := settings cmd then
    if let some c := session? cmd s .bootstrap then return c
  session? cmd (← settingsWithHooks cmd) .supplied

def conditions := settingsConditions ++ [
  "The session starts with the displayed setting entries, an 8 MiB stack limit and stock check hooks. Each command runs independently. The successor projects only the affected settings and their dependencies."]

end SQLean.InitialCatalog.StandaloneUtility
