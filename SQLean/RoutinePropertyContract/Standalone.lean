import SQLean.AlterObjectContract.Json
import SQLean.RoutinePropertyContract.Json
import SQLean.InitialCatalog.Routines
import SQLean.IndexContract.Lookup

/-! Analyze ALTER FUNCTION on a single application signature. A supplied
catalog always has priority. An omitted signature still needs the full
visible overload set and never invents a zero-argument routine. -/
namespace SQLean.RoutinePropertyContract.Standalone
open Advanced
open Lean (Json toJson)

private def actor := "sqlean_test"
private def symbolicOid := 32768

def initial : Attributes :=
  ⟨symbolicOid,false,"volatile",false,false,false,"unsafe",
    Estimate.ofRatio 100 1,0,none,none,[]⟩

private def namespaces := ["pg_catalog","public","information_schema"]

def objects (rows : List AlterObjectContract.Object) : AlterObjectContract.State :=
  ⟨"postgres",actor,true,[actor],namespaces,namespaces,["public"],["pg_catalog","public"],[],rows,[]⟩

def inventory? (cmd : AlterRoutineProperties) : Option (AlterObjectContract.State × State) := do
  let id := cmd.identity
  guard (!InitialCatalog.routineNames.contains id.name && AlterObjectContract.regular id.name)
  guard (id.schema.all fun n => n == "public" || (!n.startsWith "pg_" && n != "information_schema"))
  if id.arguments.isNone || id.schema.any (· != "public") then
    return (objects [],⟨[],[],[]⟩)
  guard (cmd.properties.all fun p => match p with
    | .support r => r.schema.isNone && !InitialCatalog.routineNames.contains r.name
    | _ => true)
  guard (cmd.kind == .function || cmd.kind == .routine)
  let args ← (← id.arguments).mapM AlterObjectContract.supportedArgument
  let target : AlterObjectContract.Object := ⟨.function,symbolicOid,"public",id.name,actor,none,args⟩
  return (objects [target],⟨[initial],[],[]⟩)

/-- Without a candidate the resolver cannot certify *any* property
update, even if the requested attributes would otherwise be well formed. -/
theorem needs_target (cmd : AlterRoutineProperties) (facts : State)
    (h : routineCandidates (objects []) cmd = []) :
    ¬ Nonempty (Certificate (some (objects [])) (some facts) cmd) := by
  rintro ⟨c⟩
  have eq := Option.some.inj c.supplied
  have found := c.resolved
  rw [← eq,h] at found
  contradiction

def conditions := [
  "PostgreSQL 16.15, sqlean_test in postgres, with the displayed relevant pg_proc identities and attributes, stock settings and no shadowing or concurrent changes. OIDs are symbolic.",
  "An explicitly typed public target is a scalar SQL function returning integer with the recorded attributes. Other application namespaces are absent. An omitted signature has no visible overload. No additional support functions are registered."]

structure Report where
  issue : Option SelectContract.Diagnostic
  json : Json

def inspect? (schema : String) (cmd : AlterRoutineProperties) : Option Report := do
  guard (IndexContract.Lookup.compact schema)
  let .ok obj := Json.parse schema >>= Json.getObj? | none
  guard (obj.get? "tables" == some (.arr #[]))
  let (catalog,attrs) ← inventory? cmd
  let input := [("catalog",toJson catalog),("before",toJson attrs)]
  match check (some catalog) (some attrs) cmd 1024 with
  | .ok c =>
    return ⟨none,Json.mkObj (input ++ [("after",toJson c.after),("sqlstate",.null)])⟩
  | .error (.invalid d) =>
    guard (d.code.startsWith "postgresql.")
    return ⟨some d,Json.mkObj (input ++ [("after",.null),
      ("sqlstate",toJson (d.code.dropPrefix "postgresql.").toString)])⟩
  | _ => none

end SQLean.RoutinePropertyContract.Standalone
