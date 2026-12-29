import SQLean.EventTriggerContract.Checker
import SQLean.InitialCatalog.Routines
import SQLean.IndexContract.Lookup

/-! Catalog transitions for event trigger registration and enablement.
Only the handler name actually consulted needs a closed overload set.
A fresh registration and an edit of an installed trigger have distinct
entry assumptions. -/
namespace SQLean.EventTriggerContract.Registration
open Advanced
open Lean (Json toJson)

private def actor := "sqlean_test"

def base (handler : Function) : State :=
  ⟨actor,true,["pg_catalog","public"],["pg_catalog","public"],[handler],[]⟩

def installed (name : Name) : State :=
  let fn : Function := ⟨"public","sqlean_event_handler",true⟩
  {base fn with triggers := [⟨name,actor,"ddl_command_end",fn,[],.origin⟩]}

/-- Changing enablement preserves the owner, firing event, filters
and function, including an idempotent ENABLE. -/
theorem edit_only (n : Name) (mode : EventEnable) :
    transition (installed n) (.alter n mode) =
      .ok {(installed n) with triggers := (installed n).triggers.map (fun t => {t with mode})} := by
  simp [installed,base,transition]
  rfl

def inventory? : EventTriggerDDL → Option State
  | .alter name _ => some (installed name)
  | .create _ _ _ refs => do
    let n ← refs.getLast?
    if n == "pg_backend_pid" && (refs == [n] || refs == ["pg_catalog",n]) then
      return base ⟨"pg_catalog",n,false⟩
    guard ((refs == [n] || refs == ["public",n]) && !InitialCatalog.routineNames.contains n)
    return base ⟨"public",n,true⟩

def conditions := [
  "Standalone PostgreSQL 16.15 command in postgres as superuser sqlean_test. The displayed relevant zero-argument function and event trigger inventories are complete. No overloads, hooks or concurrent DDL interfere.",
  "The public function returns event_trigger. pg_backend_pid() has its built-in integer result. CREATE assumes a vacant trigger name. ALTER assumes the displayed existing registration. No handler body is invoked by this judgment."]

structure Report where
  issue : Option SelectContract.Diagnostic
  unchanged : Bool
  json : Json

def inspect? (schema : String) (cmd : EventTriggerDDL) : Option Report := do
  guard (IndexContract.Lookup.compact schema)
  let .ok obj := Json.parse schema >>= Json.getObj? | none
  guard (obj.get? "tables" == some (.arr #[]))
  let before ← inventory? cmd
  match check (some before) cmd 1024 with
  | .ok c =>
    return ⟨none,c.before == c.after,Json.mkObj [
      ("before",toJson c.before),("after",toJson c.after),("sqlstate",.null)]⟩
  | .error (.invalid d) =>
    guard (d.code.startsWith "postgresql.")
    return ⟨some d,true,Json.mkObj [("before",toJson before),("after",.null),
      ("sqlstate",toJson (d.code.dropPrefix "postgresql.").toString)]⟩
  | _ => none

end SQLean.EventTriggerContract.Registration
