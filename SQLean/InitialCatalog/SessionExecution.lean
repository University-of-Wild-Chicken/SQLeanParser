import SQLean.InitialCatalog.ContextSession
import SQLean.InitialCatalog.FunctionInventory
import SQLean.PLpgSQL.ControlEntry

/-! First use in an independent inline block. The caller checks for a
stock session before supplying either the startup setting or the initial
portal inventory. Neither assumption applies after earlier commands. -/
namespace SQLean.InitialCatalog.SessionExecution
open Advanced PLpgSQL

private def currentSetting : FunctionInventory.Signature :=
  ⟨"current_setting",2077,[25],0,false,25,false,[]⟩

/-- The session projection used by RESET includes both the current and
reset values. Read its current image without executing RESET. -/
structure Setting (p : PLProgram) where
  name : List Name
  visible : name = ["current_setting"] ∨ name = ["pg_catalog","current_setting"]
  signature : FunctionInventory.signatures.contains currentSetting = true
  key : String
  shape : p = .executeSQL (.runtime (.call name [.literal (.text key)])) [] .discard .done
  entry : SessionGucContract.Entry
  projection : SessionGucContract.Output
  lookup : ContextSession.derive? "guc_name" (.guc (.reset key)) = some (.session entry projection)
  startup : entry.current.display = ""
  valid : DynamicValid .basicV37 {} [] (.runtime (.literal (.text entry.current.display))) [] false []

def setting? (p : PLProgram) : Option (Setting p) :=
  match p with
  | .executeSQL (.runtime (.call name [.literal (.text key)])) [] .discard .done => do
    if visible : name = ["current_setting"] ∨ name = ["pg_catalog","current_setting"] then
      if sig : FunctionInventory.signatures.contains currentSetting = true then
        match h : ContextSession.derive? "guc_name" (.guc (.reset key)) with
        | some (.session entry out) =>
          if startup : entry.current.display = "" then
            return ⟨name,visible,sig,key,rfl,entry,out,h,startup,
              .empty (by rw [startup]; rfl) .nil⟩
          else none
        | _ => none
      else none
    else none
  | _ => none

def settingConditions := [
  "The bootstrap session has an empty application_name, with no client startup override or earlier SET.",
  "The stock pg_catalog.current_setting(text) is visible. EXECUTE discards the result of an empty command."]

def settingFields {p : PLProgram} (c : Setting p) : List (String × Lean.Json) :=
  [("controlStage","inline-execution"),("controlRule","empty-setting-command"),
   ("setting",Lean.toJson c.entry.name),("current",Lean.toJson c.entry.current.display),
   ("procedureOid",Lean.toJson currentSetting.oid)]

def initialPortals := (Lean.Json.mkObj [
  ("tables",.arr #[]),("plpgsqlOpenPortals",.arr #[])]).compress

def portal? (p : PLProgram) :
    Option {o // ControlEntry.Started [] initialPortals p o} := do
  let c ← ControlEntry.checkInline? [] initialPortals p
  guard (c.val matches .absentPortal _)
  return c

end SQLean.InitialCatalog.SessionExecution
