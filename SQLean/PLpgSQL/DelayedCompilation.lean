import SQLean.InitialCatalog.Creation
import SQLean.PostgresScript.PLDefinition

/-! A rejected CREATE can fail independently of binding the signature.
Replay registration without validation, then check the identical stored
block at compilation in both settings. Nothing here executes the block. -/
namespace SQLean.PLpgSQL.DelayedCompilation
open Advanced PostgresScript.PLDefinition
open Lean (Json toJson)

structure Defect (stored : String) (block : PLProgram) (header : RoutineDeclaration)
    (s : LanguageRoutineContract.State) where
  context : CompileContext
  bound : compileContext (some s) header = some context
  issue : SelectContract.Diagnostic
  rejected : checkBlock stored block context = .error (.invalid issue)

private def defect? (stored : String) (block : PLProgram) (header : RoutineDeclaration)
    (s : LanguageRoutineContract.State) : Option (Defect stored block header s) := do
  match bound : compileContext (some s) header with
  | none => none
  | some ctx =>
    match failure : checkBlock stored block ctx with
    | .error (.invalid issue) => return ⟨ctx,bound,issue,failure⟩
    | _ => none

def postponed (s : LanguageRoutineContract.State) := {s with checkFunctionBodies := false}

structure Certificate (source : String) (r : Routine) where
  parsed : Advanced.parse source = .ok (.routine r)
  header : RoutineDeclaration
  read : Advanced.quotedRoutineHeader? source = some header
  block : PLProgram
  shape : r.body = .plpgsql block
  catalog : LanguageRoutineContract.State
  stock : InitialCatalog.creation? header = some catalog
  enabled : catalog.checkFunctionBodies = true
  distinct : (argumentAliases header).Nodup
  creation : SelectContract.Diagnostic
  immediate : registerPL source r (some catalog) [] 1024 parsed = .error (.invalid creation)
  row : RegisteredPL source r (some (postponed catalog))
  installed : registerPL source r (some (postponed catalog)) [] 1024 parsed = .ok row
  early : Defect row.registration.certificate.row.source block header catalog
  late : Defect row.registration.certificate.row.source block header (postponed catalog)
  atCreate : early.issue.code = creation.code
  atEntry : late.issue.code = creation.code

/-- In the fixed catalog no choice of validator timing makes the stored
source check succeed. The delayed registration retains the exact AS literal. -/
theorem Certificate.fails (c : Certificate src r) (validate : Bool)
    {ctx : CompileContext} (bound : compileContext
      (some {c.catalog with checkFunctionBodies := validate}) c.header = some ctx) :
    ∃ issue : SelectContract.Diagnostic, issue.code = c.creation.code ∧
      checkBlock c.row.registration.certificate.row.source c.block ctx = .error (.invalid issue) := by
  cases validate with
  | false =>
    have eq := Option.some.inj (bound.symm.trans c.late.bound)
    exact ⟨c.late.issue,c.atEntry,eq.symm ▸ c.late.rejected⟩
  | true =>
    have eq : {c.catalog with checkFunctionBodies := true} = c.catalog := by
      rw [← c.enabled]
    rw [eq] at bound
    have h := Option.some.inj (bound.symm.trans c.early.bound)
    exact ⟨c.early.issue,c.atCreate,h.symm ▸ c.early.rejected⟩

private def derive? (src : String) (r : Routine)
    (parsed : Advanced.parse src = .ok (.routine r)) : Option (Certificate src r) := do
  let ⟨d,read⟩ ← (Advanced.quotedRoutineHeader? src).attach
  let ⟨s,stock⟩ ← (InitialCatalog.creation? d).attach
  if enabled : s.checkFunctionBodies = true then
    if distinct : (argumentAliases d).Nodup then
      match shape : r.body with
      | .plpgsql block =>
        match immediate : registerPL src r (some s) [] 1024 parsed with
        | .error (.invalid diagnosis) =>
          match installed : registerPL src r (some (postponed s)) [] 1024 parsed with
          | .ok row =>
            let stored := row.registration.certificate.row.source
            let early ← defect? stored block d s
            let late ← defect? stored block d (postponed s)
            if first : early.issue.code = diagnosis.code then
              if last : late.issue.code = diagnosis.code then
                return ⟨parsed,d,read,block,shape,s,stock,enabled,distinct,diagnosis,
                  immediate,row,installed,early,late,first,last⟩
          | _ => none
        | _ => none
      | _ => none
  none

def check? (src : String) : Option ((r : Routine) × Certificate src r) := do
  match parsed : Advanced.parse src with
  | .ok (.routine r) => return ⟨r,← derive? src r parsed⟩
  | _ => none

def conditions := [
  "Stock PostgreSQL 16.15 with default search path, stock PL/pgSQL and no interfering hooks or changes to object bindings between CREATE and compilation.",
  "The compiler rejects this block before execution. With deferred validation, a call must first bind this exact routine and reach compilation. No invocation result or statement effects are assumed."]

def Certificate.report (c : Certificate src r) : Json :=
  Json.mkObj [("stage","compilation"),("deferredRegistration","valid"),
    ("validator",toJson c.early.issue.code),("firstCompilation",toJson c.late.issue.code)]

end SQLean.PLpgSQL.DelayedCompilation
