import SQLean.InitialCatalog.FunctionInventory
import SQLean.PLpgSQL.Conditions
import SQLean.PLpgSQL.Initial
import SQLean.PLpgSQL.StandaloneInvocation

/-! First invocation of a freshly installed PL/pgSQL function. The stock
validator checks the entire stored body. An error evaluating a RAISE argument
precedes all subsequent statements, including any advisory lock requests. -/
namespace SQLean.PLpgSQL.IsolationSession
open Advanced
open Lean (Json toJson)

private def signature (path : List Name) (name : Name) (oid : Nat) (args : List Nat) (result : Nat) :=
  SelectContract.builtinName path == some name &&
    InitialCatalog.FunctionInventory.signatures.contains ⟨name,oid,args,0,false,result,false,[]⟩

/-- The one-argument current_setting and SHOW both require an existing
entry. In particular a read does not create a custom placeholder. -/
structure Absent (key : String) where
  custom : SessionGucContract.Stock.custom key.toLower = true
  state : SessionGucContract.State
  initial : InitialCatalog.settings (.show key) = some state
  valid : SessionGucContract.legal state = true
  missing : SessionGucContract.transition state (.show key) .bootstrap = .error (.sql "42704")

private def absent? (key : String) : Option (Absent key) := do
  if custom : SessionGucContract.Stock.custom key.toLower then
    let ⟨s,h⟩ ← (InitialCatalog.settings (.show key)).attach
    if valid : SessionGucContract.legal s then
      match failed : SessionGucContract.transition s (.show key) .bootstrap with
      | .error (.sql "42704") => return ⟨custom,s,h,valid,failed⟩
      | _ => none
    else none
  else none

inductive Handler (hs : PLHandlers) where
  | caught (selected : Selects "42883" hs .done)
  | escaped (miss : Initial.choose "42883" hs = none)

private def handler? (hs : PLHandlers) : Option (Handler hs) := do
  match found : Initial.choose "42883" hs with
  | none => return .escaped found
  | some choice =>
    match done : choice.action with
    | .done => return .caught (done ▸ choice.selected)
    | _ => none

/-- The argument and result OIDs come from the compiled routine. The
failure case leaves the unentered suffix unconstrained by invocation. -/
inductive Path (owner : Name) : List Nat → Nat → PLProgram → Type where
  | read {fn msg key tail}
      (resolved : signature fn "current_setting" 2077 [25] 25 = true)
      (slots : formatSlots msg.toList = 2) (missing : Absent key) :
      Path owner [25] 25 (.raiseMessage .notice msg [.parameter (.numbered 1),
        .cast (.call fn [.literal (.text key)]) ⟨.int,[]⟩] tail)
  | shared {fn result} (resolved : signature fn "pg_advisory_lock_shared" 2881 [20] 2278 = true) :
      Path owner [20] 16 (.perform (.call fn [.parameter (.numbered 1)])
        (.returnValue (.literal (.bool result)) .done))
  | release {fn result} (resolved : signature fn "pg_advisory_unlock_all" 2892 [] 2278 = true) :
      Path owner [] 16 (.perform (.call fn []) (.returnValue (.literal (.bool result)) .done))
  | missing {callee hs}
      (failed : Initial.missingCall {self := some owner} [callee] [] = some (.lookup (.noRoutine callee)))
      (known : knownHandlers hs = true) (selection : Handler hs) :
      Path owner [] 2278 (.handled [] (.perform (.call [callee] []) .done) hs .done)

private def path? (owner : Name) : (args : List Nat) → (result : Nat) → (b : PLProgram) →
    Option (Path owner args result b)
  | [25],25,.raiseMessage .notice msg [.parameter (.numbered 1),
      .cast (.call fn [.literal (.text key)]) ⟨.int,[]⟩] _ => do
    if h : signature fn "current_setting" 2077 [25] 25 then
      if slots : formatSlots msg.toList = 2 then return .read h slots (← absent? key)
      else none
    else none
  | [20],16,.perform (.call fn [.parameter (.numbered 1)]) (.returnValue (.literal (.bool _)) .done) =>
    if h : signature fn "pg_advisory_lock_shared" 2881 [20] 2278 then some (.shared h) else none
  | [],16,.perform (.call fn []) (.returnValue (.literal (.bool _)) .done) =>
    if h : signature fn "pg_advisory_unlock_all" 2892 [] 2278 then some (.release h) else none
  | [],2278,.handled [] (.perform (.call [callee] []) .done) hs .done => do
    match failed : Initial.missingCall {self := some owner} [callee] [] with
    | some _ =>
      let absent := (Initial.missingCall_bound failed).2.2.2
      if known : knownHandlers hs then
        return .missing (failed.trans (congrArg some absent)) known (← handler? hs)
      else none
    | none => none
  | _,_,_ => none

private def ordinary (r : Routine) (row : LanguageRoutineContract.ProcRow) :=
  row.schema == "public" && row.name == r.name && row.kind == "f" && !row.setResult &&
  row.configuration.isNone && row.parameterLayout.isNone && r.defaults.isEmpty &&
  r.arguments.all (·.mode == .input) && r.properties.all (· matches .volatility _)

structure Checked (source : String) (r : Routine) where
  parsed : Routine
  installed : StandaloneInvocation.Installation source parsed
  same : (parsed == r) = true
  eligible : ordinary r installed.row = true
  block : PLProgram
  body : r.body = .plpgsql block
  entry : Path r.name installed.row.args installed.row.result block

def check? (source : String) (r : Routine) : Option (Checked source r) := do
  match body : r.body with
  | .plpgsql b =>
    let ⟨parsed,c⟩ ← StandaloneInvocation.install? source
    if h : (parsed == r) = true ∧ ordinary r c.row = true then
      return ⟨parsed,c,h.1,h.2,b,body,← path? r.name c.row.args c.row.result b⟩
    else none
  | _ => none

private def Path.issue : Path owner args result b → Option SelectContract.Diagnostic
  | .read .. => some ⟨"postgresql.42704","The RAISE argument reads an absent configuration parameter"⟩
  | .missing (callee := name) _ _ (.escaped _) => some (Initial.Failure.lookup (.noRoutine name)).diagnostic
  | _ => none

def Checked.issue (c : Checked source r) : Option SelectContract.Diagnostic := c.entry.issue

private def Path.detail : Path owner args result b → Json
    | .read (key := key) .. => Json.mkObj [("operation","current_setting"),("functionOid",toJson 2077),
        ("parameter",toJson key),("site","raise-argument"),("sqlState","42704"),("suffixReached",toJson false)]
    | .shared (result := v) _ => Json.mkObj [("operation","pg_advisory_lock_shared"),("functionOid",toJson 2881),
        ("keyArgument",toJson 1),("scope","session"),("returnValue",toJson v)]
    | .release (result := v) _ => Json.mkObj [("operation","pg_advisory_unlock_all"),("functionOid",toJson 2892),
        ("scope","session"),("returnValue",toJson v)]
    | .missing (callee := name) _ _ handler => Json.mkObj [("operation","perform"),("callee",toJson name),
        ("sqlState","42883"),("caught",toJson (handler matches .caught _))]

def Checked.report (c : Checked source r) : Json :=
  Json.mkObj [("routine",toJson r.name),("inputOids",toJson c.installed.row.args),
    ("resultOid",toJson c.installed.row.result),("entry",c.entry.detail)]

private def Path.condition : Path owner args result b → String
   | .read (key := key) .. =>
     "The session has no setting or placeholder for " ++ key ++ ". The one-argument current_setting raises an error before the cast."
   | .shared _ => "The requested advisory lock is available. Its session lifetime extends beyond transaction rollback."
   | .release _ => "The call releases the current session's advisory locks. Transaction locks remain unchanged."
   | .missing (callee := name) .. => "No visible function overload or coercion type resolves " ++ name ++ "() at first use."

def Checked.conditions (c : Checked source r) : List String :=
  ["First direct serial invocation of the newly installed PostgreSQL 16.15 PL/pgSQL function with non-null arguments. Stock pg_catalog, default search path and bootstrap privileges, no other public functions, extensions, hooks or concurrent DDL. The call reaches the body without cancellation or resource failures. Volatility promises and optimizer call counts remain external.",
   c.entry.condition]

end SQLean.PLpgSQL.IsolationSession
