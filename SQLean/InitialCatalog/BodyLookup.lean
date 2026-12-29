import SQLean.InitialCatalog.Settings
import SQLean.SessionGucContract.Checker
import SQLean.InitialCatalog.RoutineOptions
import SQLean.RoutineContract.SQLCallee
import SQLean.RoutineContract.SQLInputs
import SQLean.RoutineContract.SQLInstallation
import SQLean.RoutineContract.InitialCatalog
import SQLean.PLpgSQL.QueryTypeLimit
import SQLean.PLpgSQL.EntryFacts
import SQLean.PLpgSQL.CalleeSites

/-! Conditional lookup in standalone SQL definitions and inline PL/pgSQL.
A rejected invocation can have a successful registration. Keep both judgments
and only use the invocation result after verifying the registration. -/
namespace SQLean.InitialCatalog.BodyLookup
open Advanced SelectContract
open Lean (Json toJson)

inductive Phase where
  | creation | invocation | inlineUse | handler
  deriving DecidableEq

def Phase.label : Phase → String
  | .creation => "sql-creation"
  | .invocation => "sql-invocation"
  | .inlineUse => "plpgsql-first-use"
  | .handler => "inline-handler"

structure Result where
  phase : Phase
  issue : Option Diagnostic
  rule : String
  registration : Option Json := none
  assumptions : List String := []
  facts : List (String × Json) := []

def conditions := [
  "A standalone statement in PostgreSQL 16.15, UTF8, bootstrap owner, empty public schema, pg_catalog then public, no additional types, relations, roles, settings, subscriptions, extensions or session state.",
  "Stock SQL and PL/pgSQL validators enabled, stock overloads, casts and configuration hooks. An invocation is considered only when the reported stage names it."]

/-- The same definition cannot have both a successful registration and
a registration failure. This is independent of any later utility failure. -/
theorem registered_not_refused {source stmt} (req : RoutineContract.SQLInstallation.Request source stmt)
    {row} (ok : req.answer = .valid row) (problem : Diagnostic) :
    RoutineContract.SQLInstallation.register req.stock source req.declaration ≠ .error (.invalid problem) := by
  rw [req.installed, ok]
  intro impossible
  cases impossible

private def install? (source : String) (stmt : Advanced.Statement) (reason : String) : Option Result := do
  let req ← RoutineContract.SQLInstallation.request? source stmt
  let registered := (req.report.getObjVal? "freshRegistration").toOption
  let rule := req.need.detail.1
  match req.answer with
  | .refused problem =>
    return {phase := .creation, issue := some problem, rule, registration := registered}
  | .valid _ =>
    if reason == "routine_utility_execution" then
      let .routine r := stmt | none
      let result ← RoutineContract.InitialExecution.check? source r reason
      return {phase := .invocation, issue := result.failure, rule, registration := registered,
                assumptions := result.conditions}
    -- The language validator does not execute a window function.
    guard (req.need matches .window false)
    return {phase := .creation, issue := none, rule, registration := registered}

/-- Check a declaration operand before guessing any application overload.
In particular, a missing creation schema precedes a qualified SQL body call. -/
private def operand? (r : Routine) (reason : String) : Option Result := do
  guard (reason == "function_signature" || reason == "routine.default_operand")
  let rule ← (RoutineContract.SQLInputs.request? r).map (fun req => req.plan.detail.1) <|>
    (RoutineContract.SQLCallee.request? r).map (fun req => req.plan.site.label)
  if let some d := RoutineContract.InitialCatalog.refute? r reason then
    return {phase := .creation, issue := some d, rule}
  guard (r.schema.all (· == "public"))
  let req ← RoutineContract.SQLCallee.request? r
  let name := req.plan.command.name
  guard (name != r.name && !routineNames.contains name && !catalogNames.contains name)
  let cert ← RoutineContract.SQLCallee.specialize? req
    "{\"tables\":[],\"routineRegistry\":{\"searchPath\":[\"public\"],\"definitions\":[]}}"
  guard (cert.issue == some "42883" && cert.selected.isNone)
  return {phase := .creation, rule, issue := some ⟨"postgresql.42883","No visible overload for " ++ name⟩}

/-- Inspect the complete block, including the only handler allowed here.
The subtransaction keeps a successful SET, but restores its starting value
on a caught invalid_parameter_value. SET LOCAL also expires at commit. -/
private def ioSetting? (body : PLProgram) : Option Result := do
  let (cmd,catches) ← match body with
    | .handled [] (.sqlStatement (.setting cmd) .done)
        (.last [.named "invalid_parameter_value"] .done) .done => some (cmd,true)
    | .sqlStatement (.setting cmd) .done => some (cmd,false)
    | _ => none
  guard (PLpgSQL.ioSetting cmd)
  let state ← settings cmd
  let active := {state with phase := "active"}
  let assumptions := settingsConditions ++ [
    "The block starts in an active transaction with effective_io_concurrency at its stock value and platform prefetch support. No other session settings change."]
  let entry ← active.entries.find? (·.name == "effective_io_concurrency")
  let facts := fun (after : SessionGucContract.Entry) (caught : Bool) =>
    [("setting",toJson entry.name),("before",toJson entry.current.display),
     ("current",toJson after.current.display),("onCommit",toJson after.onCommit.display),
     ("onRollback",toJson after.onRollback.display),("caught",toJson caught)]
  match SessionGucContract.check active cmd with
  | .ok c =>
    let _ ← (PLpgSQL.check .basicV37 1024 body [] {settings := some active}).toOption
    let after ← c.output.state.entries.find? (·.name == entry.name)
    return {phase := .inlineUse, rule := "io-setting", issue := none, assumptions, facts := facts after false}
  | .error (.invalid d) =>
    guard (d.code == "postgresql.22023")
    return {phase := .inlineUse, rule := "io-setting", issue := (if catches then none else some d),
             assumptions, facts := facts entry catches}
  | _ => none

private def inline? (body : PLProgram) (reason : String) : Option Result := do
  if reason == "guc.catalog" then return ← ioSetting? body
  if reason == "cast_type" then
    let w ← PLpgSQL.QueryTypeLimit.certify body
    let n := w.plan.family.typeName
    guard (hasType? none n == some false)
    let state := Json.mkObj [("name",toJson n),("complete",toJson true),
      ("searchPath",toJson ["pg_catalog","public"]),("target",.null)]
    let doc := Json.mkObj [("tables",.arr #[]),("plpgsqlQueryType",state)]
    let e ← PLpgSQL.QueryTypeLimit.execute? w doc.compress
    return {phase := .inlineUse, rule := "cast-target", issue := e.issue, facts := e.fields,
              assumptions := PLpgSQL.QueryTypeLimit.conditions}
  if reason == "function_signature" then
    let w ← PLpgSQL.CalleeSites.inline? body
    let e ← PLpgSQL.CalleeSites.execute? w w.doc.compress
    return {phase := .inlineUse, rule := "range-argument", issue := e.result.1, facts := e.result.2,
              assumptions := PLpgSQL.CalleeSites.inlineConditions}
  guard (reason == "named_function_signature")
  let w ← PLpgSQL.EntryFacts.certify (.doBlock body) reason
  let .namedCall n k _ := w.plan | none
  guard (!routineNames.contains n && !catalogNames.contains n)
  let fact := Json.mkObj [("callee",toJson n),("parameter",toJson k),("resolution","missing")]
  let doc := Json.mkObj [("tables",.arr #[]),("plpgsqlEntry",fact)]
  let e ← PLpgSQL.EntryFacts.execute? w doc.compress
  return {phase := .inlineUse, rule := "named-argument", issue := e.result.issue, facts := e.result.fields,
            assumptions := w.plan.conditions}

def evaluate (source reason : String) (stmt : Advanced.Statement) : Option Result := do
  match stmt with
  | .doBlock b => inline? b reason
  | .doOptions _ =>
    guard (reason == "language_routine.catalog")
    let d ← RoutineOptions.refute? stmt
    return {phase := .handler, rule := d.val.stage, issue := some ⟨"postgresql." ++ d.val.code,d.val.detail⟩}
  | .routine _ | .routineDeclaration _ =>
    if ["language_routine.catalog","routine_property","routine_utility_execution"].contains reason then
      return ← install? source stmt reason
    let .routine r := stmt | none
    operand? r reason
  | _ => none

structure Certificate (source reason : String) (stmt : Advanced.Statement) where
  result : Result
  derived : evaluate source reason stmt = some result

theorem unique {source reason stmt} (a b : Certificate source reason stmt) :
    a.result = b.result := Option.some.inj (a.derived.symm.trans b.derived)

def check? (source reason : String) (stmt : Advanced.Statement) : Option (Certificate source reason stmt) :=
  match h : evaluate source reason stmt with
  | some r => some ⟨r,h⟩
  | none => none

end SQLean.InitialCatalog.BodyLookup
