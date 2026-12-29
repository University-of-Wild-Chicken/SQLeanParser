import SQLean.InitialCatalog.RoutineAnalysis
import SQLean.PLpgSQL.SignatureActions
import SQLean.PLpgSQL.SourceEntry
import SQLean.PLpgSQL.CollationInspection
import SQLean.SelectContract.LiteralInput

/-! Independent PL/pgSQL entry checks. A rejected declaration never grants
an entry point. When a nominal type is supplied we re-run the validator
on the original definition, with the same layout as the registration check.
A handler can turn a failed lookup into a successful SQLSTATE return. -/
namespace SQLean.InitialCatalog.RoutineEntry
open Advanced
open Lean (Json toJson)

def profileName := "sqlean-pg16-routine-entry-v0.1"

structure Result where
  rule : String
  conditions : List String
  facts : Json
  issue : Option SelectContract.Diagnostic := none
  pending : Option Json := none

def Result.json (r : Result) := Json.mkObj [
  ("rule",toJson r.rule),("facts",r.facts),("invocationRequired",toJson r.pending.isSome)]

private def simple (r : Routine) : Bool :=
  !r.replace && TableNamespace.idOK r.name && r.writtenTypes.isEmpty && r.typeColumns.isEmpty &&
  r.properties.isEmpty && r.defaults.isEmpty

private def identity? (r : Routine) : Option Result := do
  let .plpgsql (.returnValue (.column none n none) .done) := r.body | none
  let [⟨some arg,_,.input⟩] := r.arguments | none
  guard (arg == n && arg != "found" && !arg.startsWith "$")
  let sig ← SQLBodies.signature? r
  guard (!sig.many && sig.inputs == [sig.result] && [16,20,21,23,25,26].contains sig.result)
  return {
    rule := "scalar-identity", conditions := RoutineAnalysis.conditions,
    facts := Json.mkObj [("parameter",toJson n),("inputOid",toJson sig.result),
      ("resultOid",toJson sig.result),("conversion",toJson false)]}

private def nominal? (source : String) (r : Routine) : Option Result := do
  guard (r.schema.all (· == "public"))
  let ⟨_,decision⟩ ← PLpgSQL.SignatureActions.check? "{\"tables\":[]}" source r
  let assumptions := PLpgSQL.SignatureActions.conditions.take 2 ++
    ["Recompile the identical declaration with check_function_bodies on, using the displayed unconstrained nullable integer domain in public. This independent check does not change the original registration."]
  if let some issue := decision.issue then
    guard (issue.code == "postgresql.42P13")
    return {
      rule := "validator-refusal", conditions := assumptions, issue := some issue,
      facts := Json.mkObj [("validation",decision.report),("entered",toJson false)]}
  let .scalar ⟨.named none t,[]⟩ := r.result | none
  guard (r.arguments.isEmpty && r.body == .plpgsql (.returnValue .null .done))
  return {
    rule := "nullable-domain-return", conditions := assumptions,
    facts := Json.mkObj [("validation",decision.report),("returnDomain",toJson t),
      ("baseOid",toJson 23),("returnedNull",toJson true)]}

/-- A missing function raises 42883 while planning the protected
statement. A handler that immediately returns SQLSTATE needs no
result type, output conversion, or later statement from that path. -/
def recover (fault : String) (caught : Bool) : Except String String :=
  if caught && fault != "57014" && fault != "P0004" then .ok fault else .error fault

theorem missingCaught : recover "42883" true = .ok "42883" := rfl

private def handled? (r : Routine) : Option Result := do
  guard (r.schema == some "pg_temp" && r.result == .scalar ⟨.text,[]⟩)
  let [⟨some arg,⟨.text,[]⟩,.input⟩] := r.arguments | none
  let .plpgsql (.handled [] body (.last [.others]
    (.returnValue (.column none "sqlstate" none) .done)) .done) := r.body | none
  let (e,phase) ← match body with
    | .perform e (.returnValue (.literal (.text _)) .done) => some (e,"perform")
    | .returnValue (.concat (.literal (.text _)) e) .done => some (e,"return")
    | _ => none
  let .call ["pg_temp",fn] [.column none ref none] := e | none
  guard (arg == ref && TableNamespace.idOK arg && !arg.startsWith "$" &&
    !["found","sqlstate","sqlerrm"].contains arg && TableNamespace.idOK fn && fn != r.name)
  let .ok returned := recover "42883" true | none
  return {
    rule := "caught-temporary-call", conditions := [
    "PostgreSQL 16.15 with default settings, stock PL/pgSQL and built-in text, sufficient resources, no hooks or concurrent changes. Only the displayed function has been installed in the new temporary namespace. There is no other temporary routine or type."],
    facts := Json.mkObj [("protected",toJson phase),("schema","pg_temp"),("callee",toJson fn),
      ("argumentOid",toJson 25),("caughtSqlstate","42883"),("returnedText",toJson returned)]}

-- SQL NULL yields UNKNOWN for <>, so the IF arm is entered only for a
-- different, non-null value. A raised exception terminates the loop.
def dropOutcome (expected : String) (stream : List (Option String)) : Except String Unit :=
  if stream.any (fun v => v.any (· != expected)) then .error "P0001" else .ok ()

theorem mismatch (expected actual : String) (tail : List (Option String)) (h : actual ≠ expected) :
    dropOutcome expected (some actual :: tail) = .error "P0001" := by
  simp [dropOutcome,h]

theorem nullHead (expected : String) (tail : List (Option String)) :
    dropOutcome expected (none :: tail) = dropOutcome expected tail := by
  simp [dropOutcome]

private def event? (r : Routine) : Option Result := do
  let (ev,f,n,action) ← PLpgSQL.SourceEntry.eventStream? r
  let field := fun col => Advanced.Expr.column (some n) col none
  let facts := [("event",toJson ev.name),("sourceOid",toJson f.oid),("descriptor",toJson f.outputs)]
  let assumptions := PLpgSQL.SourceEntry.eventConditions
  match ev with
  | .commands =>
    let .raiseMessage .notice msg args (.transfer false none none .done) := action | none
    guard (PLpgSQL.formatSlots msg.toList == args.length && !args.isEmpty)
    let ok := fun e => match e with
      | .column (some var) key none => var == n && f.outputs.contains (key,25)
      | .call path [v] => [["pg_typeof"],["pg_catalog","pg_typeof"]].contains path &&
          v == field "command" && f.outputs.contains ("command",32)
      | _ => false
    guard (args.all ok)
    return {
      rule := "first-event-notice", conditions := assumptions ++
      ["The event is ddl_command_end. The visible pg_typeof(any) returns regtype for an expression of type pg_ddl_command. No output function for the internal command value is invoked."],
      facts := Json.mkObj (facts ++ [("exitAfter",toJson 1),("commandTypeOid",toJson 32),
        ("typeOfResultOid",toJson 2206)])}
  | .dropped =>
    let .branch (.binary .ne v (.literal (.text expected)))
      (.raiseMessage .exception err [] .done) .done (.raiseMessage .notice msg [arg] .done) := action | none
    guard (f.outputs.contains ("object_type",25) && v == field "object_type" && arg == v &&
      PLpgSQL.formatSlots err.toList == 0 && PLpgSQL.formatSlots msg.toList == 1)
    return {
      rule := "guarded-drop-notice", conditions := assumptions ++
      ["For the successful sql_drop path every non-null object_type equals the displayed expected value under stock deterministic text equality. A different value raises P0001 at its first occurrence."],
      facts := Json.mkObj (facts ++ [("expected",toJson expected),("onMismatch","P0001"),
        ("nullPasses",toJson true)])}
  | _ => none

private def inspection? (r : Routine) : Option Result := do
  let contract ← PLpgSQL.CollationInspection.report? (.routine r)
  let shape ← PLpgSQL.CollationInspection.derive? r
  return {
    rule := "dynamic-view-inspection", conditions := [
    "Static PL/pgSQL frame and command prefixes only. Invocation requires the SQL query, search path and matching prepared and view descriptors specified in the attached contract."],
    facts := Json.mkObj [("queryArgument",toJson shape.frame.queryArg),("pathArgument",toJson shape.frame.pathArg),
      ("preparedName",toJson shape.frame.planName),("viewName",toJson shape.frame.viewName)],
    pending := some contract}

def derive (source reason : String) (r : Routine) : Option Result := do
  guard (simple r)
  let .plpgsql _ := r.body | none
  match reason with
  | "routine_signature" | "routine_plpgsql_arguments" => identity? r <|> nominal? source r
  | "function_signature" => handled? r <|> inspection? r
  | "table_function_descriptor" => event? r
  | _ => none

structure Certificate (source reason : String) (r : Routine) where
  answer : Result
  checked : derive source reason r = some answer

def check? (source reason : String) (r : Routine) : Option (Certificate source reason r) :=
  match h : derive source reason r with
  | some answer => some ⟨answer,h⟩
  | none => none

/-- CALL transforms the arguments before consulting pg_proc. A common
int4 type in a flat array forces each unknown literal through int4in. -/
def arrayFailure? (cmd : ProcedureCall) : Option (SelectContract.Diagnostic × Json) := do
  let [.literal (.int arg),.array [.literal (.int head),.literal (.text raw)]] := cmd.arguments | none
  guard (cmd == {name := cmd.name,schema := cmd.schema,arguments := cmd.arguments} &&
    cmd.schema.all (· == "public") && TableNamespace.idOK cmd.name &&
    arg ≤ 2147483647 && head ≤ 2147483647)
  let .refused state := SelectContract.LiteralInput.classify .int32 raw | none
  guard (["22P02","22003"].contains state)
  return (⟨"postgresql." ++ state,"Invalid integer array element before procedure lookup"⟩,
    Json.mkObj [("argument",toJson 2),("element",toJson 2),("elementOid",toJson 23),
      ("procedureLookup",toJson false)])

end SQLean.InitialCatalog.RoutineEntry
