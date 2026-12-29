import SQLean.InitialCatalog.SQLBodies
import SQLean.InitialCatalog.Spec
import SQLean.PLpgSQL.DeclarationLookup
import SQLean.InitialCatalog.StandaloneUtility

/-! Stock routine analysis. A creation error, a compiler lookup in a
block, and a failed CALL at entry are different obligations. Only the
specific obligation checked below is discharged. -/
namespace SQLean.InitialCatalog.RoutineAnalysis
open Advanced
open Lean (Json toJson)

def profileName := "sqlean-pg16-routine-analysis-v0.1"

def conditions := [
  "PostgreSQL 16.15 in postgres as the bootstrap owner with stock SQL and PL/pgSQL validators, check_function_bodies on, UTF8, default settings and search path, unmodified pg_catalog and empty public schema. No user objects, temporary namespaces, hooks or concurrent changes.",
  "Definition analysis includes no call or guarantee of execution. An entry judgment assumes the routine has been installed and control enters the indicated block."]

/-- A schema file is not evidence of the absence of user-defined types.
The explicit profile can use the stock analysis only under the additional,
reported stock conditions and with no separate catalog or caller. -/
def stockObligation (r : Routine) (reason : String) : Bool :=
  match r.body with
  | .plpgsql _ => reason == "plpgsql.creation_catalog" && r.schema.any (fun s =>
      TableNamespace.idOK s && !schemas.contains s && !s.startsWith "pg_")
  | _ => ["routine_signature","function_signature","call_environment",
          "routine_property","pg_scalar_operands","routine_utility_execution"].contains reason

structure Projection (schema : String) (r : Routine) (reason : String) : Prop where
  empty : StandaloneUtility.accepts schema = true
  applicable : stockObligation r reason = true

def project? (schema : String) (r : Routine) (reason : String) :
    Option (PLift (Projection schema r reason)) :=
  if a : StandaloneUtility.accepts schema then
    if b : stockObligation r reason then some ⟨⟨a,b⟩⟩ else none
  else none

theorem Projection.noEnvironment (p : Projection schema r reason)
    (h : StandaloneUtility.accepts schema = false) : False := by
  rw [p.empty] at h
  contradiction

inductive Site where
  | definition | inline | entry | compilation
  deriving BEq

structure Result where
  site : Site
  rule : String
  issue : Option SelectContract.Diagnostic
  facts : Json

def Result.phase (r : Result) := match r.site with
  | .definition => "sql-body"
  | .inline => "plpgsql-inline-compilation"
  | .entry => "plpgsql-body"
  | .compilation => "plpgsql-compilation"

def Result.json (r : Result) := Json.mkObj [
  ("rule",toJson r.rule),("stage",toJson r.phase),("facts",r.facts),
  ("sqlstate",toJson (r.issue.map (fun d => (d.code.dropPrefix "postgresql.").toString) |>.getD "00000"))]

def localFailure? (names : List Name) (p : PLProgram) (site : Site) : Option Result := do
  let c ← PLpgSQL.DeclarationLookup.decide? (tableNamespace false) names p
  return ⟨site,"local-declaration",some c.issue,c.report⟩

/-- NOT has one Boolean operand, supplied either by the block or by the
procedure parameter. No user-defined cast or overloaded procedure can
interfere with this resolution in the stock search path. -/
private def missingCall? (names : List Name) (owner : Option Name) (call : ProcedureCall)
    (site : Site) : Option Result := do
  let [.unary .not (.column none arg none)] := call.arguments | none
  guard (names.contains arg && TableNamespace.idOK arg && TableNamespace.idOK call.name &&
    call.schema.all (· == "public") && owner != some call.name && !routineNames.contains call.name &&
    !catalogNames.contains call.name && call == {schema := call.schema,name := call.name,arguments := call.arguments})
  return ⟨site,"boolean-call",some ⟨"postgresql.42883","No such procedure accepts a Boolean argument"⟩,
    Json.mkObj [("target",toJson call.name),("operand",toJson arg),("argumentOids",toJson [16])]⟩

private def callBlock? (args : List Name) (owner : Option Name) : PLProgram → Option Result
  | .procedureCall cmd .done => missingCall? ("found" :: args) owner cmd .entry
  | .declared [.scalar ⟨n,⟨.bool,[]⟩,false,false,none⟩] (.procedureCall cmd .done) .done => do
      guard (n != "found" && TableNamespace.idOK n && !args.contains n)
      missingCall? (n :: "found" :: args) owner cmd .entry
  | _ => none

private def plain (r : Routine) : Bool :=
  !r.replace && r.schema.all (· == "public") && TableNamespace.idOK r.name &&
    !routineNames.contains r.name && !catalogNames.contains r.name &&
    r.typeColumns.isEmpty && r.writtenTypes.isEmpty && r.defaults.isEmpty && r.properties.isEmpty

private def boolParam? (r : Routine) : Option Name := do
  guard (r.result == .procedure)
  let [⟨some n,⟨.bool,[]⟩,.input⟩] := r.arguments | none
  guard (TableNamespace.idOK n && n != "found" && n != r.name)
  return n

private def body? (r : Routine) (reason : String) : Option Result := do
  let .plpgsql p := r.body | none
  guard (plain r)
  if reason == "call_environment" then
    return ← callBlock? [← boolParam? r] (some r.name) p
  guard (["plpgsql_type_reference","plpgsql_row_type","plpgsql_local_type","plpgsql.creation_catalog"].contains reason &&
    PLpgSQL.DeclarationLookup.header r)
  localFailure? (r.name :: r.arguments.filterMap (·.name)) p .compilation

private def sql? (r : Routine) (reason : String) : Option Result := do
  guard (plain r)
  if reason == "call_environment" then
    let n ← boolParam? r
    let cmd ← match r.body with
      | .quotedCommands [.procedureCall cmd] | .atomicCommands [.procedureCall cmd] none => some cmd
      | _ => none
    return ← missingCall? [n] (some r.name) cmd .definition
  let sig ← SQLBodies.signature? r
  guard (!sig.many)
  if reason == "function_signature" then
    let .directReturn (.call ["public",name] []) := r.body | none
    guard (TableNamespace.idOK name && name != r.name && sig.inputs.isEmpty &&
      [16,20,21,23,25,26].contains sig.result)
    return ⟨.definition,"public-function",some ⟨"postgresql.42883","No zero-argument function in public has this name"⟩,
      Json.mkObj [("schema","public"),("target",toJson name)]⟩
  guard (reason == "routine_signature")
  let .quoted [.query ⟨.select s,[],false,[],none,none,[],false⟩] := r.body | none
  let [.expression e label] := s.items | none
  guard (label.all TableNamespace.idOK)
  if let some (.table n _ _ (some ns)) := s.source then
    guard (sig.inputs.isEmpty && [16,20,21,23,25,26].contains sig.result &&
      TableNamespace.idOK n && TableNamespace.idOK ns && !schemas.contains ns && !ns.startsWith "pg_")
    return ⟨.definition,"qualified-relation",some ⟨"postgresql.42P01","The qualified FROM relation does not exist"⟩,
      Json.mkObj [("schema",toJson ns),("relation",toJson n)]⟩
  guard (s == {items := s.items})
  let .parameter (.numbered i) := e | none
  guard (i > 0 && sig.inputs[i-1]? == some sig.result && sig.inputs.all ([16,20,21,23,25,26].contains ·))
  return ⟨.definition,"identity-projection",none,
    Json.mkObj [("inputOids",toJson sig.inputs),("parameter",toJson i),("resultOid",toJson sig.result)]⟩

def derive (reason : String) : Advanced.Statement → Option Result
  | .routine r => body? r reason <|> sql? r reason
  | .doBlock p => do
    if reason == "call_environment" then return ← callBlock? [] none p
    guard (["plpgsql_type_reference","plpgsql_row_type","plpgsql_local_type"].contains reason)
    localFailure? [] p .inline
  | _ => none

structure Certificate (reason : String) (stmt : Advanced.Statement) where
  answer : Result
  checked : derive reason stmt = some answer

def check? (reason : String) (stmt : Advanced.Statement) : Option (Certificate reason stmt) := do
  let ⟨answer,h⟩ ← (derive reason stmt).attach
  return ⟨answer,h⟩

theorem Certificate.unique (a b : Certificate reason stmt) : a.answer = b.answer :=
  Option.some.inj (a.checked.symm.trans b.checked)

theorem Certificate.exclusive (a b : Certificate reason stmt) (h : a.answer.issue = some issue) :
    b.answer.issue ≠ none := by
  rw [← a.unique b,h]
  nofun

end SQLean.InitialCatalog.RoutineAnalysis
