import SQLean.PLpgSQL.ResolvedLocals
import SQLean.PLpgSQL.EntryFacts
import SQLean.InitialCatalog.Creation
import SQLean.PostgresScript
import SQLean.IndexContract.Lookup

/-! Compile and execute a restricted anonymous block under a stated
visible local type. The catalog used for compilation and the binding
used for assignment are constructed from the same local declaration. -/
namespace SQLean.PLpgSQL.InlineTypes
open Advanced
open Lean (Json toJson)

private def predicate (array : Bool) :=
  "CREATE FUNCTION is_positive(val " ++ (if array then "int[]" else "int") ++
  ") RETURNS boolean AS $$ BEGIN RETURN val" ++ (if array then "[1]" else "") ++
  " > 0; END $$ LANGUAGE plpgsql IMMUTABLE"

def binding (target : Name) : BodyTransfer.InlinePlan → Json
  | .into _ => Json.mkObj [("schema","public"),("name",toJson target),
      ("attributeOids",toJson [23,23]),("typmods",toJson [(-1 : Int),-1]),("strictMultiAssignment",.bool true)]
  | .positive array _ => Json.mkObj [("schema","public"),("layers",toJson [target]),
      ("baseOid",toJson (if array then 1007 else 23)),("typmod",toJson (-1 : Int)),
      ("checks",toJson [predicate array]),("notNull",.bool false),("default",.null)]
  | .hstore .. => Json.mkObj [("schema","public"),("name","hstore"),("extension","hstore"),
      ("version","1.8"),("handler","hstore_subscript_handler")]

def environment (key : String) (value : Json) :=
  Json.mkObj [("tables",.arr #[]),(key,value)]

def xml := environment "plpgsqlEntry" (Json.mkObj [("encoding","UTF8"),("stockXml",.bool true)])

structure Report where
  state : LanguageRoutineContract.State
  issue : Option SelectContract.Diagnostic
  conditions : List String
  json : Json

private def baseConditions := [
  "PostgreSQL 16.15, UTF8 database postgres with bootstrap superuser sqlean_test and stock PL/pgSQL. The displayed local types are installed in public and resolve without shadowing. Type identity is symbolic. No extra checks, defaults or exception handlers interfere."]

private def locals? (p : PLProgram) (s : LanguageRoutineContract.State) : Option Report := do
  let w ← LocalEntry.inline? p
  let name := w.body.target
  let composite := match w.body.plan with | .into _ => true | _ => false
  let extra : LanguageRoutineContract.TypeBinding :=
    ⟨32768,"public",name,true,true,some 32769,some composite⟩
  let env := environment "plpgsqlLocalBinding" (binding name w.body.plan)
  let cert ← ResolvedLocals.inline? env.compress p
  let request ← ResolvedLocals.pending? "{\"tables\":[]}" (.doBlock p)
  return ⟨{s with types := s.types ++ [extra]}, cert.result.issue,
    baseConditions ++ cert.result.assumptions,
    Json.mkObj [("environment",env),("requirements",request),("resolvedLocal",cert.result.report true)]⟩

def inspect? (schema : String) (p : PLProgram) : Option Report := do
  guard (IndexContract.Lookup.compact schema)
  let .ok obj := Json.parse schema >>= Json.getObj? | none
  guard (obj.get? "tables" == some (.arr #[]))
  let s ← InitialCatalog.initialRoutineState []
  if let some projected := locals? p s then return projected
  let w ← EntryFacts.certify (.doBlock p) "plpgsql_local_type"
  let .xpath := w.plan | none
  let e ← EntryFacts.execute? w xml.compress
  return ⟨s,e.result.issue,baseConditions ++ w.plan.conditions,
    Json.mkObj ([("environment",xml),("requirements",w.plan.report)] ++ e.result.fields)⟩

/-- A type projection by itself is insufficient. Check the stored
source against the typed block before reporting an entry outcome. -/
structure Checked (schema source : String) (p : PLProgram) where
  projection : Report
  applicable : inspect? schema p = some projection
  stored : String
  extracted : Advanced.inlinePLSource? source = some stored
  compiled : PostgresScript.PLDefinition.CompiledBlock stored p
    (PostgresScript.PLDefinition.inlineContext (some projection.state))

def certify? (schema source : String) (p : PLProgram) : Option (Checked schema source p) := do
  match h : inspect? schema p, text : Advanced.inlinePLSource? source with
  | some out,some body =>
    let state := some out.state
    let _ ← (LanguageRoutineContract.checkPLAccess state).toOption
    let cert ← (PostgresScript.PLDefinition.checkBlock body p
      (PostgresScript.PLDefinition.inlineContext state)).toOption
    return ⟨out,h,body,text,cert⟩
  | _,_ => none

end SQLean.PLpgSQL.InlineTypes
