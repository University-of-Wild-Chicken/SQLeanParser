import SQLean.PLpgSQL.DynamicStatement
import SQLean.InitialCatalog.Relations
import SQLean.RoutineContract.Checker
import SQLean.ObjectDropContract.Checker

/-! A PL/pgSQL utility command can remove an index, skip an absent
name or fail before returning the Boolean. Use the catalog DROP
contract, including the dependency checks for constraint-owned indexes.
This is a judgment about one call, not its enclosing refresh. -/
namespace SQLean.PLpgSQL.StoredIndexDrop
open Advanced SelectContract
open Lean (Json toJson)

structure Plan where
  sql : String
  name : Name
  guarded : Bool
  value : Bool

def Plan.command (p : Plan) : ObjectRemoval := ⟨.relations .index false [[p.name]],p.guarded,false⟩

def project? (r : Routine) : Option Plan := do
  guard (RoutineContract.headerSupported r && r.arguments.isEmpty && r.defaults.isEmpty &&
    r.properties.isEmpty && r.schema.all (· == "public") &&
    (r.result == .scalar ⟨.bool,[]⟩ || r.result == .scalar ⟨.named none "bool",[]⟩))
  let .plpgsql (.executeSQL (.runtime (.literal (.text sql))) [] .discard
    (.returnValue (.literal (.bool result)) .done)) := r.body | none
  let .objectRemoval ⟨.relations .index false [[n]],skip,false⟩ ← DynamicStatement.parse? sql | none
  guard (TableNamespace.idOK n && !InitialCatalog.relationNames.contains n)
  return ⟨sql,n,skip,result⟩

structure Open (r : Routine) where
  plan : Plan
  body : project? r = some plan
  parsed : DynamicStatement.parse? plan.sql = some (.objectRemoval plan.command)

def certify (r : Routine) : Option (Open r) := do
  match h : project? r with
  | none => none
  | some p =>
    match parsed : DynamicStatement.parse? p.sql with
    | some (.objectRemoval ⟨.relations .index false [[n]],g,false⟩) =>
      if equal : n = p.name ∧ g = p.guarded then
        return ⟨p,h,by rw [equal.1, equal.2] at parsed; exact parsed⟩
      none
    | _ => none

def decode? (p : Plan) (doc : Json) : Option ObjectDropContract.State := do
  let some s ← (ObjectDropContract.decode doc.compress).toOption | none
  let raw ← (doc.getObjVal? "objectDropState").toOption
  guard (doc == Json.mkObj [("tables",.arr #[]),("routineInvocationArguments",.arr #[]),
      ("objectDropState",raw)] && s.inTransactionBlock == some true && s.graph.temporarySchema.isNone &&
    s.graph.names.owners.searchPath == ["pg_catalog","public"] &&
    s.graph.names.owners.objects.all (fun o => o.catalog != "pg_class" || o.name != p.name ||
      (o.schema == some "public" && ["r","m","i","v"].contains o.kind)) &&
    s.closedNames.contains ("pg_class",p.name) && ObjectDropContract.legal s)
  return s

inductive Outcome where
  | returned (removed : List RoutineDropContract.Address)
  | failure (code : String)

inductive Reached (s : ObjectDropContract.State) (cmd : ObjectRemoval) : Outcome → Type where
  | returned (cert : ObjectDropContract.Certificate (some s) cmd) : Reached s cmd (.returned cert.output.removed)
  | failure (step : ObjectDropContract.transition s cmd = .error (.sql code)) : Reached s cmd (.failure code)

theorem failure_excludes_return (failed : Reached s cmd (.failure code)) :
    ¬ Nonempty (Reached s cmd (.returned addresses)) := by
  cases failed with
  | failure step =>
    rintro ⟨success⟩
    cases success with
    | returned cert =>
      have eq := Option.some.inj cert.supplied
      have done := cert.step
      rw [← eq,step] at done
      contradiction

structure Entry (r : Routine) (j : Json) where
  program : Open r
  state : ObjectDropContract.State
  outcome : Outcome
  supplied : decode? program.plan j = some state
  reached : Reached state program.plan.command outcome

def check? (w : Open r) (j : Json) : Option (Entry r j) := do
  match supplied : decode? w.plan j with
  | none => none
  | some s =>
    match step : ObjectDropContract.transition s w.plan.command with
    | .error (.sql code) => return ⟨w,s,.failure code,supplied,.failure step⟩
    | .ok _ =>
      let cert ← (ObjectDropContract.check (some s) w.plan.command).toOption
      return ⟨w,s,.returned cert.output.removed,supplied,.returned cert⟩
    | _ => none

def conditions := [
  "One PostgreSQL 16.15 invocation in a writable transaction. The supplied graph closes visible names, owners, privileges and deletion dependencies. No temporary relation shadows the name.",
  "The index and its parent are available for the command. No foreign session, event trigger, active scan, pending trigger or concurrent DDL intervenes. The enclosing SQL command may still fail after the call returns."]

def Open.report (w : Open r) := Json.mkObj [
  ("kind","stored-index-drop"),("stage","invocation"),("index",toJson w.plan.name),
  ("guarded",toJson w.plan.guarded),("conditions",toJson conditions),
  ("obligations",toJson ["Supply the complete objectDropState for the command and the empty argument list."])]

def Outcome.issue : Outcome → Option Diagnostic
  | .returned _ => none
  | .failure code => some ⟨"postgresql." ++ code,"The stored DROP INDEX command fails before RETURN"⟩

def Entry.report (e : Entry r j) := Json.mkObj ([
  ("stage",toJson "invocation"),("index",toJson e.program.plan.name),("sql",toJson e.program.plan.sql)] ++
  match e.outcome with
  | .returned names => [("removed",toJson names),("result",toJson e.program.plan.value)]
  | .failure code => [("sqlstate",toJson code)])

end SQLean.PLpgSQL.StoredIndexDrop
