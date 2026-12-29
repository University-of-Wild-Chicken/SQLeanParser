import SQLean.PLpgSQL.StackCalls
import SQLean.PLpgSQL.SuppliedResolution

/-! PERFORM of an installed zero-argument callee in a protected block.
Use the reached exception's SQLSTATE to select and type the handler.
Only the requested diagnostics belong to the projection. -/
namespace SQLean.PLpgSQL.StackedCall
open Advanced SelectContract
open Lean (Json toJson)

inductive Failure where
  | division
  | raised (message detail hint : String)
  deriving BEq, DecidableEq

def Failure.state : Failure → String
  | .division => "22012"
  | .raised .. => "P0001"

def Failure.fields : Failure → List PLDiagnostic
  | .division => [.sqlstate,.message,.exceptionContext]
  | .raised .. => [.message,.detail,.hint]

def failure? (r : Routine) : Option Failure := do
  guard (r.schema == some "public" && r.arguments.isEmpty && r.properties.isEmpty &&
    r.defaults.isEmpty && RoutineContract.headerSupported r)
  match r.body with
  | .plpgsql (.declared [.scalar d] (.returnValue (.binary .div (.literal (.int n)) (.column none x none)) .done) .done) =>
    guard (r.result == .scalar ⟨.int,[]⟩ && n ≤ 2147483647 && StackCalls.localOK x &&
      d == {name := x,type := ⟨.int,[]⟩,initializer := some (.literal (.int 0))})
    return .division
  | .plpgsql (.raiseStructured .exception (.format msg [])
      [(.detail,.literal (.text detail)),(.hint,.literal (.text hint))] .done) =>
    guard (r.result == .voidFunction && [msg,detail,hint].all StackCalls.plain)
    return .raised msg detail hint
  | _ => none

def resolve? (r : Routine) (schema : String) (callee : Name) : Option Failure := do
  let ([],[_,target]) ← StackCalls.definitions? r schema | none
  guard (r.arguments.isEmpty && r.result == .voidFunction && target.name == callee &&
    StackCalls.localOK callee && !callee.startsWith "pg_" &&
    !InitialCatalog.routineNames.contains callee && !InitialCatalog.catalogNames.contains callee)
  failure? target

def block? (r : Routine) (callee : Name) : Option PLHandlers := do
  let .plpgsql (.handled _ (.perform (.call [name] []) .done) hs .done) := r.body | none
  guard (name == callee)
  return hs

def requested (action : PLProgram) (f : Failure) : Bool :=
  match action with
  | .diagnostics true entries (.raiseMessage .notice _ _ .done) =>
    entries.map Prod.snd == f.fields && (entries.map Prod.fst).Nodup
  | _ => false

structure Entry (r : Routine) (schema : String) where
  site : SuppliedResolution.OpenCall r
  failure : Failure
  handlers : PLHandlers
  target : resolve? r schema site.plan.name = some failure
  shape : block? r site.plan.name = some handlers
  recovery : Initial.Recovery site.ctx site.plan.locals failure.state handlers .done
  projection : requested recovery.choice.action failure = true

def check? (r : Routine) (schema : String) : Option (Entry r schema) := do
  let site ← SuppliedResolution.openCall? r
  match h : resolve? r schema site.plan.name, b : block? r site.plan.name with
  | some f,some hs =>
    let recovery ← Initial.recovery site.ctx site.plan.locals f.state hs .done
    if ok : requested recovery.choice.action f then return ⟨site,f,hs,h,b,recovery,ok⟩
    none
  | _,_ => none

def conditions := [
  "Both public definitions are installed and visible as supplied. No other overloads, permissions, resource errors or hooks interfere.",
  "PostgreSQL 16.15 stock integer division and English diagnostics apply. Line numbers, context text, formatting and delivery of notices are external."]

def Entry.report (e : Entry r schema) : Json :=
  let fields : List (String × Json) := match e.failure with
    | .division => [("message","division by zero"),("exceptionContext",toJson true)]
    | .raised message detail hint => [("message",toJson message),("detail",toJson detail),("hint",toJson hint)]
  Json.mkObj ([("callee",toJson e.site.plan.name),("caught",toJson e.failure.state),
    ("diagnostics",toJson (e.failure.fields.map PLDiagnostic.keyword))] ++ fields)

end SQLean.PLpgSQL.StackedCall
