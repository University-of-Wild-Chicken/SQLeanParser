import SQLean.PLpgSQL.TriggerSlot

/-! Compilation precedes a trigger's first firing. A table-column %TYPE
reference resolves in the declaration namespace. With no such table or
column PostgreSQL falls back to type-name parsing, which rejects the
percent sign. A resolved anchor alone does not establish an invocation. -/
namespace SQLean.PLpgSQL.TriggerAnchor
open Advanced SelectContract
open Lean (Json toJson)

inductive Binding where
  | absent
  | noColumn (oid : Nat)
  | resolved (oid : Nat)
  deriving DecidableEq, BEq

def Binding.oid : Binding → Option Nat
  | .absent => none
  | .noColumn n | .resolved n => some n

def Binding.label : Binding → String
  | .absent => "missing-table"
  | .noColumn _ => "missing-column"
  | .resolved _ => "resolved"

def Binding.issue : Binding → Option Diagnostic
  | .resolved _ => none
  | _ => some (TriggerCommand.issue "42601" "The unresolved table-column %TYPE declaration fails during compilation")

def lookup? (p : TriggerSlot.Plan) (ctx : Context) (cat : Catalog) (j : Json) : Option Binding := do
  let d ← (j.getObjVal? "plpgsqlTypeAnchor").toOption
  let target ← (d.getObjValAs? (Option Nat) "relationOid").toOption
  let raw ← (j.getObjVal? "tables").toOption
  guard (cat.all TriggerCommand.clean && cat.all (fun t => t.name == p.table || t.name == p.hubs) &&
    (cat.map CatalogTable.name).Nodup && (Advanced.decodeCatalogJson j.compress).toOption == some cat &&
    j == Json.mkObj [("tables",raw),("plpgsqlTypeAnchor",Json.mkObj [
      ("schema","public"),("table",toJson p.table),("column","slotname"),
      ("relationOid",toJson target),("complete",toJson true)])])
  let anchor := localTypeRef .basicV37 ctx ctx.entryLocals [p.table,"slotname"]
  match target,cat.find? (·.name == p.table),anchor with
  | none,none,.error .unknown => return .absent
  | some id,some t,.error .missingColumn =>
    guard (TriggerCommand.oid id && !t.columns.any (·.name == "slotname"))
    return .noColumn id
  | some id,some _,.ok (.char [20],none) =>
    guard (TriggerCommand.oid id)
    return .resolved id
  | _,_,_ => none

structure Entry (r : Routine) (cat : Catalog) (j : Json) where
  program : TriggerSlot.Open r
  context : Context
  typed : RoutineContract.plContext? r cat = some context
  result : Binding
  found : lookup? program.plan context cat j = some result

def check? (r : Routine) (cat : Catalog) (j : Json) : Option (Entry r cat j) := do
  guard (j.getObjVal? "plpgsqlTypeAnchor").isOk
  let w ← TriggerSlot.certify r
  let _ ← (checkEnvironment .basicV37 cat (RoutineContract.parameters r)).toOption
  match ctx : RoutineContract.plContext? r cat with
  | none => none
  | some c =>
    match h : lookup? w.plan c cat j with
    | none => none
    | some b => return ⟨w,c,ctx,b,h⟩

def conditions := [
  "The PL/pgSQL compiler reaches this %TYPE declaration in PostgreSQL 16.15. The visible public table and column inventory is complete. No temporary relation, lexical binding, hook or earlier error intervenes."]

def Entry.report (e : Entry r cat j) :=
  let fields : List (String × Json) := if e.result.issue.isSome then [("sqlstate","42601")]
    else [("type","character(20)")]
  Json.mkObj ([("stage",toJson "compilation"),("kind","type-reference"),("table",toJson e.program.plan.table),
    ("column","slotname"),("relationOid",toJson e.result.oid),("outcome",toJson e.result.label)] ++ fields)

end SQLean.PLpgSQL.TriggerAnchor
