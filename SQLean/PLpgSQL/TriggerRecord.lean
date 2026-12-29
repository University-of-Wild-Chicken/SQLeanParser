import SQLean.PLpgSQL.TriggerCommand
import SQLean.InitialCatalog.Types
import SQLean.InitialCatalog.Routines
import SQLean.AdvancedParser

/-! Passing NEW as one composite datum. The only supplied successful
callee in this profile is a parsed SQL identity on that exact row type.
A negative lookup excludes visible routine and coercion candidates. -/
namespace SQLean.PLpgSQL.TriggerRecord
open Advanced SelectContract TriggerCommand
open Lean (Json toJson FromJson ToJson)

def body (name : Name) : PLProgram :=
  let row := Advanced.Expr.column none "new" none
  .assign "new" (.call [name] [row]) (.returnValue row .done)

def project? (r : Routine) : Option Name := do
  guard (header r)
  let .plpgsql (.assign "new" (.call [name] _) _) := r.body | none
  guard (TemporaryPlan.nameOK name && name != r.name && !InitialCatalog.routineNames.contains name &&
    !InitialCatalog.catalogNames.contains name)
  return name

structure Open (r : Routine) where
  callee : Name
  shape : project? r = some callee
  exactBody : (r.body == .plpgsql (body callee)) = true

def certify (r : Routine) : Option (Open r) := do
  match h : project? r with
  | none => none
  | some fn =>
    if exact : (r.body == .plpgsql (body fn)) = true then return ⟨fn,h,exact⟩
    none

def identity (callee table : Name) : Routine :=
  let ty : DataType := ⟨.named (some "public") table,[]⟩
  {name := callee,schema := some "public",arguments := [⟨none,ty,.input⟩],result := .scalar ty,
    body := .directReturn (.parameter (.numbered 1))}

structure Target where
  oid : Nat
  definition : String
  deriving FromJson, ToJson

structure Lookup where
  name : Name
  complete : Bool
  visibleType : Bool
  target : Option Target
  deriving FromJson, ToJson

def resolve? (callee : Name) (s : Site) (cat : Catalog) (snap : Snapshot) :
    Option (Option Nat) := do
  let [t] := cat | none
  guard (rowEvent s && integers t && s.table != callee)
  let lookup : Lookup ← (Lean.fromJson? snap.data).toOption
  guard (snap.data == toJson lookup && lookup.complete && !lookup.visibleType && lookup.name == callee)
  let some target := lookup.target | return none
  guard (oid target.oid && target.oid != snap.binding.functionOid &&
    (Advanced.parse target.definition).toOption == some (.routine (identity callee s.table)))
  return some target.oid

structure Entry (r : Routine) (cat : Catalog) (site : Site) (doc : Json) where
  program : Open r
  firing : Firing r cat site doc "triggerRecordCall"
  target : Option Nat
  lookup : resolve? program.callee site cat firing.snapshot = some target

def check? (w : Open r) (cat : Catalog) (s : Site) (doc : Json) :
    Option (Entry r cat s doc) := do
  let f ← bind? r cat s doc "triggerRecordCall"
  match h : resolve? w.callee s cat f.snapshot with
  | none => none
  | some target => return ⟨w,f,target,h⟩

def conditions := TriggerCommand.conditions ++ [
  "A BEFORE INSERT or UPDATE trigger sees NEW with exactly this live row type. The lookup covers visible overloads and coercion types. When present the supplied SQL identity is installed and executable. Its single composite parameter and result have this same row type."]

def Open.report (w : Open r) := pending "trigger-record-call" conditions
  ["Supply a row firing and triggerRecordCall with complete routine and type lookup."] [("callee",toJson w.callee)]

def Entry.issue (e : Entry r cat site doc) :=
  if e.target.isSome then none
  else some (TriggerCommand.issue "42883" ("No matching function resolves " ++ e.program.callee ++ "(NEW)"))

def Entry.report (e : Entry r cat site doc) := Json.mkObj [
  ("triggerOid",toJson e.firing.snapshot.binding.triggerOid),("callee",toJson e.program.callee),
  ("functionOid",toJson e.target),("newPreserved",toJson e.target.isSome)]

end SQLean.PLpgSQL.TriggerRecord
