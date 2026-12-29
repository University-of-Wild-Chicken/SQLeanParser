import SQLean.PLpgSQL.TriggerCommand
import SQLean.AdvancedParser

/-! Conditional row-trigger entry. No pg_trigger binding or table is inferred
from CREATE FUNCTION. Each listed site is a separate hypothesis, under which
the statement sequence must type-check and return an appropriate row image. -/
namespace SQLean.PLpgSQL.IsolationTrigger
open Advanced SelectContract
open Lean (Json toJson)

inductive Plan where
  | notice
  | logOld
  deriving BEq

private def table (name : Name) (columns : List (Name × DataType)) : CatalogTable :=
  {name, schema := some "public", columns := columns.map fun (n,t) =>
    {name := n, type := t, nullable := some true}}

def Plan.catalog : Plan → Catalog
  | .notice => [table "trigtest" [("key",⟨.text,[]⟩),("data",⟨.text,[]⟩)]]
  | .logOld =>
    let cols : List (Name × DataType) := [("a",⟨.int,[]⟩),("b",⟨.text,[]⟩)]
    [table "footrg1" cols,table "triglog" cols]

abbrev Site := RoutineContract.TriggerSite

def Plan.sites : Plan → List Site
  | .notice => ["insert","update","delete"].flatMap fun op =>
      ["before","after"].map fun timing =>
        {schema := "public",table := "trigtest",operation := op,
         timing,rowLevel := true}
  | .logOld => [{schema := "public",table := "footrg1",operation := "delete",timing := "before",
                  rowLevel := true}]

private def resultImage (s : Site) : Name :=
  if s.timing == "after" then "null" else if s.operation == "delete" then "old" else "new"

private def ref (n : Name) := Advanced.Expr.column none n none

/-- Even arms unreachable at the listed sites must be in the assignment
fragment. Never discard a dynamic command on a dead branch. -/
private def covered (vars : List Name) : Nat → PLProgram → Bool
  | 0,_ => false
  | _+1,.done => true
  | n+1,.assign target expr rest =>
    vars.contains target && [.null,ref "new",ref "old"].contains expr && covered vars n rest
  | n+1,.branch (.binary .eq (.column none k none) (.literal (.text _))) yes no rest =>
    ["tg_op","tg_when"].contains k && covered vars n yes && covered vars n no && covered vars n rest
  | _,_ => false

/-- Track image provenance through the selected control path. Text destinations
use the built-in composite output conversion. A record destination retains
the live tuple descriptor or NULL. Reject reads of unavailable OLD/NEW. -/
private def assignments (s : Site) (vars : List Name) : Nat → PLProgram →
    List (Name × Name) → Option (List (Name × Name))
  | 0,_,_ => none
  | _+1,.done,env => some env
  | n+1,.assign target expr next,env => do
    guard (vars.contains target)
    let value ← match expr with
      | .null => some "null"
      | .column none "new" none => if s.operation != "delete" then some "new" else none
      | .column none "old" none => if s.operation != "insert" then some "old" else none
      | _ => none
    assignments s vars n next ((target,value) :: env)
  | n+1,.branch (.binary .eq (.column none k none) (.literal (.text v))) yes no next,env => do
    let tag ← match k with
      | "tg_op" => some s.operation
      | "tg_when" => some s.timing
      | _ => none
    let out ← assignments s vars n (if tag.toUpper == v then yes else no) env
    assignments s vars n next out
  | _,_,_ => none

private def notice (s : Site) (ctx : Context) (program : PLProgram) : Bool := Id.run do
  let .declared [.scalar a,.scalar b,.recordVar recName] (.branch cond yes no
        (.branch timing after other (.raiseMessage .notice msg args
          (.returnValue (.column none result none) .done)))) .done := program | return false
  let vars := [a.name,b.name,recName]
  let plain (d : PLLocalDecl) := d == {name := d.name, type := ⟨.text,[]⟩}
  unless plain a && plain b && result == recName && vars.Nodup && vars.all (fun v =>
      RoutineContract.exactIdentifier v && !["new","old","found"].contains v &&
      !ctx.entryLocals.any (·.name == v)) do return false
  let fields := ["tg_name","tg_when","tg_level","tg_op",b.name,a.name]
  unless args == fields.map ref && formatSlots msg.toList == args.length do return false
  let paths := PLProgram.branch cond yes no (.branch timing after other .done)
  unless covered vars 32 paths do return false
  let some env := assignments s vars 32 paths [] | return false
  return env.lookup recName == some (resultImage s) &&
    env.lookup a.name == some (if s.operation == "delete" then "null" else "new") &&
    env.lookup b.name == some (if s.operation == "insert" then "null" else "old")

/-- Check the actual assignment and RETURN with the ordinary PL checker.
For the intervening INSERT, expand OLD.* in descriptor order. The entire
query and target specification must match the plain, unfiltered insert. -/
private def logOld (ctx : Context) (program : PLProgram) : Bool := Id.run do
  let .assignField "old" field expr (.mutation (.insert ins) none
      (.returnValue (.column none "old" none) .done)) := program | return false
  let .concat (.column (some "old") input none) (.literal (.text _)) := expr | return false
  let q : Advanced.Query := {body := .select {items := [.all (some "old")]}}
  let expected : Insert := {table := "triglog",source := .query q}
  unless field == input && ins == expected &&
    (writableTarget ctx ctx.entryLocals "old" (some field)).toOption == some ⟨.text,true⟩ do return false
  let some cols := tableRow? ctx.catalog (some "public") "footrg1" | return false
  unless tableRow? ctx.catalog none ins.table == some cols do return false
  let rest := PLProgram.assignField "old" field expr (.returnValue (ref "old") .done)
  return (checkCompiled .basicV37 ctx 1024 ctx.entryLocals rest).isOk

def fired (r : Routine) (p : Plan) (s : Site) : Bool := Id.run do
  let .plpgsql block := r.body | return false
  let some ctx := RoutineContract.triggerContext? r p.catalog s | return false
  return match p with
    | .notice => notice s ctx block
    | .logOld => logOld ctx block

structure Certificate (source : String) (r : Routine) where
  parsed : ((Advanced.parse source).toOption == some (.routine r)) = true
  header : TriggerCommand.header r = true
  access : RoutineContract.bodyAccessSupported r = true
  plan : Plan
  environment : WellFormedEnvironment plan.catalog (RoutineContract.parameters r)
  collations : CollationEnvironment .basicV37 plan.catalog
  supported : SupportedEnvironment plan.catalog (RoutineContract.parameters r)
  complete : ∀ s ∈ plan.sites, fired r plan s = true

def check? (source : String) (r : Routine) : Option (Certificate source r) := do
  let p ← match r.body with
    | .plpgsql (.declared ..) => some Plan.notice
    | .plpgsql (.assignField ..) => some Plan.logOld
    | _ => none
  if h : ((Advanced.parse source).toOption == some (.routine r)) = true ∧
      TriggerCommand.header r = true ∧ RoutineContract.bodyAccessSupported r = true ∧
      p.sites.all (fired r p) = true then
    let env ← (checkEnvironment .basicV37 p.catalog (RoutineContract.parameters r)).toOption
    return ⟨h.1,h.2.1,h.2.2.1,p,env.down.wellFormed,env.down.collations,env.down.supported,
      List.all_eq_true.mp h.2.2.2⟩
  none

def Certificate.issue {src r} (_ : Certificate src r) : Option Diagnostic := none

def Certificate.conditions {src r} (c : Certificate src r) := [
  "PostgreSQL 16.15, one enabled row trigger at depth one under each reported event and timing. The function is installed on the specified public table, without trigger arguments, filters or transition relations.",
  "The reported row descriptors are prerequisites for invocation. Stock pg_catalog then public, ordinary live columns, default collations, built-in operators, adequate privileges, no shadowing objects or intervening DDL.",
  if c.plan == .notice then
    "OLD and NEW are converted to text by record output for the notice. Message delivery and row values are external."
  else
    "A BEFORE DELETE firing on footrg1 has a writable OLD image. The visible triglog is an unrestricted writable table with exactly the listed columns. Concurrency and physical row selection are external."]

def Certificate.report {src r} (c : Certificate src r) : Json :=
  let tables := c.plan.catalog.map fun t => Json.mkObj [
    ("schema",toJson t.schema),("table",toJson t.name),
    ("columns",toJson (t.columns.map fun col => Json.mkObj [
      ("name",toJson col.name),("type",toJson (if col.type.name == .int then "int4" else "text"))]))]
  let sites := c.plan.sites.map fun s => Json.mkObj [
    ("table",toJson s.table),("operation",toJson s.operation),("timing",toJson s.timing),
    ("rowLevel",toJson s.rowLevel),("return",toJson (resultImage s))]
  Json.mkObj [("resolution","conditional-trigger-entry"),
    ("kind",toJson (if c.plan == .notice then "row-notice" else "old-row-insert")),
    ("requiredTables",toJson tables),("sites",toJson sites)]

end SQLean.PLpgSQL.IsolationTrigger
