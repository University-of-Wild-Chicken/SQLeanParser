import SQLean.PLpgSQL.Initial
import SQLean.PLpgSQL.TriggerSite
import SQLean.PLpgSQL.RuntimeSQL

/-! A reached, unqualified zero-argument lookup may precede an outer
range function or a trigger's return. The inline case catches the
lookup error, obtains empty PG_EXCEPTION_DETAIL and rethrows it. -/
namespace SQLean.PLpgSQL.CalleeSites
open Advanced SelectContract
open Lean (Json toJson)

def absence (name : Name) := Json.mkObj [("name",toJson name),("complete",toJson true),
  ("visibleType",toJson false),("publicUsage",toJson true)]

def conditions := [
  "Stock PostgreSQL 16.15 with pg_catalog before public and no temporary objects, search path changes or hooks. Complete lookup excludes all visible overloads and coercion types. No resource errors intervene."]

def issue (name : Name) : Diagnostic :=
  ⟨"postgresql.42883","No matching zero-argument function resolves " ++ name⟩

structure Inline where
  callee : Name
  range : Name
  consumer : Name
  detail : Name
  alias : Name
  field : Name
  text : String

def Inline.body (p : Inline) : PLProgram :=
  let descriptor : FunctionResultColumn := ⟨p.field,⟨⟨.int,[]⟩,false,false,[]⟩,none,0⟩
  let source : FunctionTable := ⟨false,false,false,some p.alias,[],[[]],[descriptor]⟩
  let f := Advanced.Expr.call [p.range] [.call [p.callee] [],.literal (.text p.text)]
  let projection := Advanced.Expr.call [p.consumer] [.column none p.field none]
  let q : Advanced.Query := {body := .select {items := [.expression projection],source := some (.functionTable source [f])}}
  let test := Advanced.Expr.pattern (.column none p.detail none) (.literal (.text "syntax error in service file%")) false
  let handler := PLProgram.diagnostics true [(p.detail,.detail)]
    (.branch (.unary .not test) (.rethrow .done) .done .done)
  .handled [.scalar {name := p.detail,type := ⟨.text,[]⟩}] (.performRows q .done)
    (.last [.others] handler) .done

def inlinePlan? (b : PLProgram) : Option Inline := do
  let .handled [.scalar d] (.performRows q .done) _ .done := b | none
  let .select s := q.body | none
  let [.expression (.call [consumer] [.column none field none]) none] := s.items | none
  let some (.functionTable source [.call [range] [.call [callee] [],.literal (.text text)]]) := s.source | none
  let alias ← source.alias
  guard (d.name != field && [alias,field,callee,range,consumer,d.name].all (fun n =>
    RuntimeSQL.simpleIdentifier n && !["found","sqlstate","sqlerrm"].contains n))
  return ⟨callee,range,consumer,d.name,alias,field,text⟩

structure InlineOpen (b : PLProgram) where
  plan : Inline
  entry : inlinePlan? b = some plan
  exactBody : (b == plan.body) = true
  missing : Initial.missingCall {} [plan.callee] [] = some (.lookup (.noRoutine plan.callee))

def inline? (b : PLProgram) : Option (InlineOpen b) := do
  match entry : inlinePlan? b with
  | none => none
  | some p =>
    if same : (b == p.body) = true then
      match missing : Initial.missingCall {} [p.callee] [] with
      | some _ =>
        let h := (Initial.missingCall_bound missing).2.2.2
        return ⟨p,entry,same,missing.trans (congrArg some h)⟩
      | none => none
    else none

def inlineConditions := conditions ++ [
  "The inline exception handler observes empty PG_EXCEPTION_DETAIL for a missing function. Its negative LIKE condition holds, so it rethrows before any range-function execution."]

def InlineOpen.report (w : InlineOpen b) := Json.mkObj [
  ("kind","range-argument"),("stage","inline-execution"),("callee",toJson w.plan.callee),
  ("outer",toJson w.plan.range),("conditions",toJson inlineConditions),
  ("obligations",toJson ["Supply plpgsqlRoutineAbsence for the zero-argument call in the range-function arguments."])]

def InlineOpen.doc (w : InlineOpen b) := Json.mkObj [
  ("tables",.arr #[]),("plpgsqlRoutineAbsence",absence w.plan.callee)]

structure InlineEntry (b : PLProgram) (schema : String) where
  program : InlineOpen b
  covered : ((Json.parse schema).toOption == some program.doc) = true

def execute? (w : InlineOpen b) (schema : String) : Option (InlineEntry b schema) :=
  if covered : ((Json.parse schema).toOption == some w.doc) = true then some ⟨w,covered⟩ else none

def InlineEntry.result (e : InlineEntry b schema) : Option Diagnostic × List (String × Json) :=
  let p := e.program.plan
  (some (issue p.callee),[("rangeArgument",Json.mkObj [("callee",toJson p.callee),
    ("outer",toJson p.range),("sqlstate","42883"),("detail",""),("rethrown",toJson true)])])

abbrev Site := RoutineContract.TriggerSite

def triggerPlan? (r : Routine) : Option Name := do
  guard (RoutineContract.headerSupported r && r.arguments.isEmpty && r.defaults.isEmpty &&
    r.schema.all (· == "public") && r.properties.isEmpty && RoutineContract.triggerKind? r == some .data)
  let .plpgsql (.perform (.call [n] []) (.returnValue .null .done)) := r.body | none
  return n

structure TriggerOpen (r : Routine) where
  callee : Name
  entry : triggerPlan? r = some callee
  missing : Initial.missingCall {self := some r.name} [callee] [] = some (.lookup (.noRoutine callee))

def trigger? (r : Routine) : Option (TriggerOpen r) := do
  match entry : triggerPlan? r with
  | none => none
  | some n =>
    match missing : Initial.missingCall {self := some r.name} [n] [] with
    | none => none
    | some _ =>
      let h := (Initial.missingCall_bound missing).2.2.2
      return ⟨n,entry,missing.trans (congrArg some h)⟩

def triggerConditions := conditions ++ [
  "The binding belongs to the supplied enabled BEFORE INSERT row trigger. The trigger reaches PERFORM before returning NULL. No other trigger or tuple routing failure intervenes."]

def TriggerOpen.report (w : TriggerOpen r) := Json.mkObj [
  ("kind","trigger-callee"),("stage","trigger-firing"),("callee",toJson w.callee),
  ("conditions",toJson triggerConditions),
  ("obligations",toJson ["Supply the trigger table, firing, depth, triggerBinding and plpgsqlRoutineAbsence."])]

def binding? (r : Routine) (cat : Catalog) (site : Site) (doc : Json) (callee : Name) :
    Option TriggerSite.Binding := do
  guard (site.schema == "public" && site.rowLevel && site.operation == "insert" && site.timing == "before")
  let [t] := cat | none
  guard (t.schema == some site.schema && t.name == site.table && t.exposeUnqualified &&
    t.name != callee && t.keys.isEmpty && !InitialCatalog.relationNames.contains t.name)
  let base := Json.mkObj [("tables",← (doc.getObjVal? "tables").toOption),
    ("triggerInvocation",← (doc.getObjVal? "triggerInvocation").toOption)]
  let raw ← (doc.getObjVal? "triggerBinding").toOption
  let b ← TriggerSite.binding? r site raw
  let bound := (base.setObjVal! "triggerBinding" raw).setObjVal! "triggerDepth" (toJson 1)
  guard (TriggerSite.tableInput cat base site && doc == bound.setObjVal! "plpgsqlRoutineAbsence" (absence callee))
  return b

structure TriggerEntry (r : Routine) (cat : Catalog) (site : Site) (doc : Json) where
  program : TriggerOpen r
  context : Context
  binding : TriggerSite.Binding
  inputs : RoutineContract.triggerContext? r cat site = some context
  supplied : binding? r cat site doc program.callee = some binding

def fire? (w : TriggerOpen r) (cat : Catalog) (site : Site) (doc : Json) :
    Option (TriggerEntry r cat site doc) := do
  let _ ← (checkEnvironment .basicV37 cat (RoutineContract.parameters r)).toOption
  match inputs : RoutineContract.triggerContext? r cat site, h : binding? r cat site doc w.callee with
  | some ctx,some b => return ⟨w,ctx,b,inputs,h⟩
  | _,_ => none

def TriggerEntry.report (e : TriggerEntry r cat site doc) := Json.mkObj [
  ("stage","trigger-firing"),("triggerOid",toJson e.binding.triggerOid),
  ("callee",toJson e.program.callee),("sqlstate","42883")]

end SQLean.PLpgSQL.CalleeSites
