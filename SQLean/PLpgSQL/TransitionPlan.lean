import SQLean.PLpgSQL.TriggerSite
import SQLean.InitialCatalog.Relations
import SQLean.AdvancedParser
import SQLean.PostgresGrammar.ReductionErrors
import SQLean.ExplainContract

/-! FOR EXECUTE over EXPLAIN of transition relations. The statement is
read from a literal, has no external or PL parameters, and plans a SELECT
without running it. Rebuild a typed FOR EXPLAIN loop with the same locals,
body and continuation. Optional observed plan rows specialize a separate
universal text-fold judgment. The optimizer itself is outside this model. -/
namespace SQLean.PLpgSQL.TransitionPlan
open Advanced SelectContract
open Lean (Json toJson)
abbrev Site := RoutineContract.TriggerSite

inductive Input where
  | one (name : Name)
  | both (left right leftAlias rightAlias key : Name)
  deriving BEq, DecidableEq

def Input.names : Input → List Name
  | .one n => [n]
  | .both l r .. => [l,r]

def Input.key : Input → Option Name
  | .one _ => none
  | .both _ _ _ _ k => some k

def Input.query (i : Input) : Advanced.Query :=
  let src : Advanced.From := match i with
    | .one n => .table n
    | .both l r a b k => .join .full (.table l (some a)) (.table r (some b)) (.using [k])
  {body := .select {items := [.all none none], source := some src}}

def options : List ExplainOption :=
  [.setting "timing" (.text "off"), .setting "costs" (.text "off"),.setting "verbose" (.text "on")]

def parsed? (sql : String) : Option Input := do
  guard (sql.utf8ByteSize ≤ 4096 && !sql.contains ';' && !sql.contains '\u0000')
  let tree ← (PostgresGrammar.parse sql).toOption
  guard (PostgresGrammar.ReductionErrors.first tree.lexical.pieces tree.grammatical.tree).isNone
  let .explain opts q ← (Advanced.parse sql).toOption | none
  let .select sel := q.body | none
  let i ← match sel.source with
    | some (.table n none [] none) => some (Input.one n)
    | some (.join .full (.table l (some a) [] none) (.table r (some b) [] none) (.using [k])) => do
      guard (a != b && l != r && [a,b,k].all RoutineContract.exactIdentifier)
      pure (Input.both l r a b k)
    | _ => none
  guard (opts == options && q == i.query && i.names.all (fun n =>
    RoutineContract.exactIdentifier n && !InitialCatalog.relationNames.contains n))
  return i

private def ref (n : Name) := Advanced.Expr.column none n none
private def localText (n : Name) := PLDeclaration.scalar {name := n,type := ⟨.text,[]⟩}

structure Plan where
  source : Input
  accumulator : Name
  line : Name
  sql : String
  deriving DecidableEq

def Plan.loop (p : Plan) (dynamic : Bool) : PLProgram :=
  let total := p.accumulator
  let add := PLProgram.assign total (.concat (.concat (ref total) (ref p.line)) (.literal (.text "\n"))) .done
  let tail := PLProgram.raiseMessage .info "%" [ref total] (.returnValue (ref "new") .done)
  let main := if dynamic then
      PLProgram.forExecute none [p.line] (.runtime (.literal (.text p.sql))) [] add tail
    else PLProgram.forExplain none [p.line] options p.source.query add tail
  .declared [localText total,localText p.line] (.assign total (.literal (.text "")) main) .done

def plan? (body : PLProgram) : Option Plan := do
  let .declared _ (.assign total _ (.forExecute none [line] (.runtime (.literal (.text sql))) [] _ _)) .done := body
    | none
  guard (line != total && [line,total].all (fun n => RoutineContract.exactIdentifier n &&
    !n.startsWith "tg_" && !["old","new","found"].contains n))
  let p : Plan := ⟨← parsed? sql,total,line,sql⟩
  guard (body == p.loop true)
  return p

def eligible (r : Routine) : Bool :=
  RoutineContract.headerSupported r && r.arguments.isEmpty && r.defaults.isEmpty &&
    r.properties.isEmpty && RoutineContract.triggerKind? r == some .data

structure Open (r : Routine) where
  block : PLProgram
  plan : Plan
  header : eligible r = true
  source : r.body = .plpgsql block
  shape : plan? block = some plan
  parsed : parsed? plan.sql = some plan.source
  exactBody : (block == plan.loop true) = true
  command : ((Advanced.parse plan.sql).toOption == some (.explain options plan.source.query)) = true

def certify (r : Routine) : Option (Open r) := do
  if h : eligible r = true then
    match source : r.body with
    | .plpgsql block =>
      match shape : plan? block with
      | some plan =>
        if parsed : parsed? plan.sql = some plan.source then
          if exactBody : (block == plan.loop true) = true then
            if cmd : ((Advanced.parse plan.sql).toOption == some (.explain options plan.source.query)) = true then
              return ⟨block,plan,h,source,shape,parsed,exactBody,cmd⟩
        none
      | none => none
    | _ => none
  else none

def normalized (r : Routine) (p : Plan) := {r with body := .plpgsql (p.loop false)}

/-- Model the repeated text assignments, including the trailing newline. -/
def collect (start : String) : List String → String
  | [] => start
  | l::ls => collect ((start ++ l) ++ "\n") ls

theorem collected (rows : List String) (start : String) :
    collect start rows = start ++ String.join (rows.map (· ++ "\n")) := by
  induction rows generalizing start with
  | nil => simp [collect]
  | cons l ls ih => simp [collect,ih,String.append_assoc]

theorem composed (xs ys : List String) (acc : String) :
    collect acc (xs ++ ys) = collect (collect acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons l ls ih => simp [collect,ih]

def missing (site : Site) (i : Input) :=
  i.names.filter (fun n => site.oldTable != some n && site.newTable != some n)

inductive Fault where
  | absent (relation : Name)
  | key (column : Name)
  deriving DecidableEq

def Fault.code : Fault → String
  | .absent _ => "42P01"
  | .key _ => "42703"

def Fault.reason : Fault → String
  | .absent _ => "relation_binding"
  | .key _ => "join_key_binding"

def problem? (site : Site) (i : Input) (cols : List Name) : Option Fault :=
  match missing site i with
  | n :: _ => some (.absent n)
  | [] => i.key.bind (fun k => if cols.contains k then none else some (.key k))

theorem keyAbsent {cols : List Name} (names : missing site input = []) (key : input.key = some k)
    (absent : k ∉ cols) : problem? site input cols = some (.key k) := by
  simp [problem?,names,key,absent]

theorem missingFirst (h : missing site input = n :: ns) :
    problem? site input cols = some (.absent n) := by simp [problem?,h]

structure Observation where
  absent : List String
  planLines : Option (List String)
  deriving Lean.FromJson, Lean.ToJson

structure Firing where
  binding : TriggerSite.Binding
  observation : Observation

def bits (site : Site) : Nat :=
  if site.operation == "insert" then 4 else if site.operation == "update" then 16 else 8

def firing? (r : Routine) (p : Plan) (site : Site) (j : Json) : Option Firing := do
  let raw ← (j.getObjVal? "triggerBinding").toOption
  let b : TriggerSite.Binding := ⟨← (raw.getObjValAs? Nat "triggerOid").toOption,
    ← (raw.getObjValAs? Nat "relationOid").toOption, ← (raw.getObjValAs? Nat "functionOid").toOption,
    ← (raw.getObjValAs? String "triggerName").toOption, ← (raw.getObjValAs? (List String) "arguments").toOption⟩
  let record := (((b.record r site).setObjVal! "typeBits" (toJson (bits site))).setObjVal!
    "oldTable" (toJson site.oldTable)).setObjVal! "newTable" (toJson site.newTable)
  guard (b.valid && raw == record)
  let data ← (j.getObjValAs? Observation "triggerTransition").toOption
  guard (data.absent == missing site p.source &&
    data.planLines.all (fun rows => !rows.isEmpty && rows.length ≤ 1024 &&
      rows.all (fun line => line.utf8ByteSize ≤ 65536 && !line.contains '\u0000' && !line.contains '\n')))
  return ⟨b,data⟩

def witness? (r : Routine) (p : Plan) (site : Site) (cat : Catalog) (j : Json) :
    Option (Option Firing) := do
  let [table] := cat | none
  guard (site.valid && site.operation != "truncate" && site.timing == "after" && !site.rowLevel && site.schema == "public" &&
    table.name == site.table && table.schema == some site.schema && !p.source.names.contains table.name &&
    table.columns.all (fun c => DDLContract.userColumn c.name && c.type.modifiers.isEmpty &&
      [TypeName.int,.text].contains c.type.name && c.defaultValue.isNone))
  let base := Json.mkObj [("tables",← (j.getObjVal? "tables").toOption),
    ("triggerInvocation",← (j.getObjVal? "triggerInvocation").toOption)]
  guard (TriggerSite.tableInput cat base site)
  if j == base then
    guard (missing site p.source).isEmpty
    return none
  let f ← firing? r p site j
  guard (j == (((base.setObjVal! "triggerBinding" (← (j.getObjVal? "triggerBinding").toOption)).setObjVal!
    "triggerDepth" (toJson 1)).setObjVal! "triggerTransition" (toJson f.observation)))
  return some f

def attributes (catalog : Catalog) := catalog.flatMap (fun t => t.columns.map Column.name)

structure Descriptor (cat : Catalog) (r : Routine) (site : Site) (p : Plan) (ctx : Context) where
  resolved : problem? site p.source (attributes cat) = none
  typed : RoutineContract.TriggerCertificate .basicV37 cat (normalized r p) site
  explained : ExplainContract.Certificate .basicV37 ctx.readCatalog [] (.explain options p.source.query)
  checked : ExplainContract.check .basicV37 ctx.readCatalog [] options p.source.query = .ok explained
  text : explained.output = [⟨"QUERY PLAN",.text,false⟩]

structure Refutation (cat : Catalog) (site : Site) (p : Plan) (ctx : Context) where
  fault : Fault
  failed : problem? site p.source (attributes cat) = some fault
  issue : Diagnostic
  observed : ExplainContract.check .basicV37 ctx.readCatalog [] options p.source.query =
    .error (.invalid issue)
  identified : issue.code = fault.reason

theorem Refutation.excludes (failure : Refutation cat site p ctx) :
    ¬ Nonempty (Descriptor cat r site p ctx) := by
  rintro ⟨cert⟩
  have impossible := cert.checked.symm.trans failure.observed
  contradiction

structure Entry (r : Routine) (cat : Catalog) (site : Site) (doc : Json) where
  program : Open r
  context : Context
  firing : Option Firing
  location : RoutineContract.triggerContext? r cat site = some context
  supplied : witness? r program.plan site cat doc = some firing
  result : Except (Refutation cat site program.plan context) (Descriptor cat r site program.plan context)

def check? (w : Open r) (cat : Catalog) (site : Site) (doc : Json) :
    Option (Entry r cat site doc) := do
  let _ ← (checkEnvironment .basicV37 cat (RoutineContract.parameters r)).toOption
  match location : RoutineContract.triggerContext? r cat site, supplied : witness? r w.plan site cat doc with
  | some ctx, some firing =>
    match fault : problem? site w.plan.source (attributes cat) with
    | none =>
      let cert ← (RoutineContract.checkTrigger .basicV37 cat (normalized r w.plan) site).toOption
      match checked : ExplainContract.check .basicV37 ctx.readCatalog [] options w.plan.source.query with
      | .ok plan =>
        if text : plan.output = [⟨"QUERY PLAN",.text,false⟩] then
          return ⟨w,ctx,firing,location,supplied,.ok ⟨fault,cert,plan,checked,text⟩⟩
        none
      | _ => none
    | some problem =>
      guard (firing.all (·.observation.planLines.isNone))
      match failed : ExplainContract.check .basicV37 ctx.readCatalog [] options w.plan.source.query with
      | .error (.invalid d) =>
        if identified : d.code = problem.reason then
          return ⟨w,ctx,firing,location,supplied,.error ⟨problem,fault,d,failed,identified⟩⟩
        none
      | _ => none
  | _,_ => none

def conditions := [
  "The regular AFTER STATEMENT trigger has the supplied transition relations. Columns are live, stored int4 or text attributes. Stock PostgreSQL 16.15 built-ins and EXPLAIN options apply, without intervening changes or hooks.",
  "A firing additionally requires the installed trigger record and closed lookup for any missing relation. EXPLAIN does not run its child. A concrete INFO message is conditional on the supplied plan rows, including their order and spacing."]

def Open.report (w : Open r) := Json.mkObj [
  ("kind","transition-plan"),("stage","trigger-descriptor"),("relations",toJson w.plan.source.names),
  ("usingKey",toJson w.plan.source.key),("conditions",toJson conditions),
  ("obligations",toJson ["Supply the trigger event, timing, level and transition aliases on a represented heap.",
    "A concrete firing needs a matched pg_trigger binding. Observed plan rows are optional."])]

def Entry.issue (e : Entry r cat site doc) : Option Diagnostic :=
  match e.result with
  | .error failure => some ⟨"postgresql." ++ failure.fault.code,"The transition relation or FULL JOIN key is absent"⟩
  | .ok _ => none

def Entry.report (e : Entry r cat site doc) :=
  let base := [("stage",if e.firing.isSome then toJson "trigger-firing" else toJson "trigger-descriptor"),
    ("relations",toJson e.program.plan.source.names),("usingKey",toJson e.program.plan.source.key)]
  let firing := e.firing.toList.map (fun f => ("triggerOid",toJson f.binding.triggerOid))
  let result := match e.result with
    | .error failure => [("sqlstate",toJson failure.fault.code)]
    | .ok _ =>
      [("planColumn",Json.mkObj [("name","QUERY PLAN"),("type","text"),("nullable",toJson false)]),
       ("messageLevel",toJson "INFO")] ++
      (e.firing.bind (·.observation.planLines)).toList.map (fun rows => ("message",toJson (collect "" rows)))
  Json.mkObj (base ++ firing ++ result)

end SQLean.PLpgSQL.TransitionPlan
