import SQLean.PLpgSQL.CurrentOwner
import SQLean.PLpgSQL.TriggerBranch
import SQLean.AggregateContract.Checker

/-! Statement triggers have no OLD or NEW row. Compute a TRUNCATE audit
insert from a checked count(*) and TG_* fields using the actual pg_trigger
record. The counted rows are the pre-TRUNCATE bag for BEFORE and empty for
AFTER. An absent log is a reached lookup failure in either case. -/
namespace SQLean.PLpgSQL.TruncateLog
open Advanced SelectContract
open Lean (Json toJson)
abbrev Site := RoutineContract.TriggerSite

structure Plan where
  lead : String
  target : Name
  index : Nat
  deriving DecidableEq

private def ref (n : Name) := Advanced.Expr.column none n none

def plan? (p : PLProgram) : Option Plan := do
  let .declared ds (.executeSQL (.runtime (.concat (.literal (.text lead))
      (.call ["quote_ident"] [.column none "tg_table_name" none]))) [] (.into false [dest])
      (.mutation (.insert cmd) none (.returnValue .null .done))) .done := p | none
  guard (lead.toLower == "select count(*) from " && RoutineContract.exactIdentifier dest &&
    !dest.startsWith "tg_" && !["new","old","found"].contains dest &&
    ds == [.scalar {name := dest,type := ⟨.bigInt,[]⟩}])
  let .values [[_,_,_,.subscript (.column none "tg_argv" none) [.index (.literal (.int k))],_,_]] := cmd.source
    | none
  let args := Advanced.Expr.subscript (ref "tg_argv") [.index (.literal (.int k))]
  let fields := [ref "tg_op",ref "tg_level",ref "tg_when",args,ref "tg_table_name",ref dest]
  guard (cmd == {table := cmd.table,source := .values [fields]} && k ≤ 2147483647 &&
    RoutineContract.exactIdentifier cmd.table && !cmd.table.startsWith "pg_")
  return ⟨lead,cmd.table,k⟩

def eligible (r : Routine) : Bool :=
  RoutineContract.headerSupported r && r.arguments.isEmpty && r.defaults.isEmpty &&
    r.properties.isEmpty && RoutineContract.triggerKind? r == some .data

structure Open (r : Routine) where
  block : PLProgram
  plan : Plan
  header : eligible r = true
  source : r.body = .plpgsql block
  projected : plan? block = some plan

def certify (r : Routine) : Option (Open r) := do
  if h : eligible r = true then
    match source : r.body with
    | .plpgsql block =>
      match shape : plan? block with
      | some plan => return ⟨block,plan,h,source,shape⟩
      | none => none
    | _ => none
  else none

abbrev Row := List (Option String)

structure Field where
  name : String
  type : String
  nullable : Bool
  deriving Lean.FromJson, Lean.ToJson

structure Destination where
  oid : Nat
  schema : String
  name : String
  columns : List Field
  rows : List Row
  deriving Lean.FromJson, Lean.ToJson

def attributes (d : Destination) : Bool :=
  d.oid > 0 && d.oid < 4294967296 && d.schema == "public" &&
  (d.columns.map Field.name).Nodup && d.columns.all (fun f => DDLContract.userColumn f.name && f.nullable) &&
  [["text","text","text","text","name","bigint"],["text","text","text","text","text","bigint"]].contains
    (d.columns.map Field.type)

def accepted (d : Destination) (row : Row) : Bool :=
  row.length == d.columns.length && (d.columns.zip row).all fun (col,v) =>
    match v with
    | none => col.nullable
    | some s =>
      !s.contains '\u0000' && match col.type with
      | "text" => true
      | "name" => s.utf8ByteSize < 64
      | "bigint" => s.toInt?.any (fun n =>
        toString n == s && -9223372036854775808 ≤ n && n ≤ 9223372036854775807)
      | _ => false

structure Input where
  binding : TriggerSite.Binding
  rows : List TriggerBranch.Image
  log : Option Destination

def typeBits (site : Site) := if site.timing == "before" then 34 else 32

def binding? (r : Routine) (site : Site) (j : Json) : Option TriggerSite.Binding := do
  let b : TriggerSite.Binding := ⟨← (j.getObjValAs? Nat "triggerOid").toOption,
    ← (j.getObjValAs? Nat "relationOid").toOption, ← (j.getObjValAs? Nat "functionOid").toOption,
    ← (j.getObjValAs? String "triggerName").toOption, ← (j.getObjValAs? (List String) "arguments").toOption⟩
  guard (b.valid && j == (b.record r site).setObjVal! "typeBits" (toJson (typeBits site)))
  return b

def decode? (r : Routine) (plan : Plan) (site : Site) (catalog : Catalog) (j : Json) : Option Input := do
  guard (site.valid && site.operation == "truncate" && site.schema == "public" &&
    site.table != plan.target && !site.table.startsWith "pg_")
  let [t] := catalog | none
  guard (t.name == site.table && t.schema == some site.schema && t.matchesReference site.table &&
    t.keys.isEmpty && t.columns.all (fun c => c.nullable == some true && DDLContract.userColumn c.name &&
      c.defaultValue.isNone && [TypeName.int,.text].contains c.type.name && c.type.modifiers.isEmpty))
  let cols ← tableRow? catalog (some site.schema) site.table
  let bound ← (j.getObjVal? "triggerBinding").toOption
  let b ← binding? r site bound
  let data ← (j.getObjVal? "triggerTruncate").toOption
  let values ← (data.getObjVal? "beforeRows").toOption
  let raw ← values.getArr?.toOption
  guard (raw.size ≤ 4096)
  let rows ← raw.toList.mapM (TriggerBranch.image? cols true)
  let log ← (data.getObjValAs? (Option Destination) "log").toOption
  guard (log.all fun d => d.name == plan.target && attributes d && d.oid != b.relationOid &&
    d.rows.all (accepted d))
  let base := Json.mkObj [("tables",← (j.getObjVal? "tables").toOption),
    ("triggerInvocation",← (j.getObjVal? "triggerInvocation").toOption)]
  let detail := Json.mkObj [("beforeRows",values),("name",toJson plan.target),("log",toJson log),
    ("complete",toJson true)]
  guard (TriggerSite.tableInput catalog base site &&
    j == (((base.setObjVal! "triggerBinding" bound).setObjVal! "triggerDepth" (toJson 1)).setObjVal!
      "triggerTruncate" detail))
  return ⟨b,rows,log⟩

def countQuery (site : Site) : Advanced.Query :=
  {body := .select {items := [.expression .countAll none],source := some (.table site.table none [] none)}}

def command (p : Plan) (s : Site) := p.lead ++ CurrentOwner.quote s.table

def reparsed (p : Plan) (s : Site) : Bool := Id.run do
  let sql := command p s
  let .ok tree := PostgresGrammar.parse sql | return false
  unless (PostgresGrammar.ReductionErrors.first tree.lexical.pieces tree.grammatical.tree).isNone do return false
  let .ok (.query q) := Advanced.parse sql | return false
  return q == countQuery s

def count (site : Site) (input : Input) : Nat :=
  if site.timing == "before" then input.rows.length else 0

def inserted (p : Plan) (s : Site) (v : Input) : Row :=
  [some "TRUNCATE",some "STATEMENT",some s.timing.toUpper,v.binding.arguments[p.index]?,
    some s.table,some (toString (count s v))]

theorem beforeCount {s : Site} {v : Input} (h : s.timing = "before") :
    (inserted p s v)[5]? = some (some (toString v.rows.length)) := by
  simp [inserted,count,h]

theorem afterCount {s : Site} (h : s.timing = "after") :
    (inserted p s v)[5]? = some (some "0") := by
  simp [inserted,count,h]
  rfl

inductive Effect (p : Plan) (s : Site) (v : Input) : Option (List Row) → Prop where
  | missing (absent : v.log = none) : Effect p s v none
  | append (present : v.log = some d) (typed : accepted d (inserted p s v) = true) :
      Effect p s v (some (d.rows ++ [inserted p s v]))

theorem Effect.unique (lhs : Effect p s v xs) (rhs : Effect p s v ys) : xs = ys := by
  cases lhs <;> cases rhs <;> simp_all

structure Certificate (catalog : Catalog) (r : Routine) (site : Site) (j : Json) where
  program : Open r
  context : Context
  input : Input
  result : Option (List Row)
  bound : RoutineContract.triggerContext? r catalog site = some context
  supplied : decode? r program.plan site catalog j = some input
  dynamic : reparsed program.plan site = true
  aggregate : AggregateContract.Certificate .basicV37 catalog [] (countQuery site)
  descriptor : aggregate.output = [AggregateContract.countColumn]
  effect : Effect program.plan site input result

def instantiate? (w : Open r) (catalog : Catalog) (site : Site) (j : Json) :
    Option (Certificate catalog r site j) := do
  match bound : RoutineContract.triggerContext? r catalog site, supplied : decode? r w.plan site catalog j with
  | some ctx, some input =>
    if dynamic : reparsed w.plan site = true then
      let agg ← (AggregateContract.check .basicV37 catalog [] (countQuery site)).toOption
      if descriptor : agg.output = [AggregateContract.countColumn] then
        match present : input.log with
        | none => return ⟨w,ctx,input,none,bound,supplied,dynamic,agg,descriptor,.missing present⟩
        | some d =>
          if typed : accepted d (inserted w.plan site input) = true then
            return ⟨w,ctx,input,some (d.rows ++ [inserted w.plan site input]),
              bound,supplied,dynamic,agg,descriptor,.append present typed⟩
          none
      else none
    else none
  | _,_ => none

def conditions := [
  "The supplied pg_trigger record fires once as a regular TRUNCATE statement trigger on a single public heap, with a complete input row bag, stock quote_ident, quote_all_identifiers off and no other triggers or hooks.",
  "The firing table is visible under its unqualified name. The audit log is either absent from the entire search path or an independent visible public heap with the stated writable nullable fields and complete rows. The trigger can read the source and insert into the log without constraints, policies or intervening changes.",
  "The result stops at the trigger boundary. A successful firing appends one audit row. An error exposes no successor table."]

def Open.report (w : Open r) :=
  Json.mkObj [("kind","truncate-log"),("stage","trigger-firing"),("conditions",toJson conditions),
    ("target",toJson w.plan.target),("argumentIndex",toJson w.plan.index),
    ("obligations",toJson ["Supply a complete before-row bag and log inventory.",
      "Bind one installed statement trigger with the prescribed timing, relation and argument bytes."])]

def Certificate.report (c : Certificate catalog r site j) :=
  Json.mkObj [("stage","trigger-firing"),("descriptorStatus","unsupported"),
    ("descriptorDiagnostic","plpgsql_dynamic_sql"),("triggerOid",toJson c.input.binding.triggerOid),
    ("sql",toJson (command c.program.plan site)),("count",toJson (count site c.input)),
    ("target",toJson c.program.plan.target),("sqlstate",if c.result.isSome then "00000" else "42P01"),
    ("outputRows",toJson c.result)]

end SQLean.PLpgSQL.TruncateLog
