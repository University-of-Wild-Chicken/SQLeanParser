import SQLean.PLpgSQL.TriggerSite
import SQLean.PLpgSQL.DynamicStatement
import SQLean.DDLContract.SchemaCreate
import SQLean.InitialCatalog.Relations

/-! A BEFORE INSERT statement trigger on a partitioned parent still holds
the parent's executor relation open. In PostgreSQL 16.15 the check in
MergeAttributes for PARTITION OF precedes heap_create_with_catalog.
For a separate ATTACH command, an earlier ordinary CREATE must first
succeed. The two orders give different first errors on a duplicate child. -/
namespace SQLean.PLpgSQL.PartitionBlock
open Advanced SelectContract
open Lean (Json toJson)
abbrev Site := RoutineContract.TriggerSite
abbrev Namespace := TableNamespace.State

structure Plan where
  parent : Name
  child : Name
  bound : Nat
  first : Option Name
  deriving BEq, DecidableEq

def Plan.heap (p : Plan) (col : Name) : CreateTable :=
  {name := p.child,columns := [{name := col,type := ⟨.int,[]⟩}]}

def Plan.commands (p : Plan) : List Advanced.Statement :=
  let bound := TablePartitionBound.list [.literal (.int p.bound)]
  match p.first with
  | none => [.createTable {name := p.child,columns := [], options := {origin := .partition ⟨none,p.parent⟩ bound}}]
  | some col => [.createTable (p.heap col),
      .relationAlteration ⟨.table,.relation false .descendants ⟨[p.parent],[]⟩
        [.attach ⟨[p.child],[]⟩ (some (.ordinary bound))]⟩]

def literals : Nat → PLProgram → Option (List String)
  | _, .returnValue .null .done => some []
  | n+1, .executeSQL (.runtime (.literal (.text sql))) [] .discard next => do
    return sql :: (← literals n next)
  | _, _ => none

def namesOK (p : Plan) : Bool :=
  p.parent != p.child && p.bound ≤ 2147483647 && p.first.all DDLContract.userColumn &&
  [p.parent,p.child].all (fun n => RuntimeSQL.simpleIdentifier n && !n.startsWith "pg_" &&
    !n.startsWith "_" && n.utf8ByteSize ≤ 62 && !InitialCatalog.relationNames.contains n)

def project? (commands : List Advanced.Statement) : Option Plan := do
  let p ← match commands with
    | [.createTable t] => do
      let .partition ⟨none,parent⟩ (.list [.literal (.int n)]) := t.options.origin | none
      pure (Plan.mk parent t.name n none)
    | [.createTable t,.relationAlteration ⟨.table,.relation false .descendants ⟨[parent],[]⟩
        [.attach ⟨[child],[]⟩ (some (.ordinary (.list [.literal (.int n)])))]⟩] => do
      let [col] := t.columns | none
      pure (Plan.mk parent child n (some col.name))
    | _ => none
  guard (namesOK p && p.commands == commands)
  return p

def eligible (r : Routine) : Bool :=
  RoutineContract.headerSupported r && r.schema.all (· == "public") && r.arguments.isEmpty && r.defaults.isEmpty &&
    r.properties.isEmpty && (r.result matches .scalar _) && RoutineContract.triggerKind? r == some .data

structure Open (r : Routine) where
  block : PLProgram
  commands : List String
  plan : Plan
  header : eligible r = true
  source : r.body = .plpgsql block
  projected : literals 2 block = some commands
  parsed : ((commands.mapM DynamicStatement.parse?) == some plan.commands) = true
  restricted : namesOK plan = true

def certify (r : Routine) : Option (Open r) := do
  if h : eligible r = true then
    match source : r.body with
    | .plpgsql block =>
      match body : literals 2 block with
      | some sql =>
        let p ← project? (← sql.mapM DynamicStatement.parse?)
        if parsed : ((sql.mapM DynamicStatement.parse?) == some p.commands) = true then
          if valid : namesOK p = true then return ⟨block,sql,p,h,source,body,parsed,valid⟩
        none
      | none => none
    | _ => none
  else none

def Plan.site (p : Plan) : Site := ⟨"public",p.parent,"insert","before",false,none,none⟩

def binding? (r : Routine) (site : Site) (j : Json) : Option TriggerSite.Binding := do
  let b : TriggerSite.Binding := ⟨← (j.getObjValAs? Nat "triggerOid").toOption,
    ← (j.getObjValAs? Nat "relationOid").toOption, ← (j.getObjValAs? Nat "functionOid").toOption,
    ← (j.getObjValAs? String "triggerName").toOption, ← (j.getObjValAs? (List String) "arguments").toOption⟩
  let expected := ((b.record r site).setObjVal! "typeBits" (toJson 6)).setObjVal! "kind" "p"
  guard (b.valid && j == expected)
  return b

def parent (b : TriggerSite.Binding) (col : Name) := Json.mkObj [
  ("relationOid",toJson b.relationOid),("strategy","l"),("partattrs","1"),("opclass","pg_catalog.int4_ops"),
  ("column",toJson col),("attributeCount",toJson 1),("partitionCount",toJson 0),("permanent",toJson true),
  ("owner",toJson true),("superuser",toJson true),("rls",toJson false),
  ("searchPath",toJson ["pg_catalog","public"])]

structure Input where
  binding : TriggerSite.Binding
  names : Namespace

def closed (p : Plan) (s : Namespace) (cat : Catalog) : Bool :=
  let names := s.relations.map Prod.snd
  let rowTypes := names.flatMap fun n => [("public",n),("public","_" ++ n)]
  TableNamespace.wellFormed s && TableNamespace.compatible s cat &&
    s.creationSchema == "public" && s.namespaces == ["public"] && s.searchPath == ["public"] &&
    s.createSchemas == ["public"] && names.contains p.parent &&
    names.all (fun n => n == p.parent || n == p.child) &&
    s.types.length == rowTypes.length && rowTypes.all s.types.contains

def supplied? (r : Routine) (p : Plan) (cat : Catalog) (site : Site) (j : Json) : Option Input := do
  let [t] := cat | none
  let [c] := t.columns | none
  guard (site == p.site && t.schema == some "public" && t.name == p.parent && t.exposeUnqualified &&
    t.keys.isEmpty && DDLContract.userColumn c.name && c.type == ⟨.int,[]⟩ &&
    c.nullable == some true && c.defaultValue.isNone && p.first.all (· == c.name))
  let raw ← (j.getObjVal? "triggerBinding").toOption
  let b ← binding? r site raw
  let s ← (j.getObjValAs? Namespace "tableNamespace").toOption
  let base := Json.mkObj [("tables",← (j.getObjVal? "tables").toOption),
    ("triggerInvocation",← (j.getObjVal? "triggerInvocation").toOption)]
  let bound := (base.setObjVal! "triggerBinding" raw).setObjVal! "triggerDepth" (toJson 1)
  guard (TriggerSite.tableInput cat base site && closed p s cat &&
    j == ((bound.setObjVal! "tableNamespace" (toJson s)).setObjVal! "triggerPartition" (parent b c.name)))
  return ⟨b,s⟩

inductive Stop where
  | createPartition | duplicate | attach
  deriving BEq, DecidableEq

def Stop.ordinal : Stop → Nat
  | .attach => 2
  | _ => 1

def Stop.code : Stop → String
  | .duplicate => "42P07"
  | _ => "55006"

def Stop.command : Stop → String
  | .createPartition => "CREATE TABLE PARTITION OF"
  | .duplicate => "CREATE TABLE"
  | .attach => "ALTER TABLE ATTACH PARTITION"

open DDLContract.SchemaCreate

/-- A blocker is applicable only to the held partition parent. An ordinary
heap creation has independent schema evidence, even on the failing path. -/
inductive First (cat : Catalog) (s : Namespace) (p : Plan) : Stop → Type where
  | direct (single : p.first = none) : First cat s p .createPartition
  | conflict (heap : p.first = some col) (occupied : applyCreate cat s (p.heap col) = .error .duplicate) :
      First cat s p .duplicate
  | delayed (heap : p.first = some col)
      (made : DDLContract.SchemaCreate.Certificate .basicV37 cat [] s (p.heap col)) : First cat s p .attach

theorem First.deterministic (a : First cat s p first) (b : First cat s p second) : first = second := by
  cases a <;> cases b <;> try rfl
  all_goals simp_all
  all_goals subst_vars
  all_goals exact (no_certificate_of_error (p := .basicV37) (ps := []) (by assumption) ⟨by assumption⟩).elim

structure Entry (r : Routine) (cat : Catalog) (site : Site) (doc : Json) where
  program : Open r
  context : Context
  input : Input
  stop : Stop
  bound : RoutineContract.triggerContext? r cat site = some context
  supplied : supplied? r program.plan cat site doc = some input
  active : context.activeTable = some ("public",program.plan.parent)
  reached : First cat input.names program.plan stop

def check? (w : Open r) (cat : Catalog) (site : Site) (doc : Json) :
    Option (Entry r cat site doc) := do
  let _ ← (checkEnvironment .basicV37 cat (RoutineContract.parameters r)).toOption
  match bound : RoutineContract.triggerContext? r cat site, supplied : supplied? r w.plan cat site doc with
  | some ctx,some v =>
    if held : ctx.activeTable = some ("public",w.plan.parent) then
      match first : w.plan.first with
      | none => return ⟨w,ctx,v,.createPartition,bound,supplied,held,.direct first⟩
      | some col =>
        match step : applyCreate cat v.names (w.plan.heap col) with
        | .error .duplicate => return ⟨w,ctx,v,.duplicate,bound,supplied,held,.conflict first step⟩
        | .ok _ =>
          let made ← (DDLContract.SchemaCreate.check .basicV37 cat [] v.names (w.plan.heap col) 1024).toOption
          return ⟨w,ctx,v,.attach,bound,supplied,held,.delayed first made⟩
        | _ => none
    none
  | _,_ => none

def conditions := [
  "PostgreSQL 16.15 holds the supplied public list partition parent open throughout this BEFORE INSERT statement firing, including zero-row INSERT. The trigger is enabled and installed with the supplied binding.",
  "The public namespace lists all relation and type names. Its single int4 partition key, stock operator class, ordinary row types, permissions and effective search path match the supplied catalog. No concurrent DDL, extra triggers, hooks or external failures intervene."]

def Open.report (w : Open r) := Json.mkObj [
  ("kind","partition-block"),("stage","trigger-firing"),("parent",toJson w.plan.parent),
  ("child",toJson w.plan.child),("bound",toJson w.plan.bound),("commands",toJson w.commands),
  ("conditions",toJson conditions),
  ("obligations",toJson ["Supply a matching BEFORE INSERT statement trigger on a public list partitioned table.",
    "Close the target schema inventory and provide the active parent descriptor."])]

def Entry.issue (e : Entry r cat site doc) : Diagnostic :=
  ⟨"postgresql." ++ e.stop.code, if e.stop == .duplicate then "The requested child relation already exists"
    else "The current statement still uses the partition parent"⟩

def Entry.report (e : Entry r cat site doc) := Json.mkObj [
  ("stage","trigger-firing"),("parent",toJson e.program.plan.parent),
  ("child",toJson e.program.plan.child),("bound",toJson e.program.plan.bound),
  ("triggerOid",toJson e.input.binding.triggerOid),("failedCommand",toJson e.stop.command),
  ("position",toJson e.stop.ordinal),("sqlstate",toJson e.stop.code)]

end SQLean.PLpgSQL.PartitionBlock
