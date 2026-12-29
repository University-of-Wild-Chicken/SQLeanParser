import SQLean.PLpgSQL.CommandArguments
import SQLean.PLpgSQL.DynamicStatement
import SQLean.InitialCatalog.Relations

/-! Dynamic CREATE TABLE AS over pg_partition_tree and its companion
RETURN QUERY. The source is resolved as a regclass during analysis, before
a CTAS destination collision. A partition leaf is a valid tree of size one.
A nonpartitioned standalone object yields no rows. The later comparison
is a name join, so a replacement with a new OID can still match. -/
namespace SQLean.PLpgSQL.PartitionTree
open Advanced SelectContract
open Lean (Json FromJson ToJson toJson)

inductive Mode where
  | capture | compare
  deriving DecidableEq, BEq

def Mode.arity : Mode → Nat
  | .capture => 2
  | .compare => 1

def Mode.label : Mode → String
  | .capture => "capture"
  | .compare => "compare"

def Mode.result : Mode → RoutineResult
  | .capture => .voidFunction
  | .compare => .table [("relname",⟨.name,[]⟩),("relkind",⟨.named none "char",[]⟩),("state",⟨.text,[]⟩)]

def names := ["oid","relname","relfilenode","relkind","reltoastrelid"]
def layout := names.zip ["oid","name","oid","\"char\"","oid"]

def capture (target root : Name) : Advanced.Statement :=
  let call := Advanced.Expr.call ["pg_partition_tree"] [.literal (.text (CommandArguments.identifier root))]
  let ids : Advanced.Query := {body := .select {
    items := [.expression (.column none "relid" none)],
    source := some (.rangeFunction call none [] false false)}}
  .materialization (.create false false none target [] {body := .select {
    items := names.map fun n => .expression (.column none n none),
    source := some (.table "pg_class"), whereClause := some (.inQuery (.column none "oid" none) ids)}} true)

def unchanged := "relfilenode is unchanged"
def changed := "relfilenode has changed"

def comparison (target : Name) : Advanced.Statement :=
  let col (a n : Name) := Advanced.Expr.column (some a) n none
  let eq (a b n : Name) := Advanced.Expr.binary .eq (col a n) (col b n)
  let test := Advanced.Expr.caseExpr none [(eq "a" "b" "relfilenode",.literal (.text unchanged))]
    (some (.literal (.text changed)))
  .query {body := .select {
    items := [.expression (col "b" "relname"), .expression (col "b" "relkind"), .expression test],
    source := some (.join .inner (.table target (some "b")) (.table "pg_class" (some "a"))
      (.on (eq "b" "a" "relname")))}, orderBy := [{expr := .literal (.int 1)}]}

def safe (s : Name) : Bool :=
  RuntimeSQL.simpleIdentifier s && !s.startsWith "pg_" && !s.startsWith "_" &&
    s.utf8ByteSize ≤ 62 && !InitialCatalog.relationNames.contains s

structure Program where
  mode : Mode
  format : String

def read? (r : Routine) : Option Program := do
  guard (RoutineContract.headerSupported r && r.schema.all (· == "public") && r.defaults.isEmpty && r.properties.isEmpty)
  let .plpgsql (.executeSQL (.runtime (.call ["format"] (.literal (.text fmt) :: args))) [] dest .done) :=
    r.body | none
  let m ← match dest with
    | .discard => pure Mode.capture
    | .returnRows => pure Mode.compare
    | _ => none
  let inputs ← r.arguments.mapM fun a => do
    let some n := a.name | none
    guard (a.mode == .input && a.type == ⟨.text,[]⟩ && RuntimeSQL.simpleIdentifier n &&
      !["found","sqlerrm","sqlstate"].contains n)
    return Advanced.Expr.column none n none
  guard (inputs == args && inputs.length == m.arity && r.result == m.result &&
    fmt.utf8ByteSize ≤ 4096 && !fmt.contains (Char.ofNat 0) && (fmt.splitOn "%I").length == 1+m.arity &&
    (fmt.replace "%I" "").contains '%' == false)
  return ⟨m,fmt⟩

def render (p : Program) (args : List (Option String)) :=
  (CommandArguments.render args.toArray 0 .ordinary 4096 p.format.toList).map (·.map String.ofList)

def shape (m : Mode) (args : List (Option Name)) (cmd : String) : Bool :=
  match m,args with
  | .capture,[some t,some s] => DynamicStatement.parse? cmd == some (capture t s)
  | .compare,[some t] => DynamicStatement.parse? cmd == some (comparison t)
  | _,_ => false

/-- The open judgment establishes an instance of the exact SQL shape.
Every call rechecks the *actual* expansion before using the decision rule. -/
def sample (p : Program) : Bool := Id.run do
  let args := [some "sqlean_log",some "sqlean_source"].take p.mode.arity
  let some (.ok sql) := render p args | return false
  return shape p.mode args sql

structure Open (r : Routine) where
  program : Program
  body : read? r = some program
  shapeChecked : sample program = true

def certify (r : Routine) : Option (Open r) := do
  match h : read? r with
  | none => none
  | some p =>
    if valid : sample p = true then return ⟨p,h,valid⟩
    none

structure Row where
  oid : Nat
  relname : Name
  relfilenode : Nat
  relkind : String
  reltoastrelid : Nat
  deriving FromJson, ToJson, DecidableEq, BEq

def Row.valid (r : Row) : Bool :=
  safe r.relname && r.oid > 0 && r.oid < 4294967296 && r.relfilenode < 4294967296 &&
    r.reltoastrelid < 4294967296 && ["p","I","r","i"].contains r.relkind &&
    ((r.relfilenode == 0) == ["I","p"].contains r.relkind) &&
    (r.relkind == "r" || r.reltoastrelid == 0)

def unique (rows : List Row) : Bool :=
  rows.all Row.valid && (rows.map Row.oid).Nodup && (rows.map Row.relname).Nodup

structure Node where
  row : Row
  parentOid : Nat
  deriving FromJson, ToJson

structure Log where
  name : Name
  columns : List (Name × String)
  rows : List Row
  deriving FromJson, ToJson

structure State where
  nodes : List Node
  log : Option Log
  complete : Bool
  searchPath : List Name
  superuser : Bool
  deriving FromJson, ToJson

def lookup (nodes : List Node) (name : Name) := nodes.find? (·.row.relname == name)

/-- Require parent-before-child ordering, one parent per partition, and
separate table and index hierarchies. Zero represents an absent parent. -/
def ordered : List Node → List Node → Bool
  | _,[] => true
  | prior,n::ns =>
    let kind := if ["p","r"].contains n.row.relkind then "p" else "I"
    (n.parentOid == 0 || prior.any (fun q => q.row.oid == n.parentOid && q.row.relkind == kind)) &&
      ordered (n::prior) ns

def valid (s : State) : Bool :=
  s.complete && s.superuser && s.searchPath == ["pg_catalog","public"] &&
  s.nodes.length ≤ 256 && unique (s.nodes.map Node.row) && ordered [] s.nodes &&
  s.log.all (fun l => l.columns == layout && l.rows.length ≤ 256 && unique l.rows &&
    (lookup s.nodes l.name).any (fun n => n.row.relkind == "r" && n.parentOid == 0))

/-- Start at the requested root and extend the set of reachable OIDs.
A matching row is emitted exactly once, as with the SQL IN subquery. -/
def collect (seen : List Nat) : List Node → List Row
  | [] => []
  | n::ns =>
    if seen.contains n.row.oid || seen.contains n.parentOid then
      n.row :: collect (n.row.oid::seen) ns
    else collect seen ns

inductive Reach : List Nat → List Node → Row → Prop where
  | here (hit : (seen.contains n.row.oid || seen.contains n.parentOid) = true) :
      Reach seen (n :: ns) n.row
  | descend (hit : (seen.contains n.row.oid || seen.contains n.parentOid) = true)
      (next : Reach (n.row.oid :: seen) ns row) : Reach seen (n :: ns) row
  | skip (miss : (seen.contains n.row.oid || seen.contains n.parentOid) = false)
      (next : Reach seen ns row) : Reach seen (n :: ns) row

theorem collected_iff (seen : List Nat) (nodes : List Node) (row : Row) :
    row ∈ collect seen nodes ↔ Reach seen nodes row := by
  induction nodes generalizing seen with
  | nil => constructor <;> intro h <;> cases h
  | cons n ns ih =>
    unfold collect
    split
    · rename_i hit
      rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | next)
        · exact .here hit
        · exact .descend hit next
      · intro h
        cases h with
        | here => exact .inl rfl
        | descend _ next => exact .inr next
        | skip miss => rw [hit] at miss; contradiction
    · rename_i miss
      rw [ih]
      constructor
      · exact fun h => .skip (by simpa using miss) h
      · intro h
        cases h with
        | here hit | descend hit => contradiction
        | skip _ next => exact next

def tree (nodes : List Node) (n : Node) : List Row :=
  if n.parentOid == 0 && ["r","i"].contains n.row.relkind then [] else collect [n.row.oid] nodes

structure ResultRow where
  relname : Name
  relkind : String
  state : String
  deriving ToJson, DecidableEq, BEq

def compareOne (nodes : List Node) (row : Row) : Option ResultRow := do
  let live ← lookup nodes row.relname
  return ⟨row.relname,row.relkind,if live.row.relfilenode == row.relfilenode then unchanged else changed⟩

def compareRows (nodes : List Node) (rows : List Row) :=
  (rows.filterMap (compareOne nodes)).mergeSort (fun a b => decide (a.relname ≤ b.relname))

theorem comparison_iff (nodes : List Node) (rows : List Row) (out : ResultRow) :
    out ∈ compareRows nodes rows ↔ ∃ row ∈ rows, compareOne nodes row = some out := by
  rw [compareRows, List.mem_mergeSort, List.mem_filterMap]

inductive Outcome where
  | captured (log : Log)
  | compared (rows : List ResultRow)
  | missing (name : Name) | occupied (name : Name) | nullIdentifier

def evaluate (s : State) (m : Mode) (args : List (Option Name)) : Option Outcome := do
  match m,args with
  | .capture,[some target,some source] =>
    let some root := lookup s.nodes source | return .missing source
    if (lookup s.nodes target).isSome then return .occupied target
    return .captured ⟨target,layout,tree s.nodes root⟩
  | .compare,[some target] =>
    if (lookup s.nodes target).isNone then return .missing target
    let l ← s.log
    guard (l.name == target)
    return .compared (compareRows s.nodes l.rows)
  | _,_ => none

def decode? (m : Mode) (j : Json) : Option (State × List (Option Name)) := do
  let s ← (j.getObjValAs? State "plpgsqlPartitionTree").toOption
  let args ← (j.getObjValAs? (List (Option Name)) "routineInvocationArguments").toOption
  guard (valid s && args.length == m.arity && args.all (·.all safe) &&
    j == Json.mkObj [("tables",.arr #[]),("routineInvocationArguments",toJson args),
      ("plpgsqlPartitionTree",toJson s)] &&
    s.log.all (fun l => m == .compare && args == [some l.name]))
  return (s,args)

inductive Reached (p : Program) (s : State) (args : List (Option Name)) : Option String → Outcome → Type where
  | failure (failed : render p args = some (.error .nullIdentifier)) :
      Reached p s args none .nullIdentifier
  | sql (expanded : render p args = some (.ok cmd)) (parsed : shape p.mode args cmd = true)
      (result : evaluate s p.mode args = some out) : Reached p s args (some cmd) out

structure Entry (r : Routine) (j : Json) where
  plan : Open r
  state : State
  args : List (Option Name)
  sql : Option String
  outcome : Outcome
  supplied : decode? plan.program.mode j = some (state,args)
  reached : Reached plan.program state args sql outcome

def check? (w : Open r) (j : Json) : Option (Entry r j) := do
  let p := w.program
  match supplied : decode? p.mode j with
  | some (s,args) =>
    match expansion : render p args with
    | some (.error .nullIdentifier) => return ⟨w,s,args,none,.nullIdentifier,supplied,.failure expansion⟩
    | some (.ok cmd) =>
      if typed : shape p.mode args cmd = true then
        match result : evaluate s p.mode args with
        | some out => return ⟨w,s,args,some cmd,out,supplied,.sql expansion typed result⟩
        | none => none
      else none
    | _ => none
  | none => none

def conditions := [
  "Stock PostgreSQL 16.15 with C collation, current user superuser, implicit pg_catalog before public, standard conforming strings and quote_all_identifiers off. No shadowing, concurrent DDL, triggers, hooks or resource failures.",
  "The parent-ordered nodes are the complete public permanent table and index inventory with ordinary row and array types, no other type conflicts, other schemas with matching names, pending detaches, inheritance or row filtering. The supplied log is complete at read time. Captured rows are unordered."]

def Open.report (w : Open r) := Json.mkObj [
  ("kind","partition-tree"),("stage","invocation"),("operation",toJson w.program.mode.label),
  ("conditions",toJson conditions),("obligations",toJson [
    "Supply the evaluated text arguments and complete partition catalog. Supply the exact snapshot log for an existing comparison input.",
    "Check the actual format expansion and the typed CTAS or name join before evaluating it."])]

def Outcome.issue : Outcome → Option Diagnostic
  | .nullIdentifier => some CommandArguments.Problem.nullIdentifier.issue
  | .occupied n => some ⟨"postgresql.42P07","A relation named " ++ n ++ " already exists"⟩
  | .missing n => some ⟨"postgresql.42P01","Relation " ++ n ++ " does not exist"⟩
  | _ => none

def Entry.report (e : Entry r j) := Json.mkObj ([
  ("stage",toJson "invocation"),("operation",toJson e.plan.program.mode.label),("sql",toJson e.sql)] ++
  match e.outcome with
  | .captured log => [("log",toJson log)]
  | .compared rows => [("rows",toJson rows)]
  | .occupied n | .missing n => [("relation",toJson n)]
  | .nullIdentifier => [])

end SQLean.PLpgSQL.PartitionTree
