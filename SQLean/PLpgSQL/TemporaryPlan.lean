import SQLean.PLpgSQL.RuntimeSQL
import SQLean.RoutineContract.Checker
import SQLean.InitialCatalog.Relations

/-! Temporary objects at PL/pgSQL entry. A SELECT INTO local converts
SUM(int4) from int8 to int4 before DROP. A separate command sequence
drops a temporary table with CASCADE, recreates it from an integer
series, then reads a freshly bound view. -/
namespace SQLean.PLpgSQL.TemporaryPlan
open Advanced SelectContract
open Lean (Json toJson ToJson FromJson)

structure Sum where
  table : Name
  column : Name
  target : Name
  values : List Nat
  deriving DecidableEq, BEq

structure Series where
  table : Name
  view : Name
  column : Name
  target : Name
  stop : Nat
  deriving DecidableEq, BEq

inductive Plan where
  | sum (s : Sum)
  | series (s : Series)
  deriving DecidableEq, BEq

def Plan.table : Plan → Name
  | .sum s => s.table
  | .series s => s.table

def Plan.label : Plan → String
  | .sum _ => "sum"
  | .series _ => "series"

def reference (name : Name) := Advanced.Expr.column none name none
def variableDecl (name : Name) := PLDeclaration.scalar {name,type := ⟨.int,[]⟩}

def insert (n : Name) (v : Advanced.Expr) (next : PLProgram) :=
  PLProgram.mutation (.insert {table := n,source := .values [[v]]}) none next

def Sum.body (s : Sum) : PLProgram :=
  let t : CreateTable := {
    name := s.table,columns := [{name := s.column,type := ⟨.int,[]⟩}],
    options := {persistence := .temporary}}
  let e := Advanced.Expr.aggregate .sum (reference s.column) false
  let query : Advanced.Query := {body := .select {items := [.expression e], source := some (.table s.table)}}
  let tail := PLProgram.intoRows query false [s.target] (.sqlStatement (.table (.drop s.table false false))
    (.returnValue (reference s.target) .done))
  let rest := s.values.foldr (fun x body => insert s.table (.literal (.int x)) body) tail
  .declared [variableDecl s.target] (.sqlStatement (.table (.create t))
    (insert s.table (.parameter (.numbered 1)) rest)) .done

def star (source : Advanced.From) : Advanced.Query :=
  {body := .select {items := [.all none none],source := some source}}

def Series.body (s : Series) : PLProgram :=
  let src := Advanced.From.rangeFunction
    (.call ["generate_series"] [.literal (.int 1),.literal (.int s.stop)]) (some s.column) [] false false
  let create : QueryInto :=
    ⟨⟨{name := s.table},.temporary,false,[],none,[],false,none,none⟩,false,star src,true,none⟩
  let view : ViewDefinition := ⟨none,s.view,[],star (.table s.table),false,false,.temporary,[],none,none⟩
  let loop := PLProgram.forQuery none [s.target] (star (.table s.view))
    (.raiseMessage .notice "%" [reference s.target] .done) .done
  .declared [variableDecl s.target] (.sqlStatement (.table (.drop s.table true true))
    (.sqlStatement (.queryInto create) (.sqlStatement (.view view) loop))) .done

def Plan.body : Plan → PLProgram
  | .sum s => s.body
  | .series s => s.body

def nameOK (n : Name) : Bool :=
  RuntimeSQL.simpleIdentifier n && !n.startsWith "pg_" && !n.startsWith "_" && n.utf8ByteSize ≤ 62 &&
    !InitialCatalog.relationNames.contains n && !["found","sqlerrm","sqlstate"].contains n

def Plan.wellFormed : Plan → Bool
  | .sum s =>
    [s.table,s.column,s.target].all nameOK && [s.table,s.column,s.target].Nodup &&
      DDLContract.userColumn s.column && !s.values.isEmpty && s.values.length ≤ 32 &&
      s.values.all (· ≤ 2147483647) && s.values.sum ≤ 68719476704
  | .series s =>
    [s.table,s.view,s.column,s.target].all nameOK && [s.table,s.view,s.column,s.target].Nodup &&
      DDLContract.userColumn s.column && s.stop ≤ 256

def literals : Nat → PLProgram → Option (List Nat)
  | _+1,.intoRows .. => some []
  | n+1,.mutation (.insert i) none next => do
    let .values [[.literal (.int value)]] := i.source | none
    return value :: (← literals n next)
  | _,_ => none

def project? (r : Routine) : Option Plan := do
  guard (RoutineContract.headerSupported r && r.properties.isEmpty && r.defaults.isEmpty &&
    r.schema.all (· == "public"))
  let .plpgsql (.declared [.scalar localDecl] block .done) := r.body | none
  match block with
  | .sqlStatement (.table (.create t)) (.mutation _ none tail) =>
    guard (r.arguments == [⟨none,⟨.int,[]⟩,.input⟩] && r.result == .scalar ⟨.int,[]⟩)
    let [c] := t.columns | none
    return .sum ⟨t.name,c.name,localDecl.name,← literals 33 tail⟩
  | .sqlStatement (.table (.drop t true true))
      (.sqlStatement (.queryInto create) (.sqlStatement (.view v) _)) =>
    guard (r.arguments.isEmpty && r.result == .voidFunction)
    let .select sel := create.query.body | none
    let some (.rangeFunction (.call ["generate_series"] [_,.literal (.int stop)]) (some c) [] false false) :=
      sel.source | none
    return .series ⟨t,v.name,c,localDecl.name,stop⟩
  | _ => none

structure Open (r : Routine) where
  plan : Plan
  projected : project? r = some plan
  supported : plan.wellFormed = true
  fullBody : (r.body == .plpgsql plan.body) = true

def certify (r : Routine) : Option (Open r) := do
  match h : project? r with
  | none => none
  | some p =>
    if ok : p.wellFormed = true then
      if same : (r.body == .plpgsql p.body) = true then return ⟨p,h,ok,same⟩
    none

structure Relation where
  name : Name
  kind : String
  source : Option Name
  deriving ToJson, FromJson, DecidableEq, BEq

structure State where
  complete : Bool
  publicEmpty : Bool
  canCreate : Bool
  relations : List Relation
  deriving ToJson, FromJson

def closed (s : State) : Bool :=
  s.complete && s.publicEmpty && s.canCreate && s.relations.length ≤ 64 &&
    (s.relations.map Relation.name).Nodup &&
    s.relations.all (fun r => nameOK r.name &&
      ((r.kind == "r" && r.source.isNone) ||
       (r.kind == "v" && r.source.all (fun n => s.relations.contains ⟨n,"r",none⟩))))

def int4 (x : Int) : Bool := -2147483648 ≤ x && x ≤ 2147483647

structure Input where
  state : State
  value : Option Int

def decode? (plan : Plan) (doc : Json) : Option Input := do
  let state ← (doc.getObjValAs? State "plpgsqlTemporary").toOption
  let args ← (doc.getObjValAs? (List (Option Int)) "routineInvocationArguments").toOption
  guard (closed state && doc == Json.mkObj [("tables",.arr #[]),("routineInvocationArguments",toJson args),
    ("plpgsqlTemporary",toJson state)])
  match plan,args with
  | .sum _,[value] => guard (value.all int4); return ⟨state,value⟩
  | .series _,[] => return ⟨state,none⟩
  | _,_ => none

def Sum.total (s : Sum) (argument : Option Int) := argument.getD 0 + Int.ofNat s.values.sum

/-- The nonempty literal suffix ensures a non-NULL sum even when the
first row is NULL. int8 cannot overflow on any allowed invocation. -/
theorem Sum.fits_int8 (s : Sum) (a : Option Int) (ok : (Plan.sum s).wellFormed = true)
    (range : a.all int4 = true) : -9223372036854775808 ≤ s.total a ∧ s.total a ≤ 9223372036854775807 := by
  have bound : s.values.sum ≤ 68719476704 := by
    simp only [Plan.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.2
  cases a <;> simp [Sum.total, int4] at * <;> omega

def Series.rows (s : Series) := (List.range s.stop).map (· + 1)

def retained (table : Name) (rs : List Relation) :=
  rs.filter (fun r => r.name != table && r.source != some table)

theorem retained_iff (table : Name) (rs : List Relation) (r : Relation) :
    r ∈ retained table rs ↔ r ∈ rs ∧ r.name ≠ table ∧ r.source ≠ some table := by
  simp [retained]

inductive Outcome where
  | sum (total : Int)
  | series (view : Name) (column : Name) (rows : List Nat) (after : List Relation)
  | failure (code command : String)

def evaluate (p : Plan) (i : Input) : Outcome :=
  let rs := i.state.relations
  match p with
  | .sum s =>
    if rs.any (·.name == s.table) then .failure "42P07" "CREATE TEMP TABLE"
    else if int4 (s.total i.value) then .sum (s.total i.value)
    else .failure "22003" "SELECT INTO"
  | .series s =>
    if rs.any (fun r => r.name == s.table && r.kind != "r") then .failure "42809" "DROP TABLE"
    else
      let kept := retained s.table rs
      if kept.any (·.name == s.view) then .failure "42P07" "CREATE TEMP VIEW"
      else .series s.view s.column s.rows (kept ++ [⟨s.table,"r",none⟩,⟨s.view,"v",some s.table⟩])

theorem sum_returns_iff (s : Sum) (i : Input) (x : Int) :
    evaluate (.sum s) i = .sum x ↔
    i.state.relations.any (·.name == s.table) = false ∧ int4 (s.total i.value) = true ∧ s.total i.value = x := by
  cases h : i.state.relations.any (·.name == s.table) <;>
    cases inside : int4 (s.total i.value) <;> simp only [evaluate,h,inside] <;> simp

structure Entry (r : Routine) (j : Json) where
  program : Open r
  input : Input
  supplied : decode? program.plan j = some input

def check? (w : Open r) (j : Json) : Option (Entry r j) :=
  match h : decode? w.plan j with
  | none => none
  | some i => some ⟨w,i,h⟩

def Entry.outcome (e : Entry r j) := evaluate e.program.plan e.input

def conditions := [
  "PostgreSQL 16.15, stock integer operations and functions, default conflict handling and a writable session with TEMP privilege. The effective path has only the session's temporary schema, pg_catalog and public.",
  "The supplied inventory closes all temporary names and dependencies. Public has no relations. Objects are ordinary owned tables and simple views with the stated source, no extra type conflicts, active scans, event triggers or intervening DDL. Series rows and notices are bags."]

def Open.report (w : Open r) := Json.mkObj [
  ("kind","temporary-plan"),("stage","invocation"),("operation",toJson w.plan.label),
  ("table",toJson w.plan.table),("conditions",toJson conditions),
  ("obligations",toJson ["Supply the evaluated argument list and the complete temporary namespace, including view dependencies."])]

def Outcome.issue : Outcome → Option Diagnostic
  | .failure code command => some ⟨"postgresql." ++ code,command ++ " fails before the routine completes"⟩
  | _ => none

def Entry.report (e : Entry r j) := Json.mkObj ([
  ("stage",toJson "invocation"),("operation",toJson e.program.plan.label),
  ("table",toJson e.program.plan.table)] ++
  match e.outcome with
  | .sum n => [("result",toJson n),("relations",toJson e.input.state.relations)]
  | .series view col rows rs => [("view",toJson view),("column",toJson col),("rows",toJson rows),
      ("noticeValues",toJson (rows.map toString)),("relations",toJson rs)]
  | .failure code command => [("sqlstate",toJson code),("failedCommand",toJson command)])

end SQLean.PLpgSQL.TemporaryPlan
