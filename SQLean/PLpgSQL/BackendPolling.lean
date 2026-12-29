import SQLean.PLpgSQL.InvocationFlow

/-! A WHILE condition counts matching pg_stat_activity rows, clearing
the snapshot once per positive observation. A NULL or nonpositive pid
cannot match. For positive pids require all counts through the first zero. -/
namespace SQLean.PLpgSQL.BackendPolling
open Advanced SelectContract
open Lean (Json toJson)

def body : PLProgram :=
  let q : Advanced.Query := {body := .select {
    items := [.expression .countAll],source := some (.table "pg_stat_activity"),
    whereClause := some (.binary .eq (.column none "pid" none) (.parameter (.numbered 1)))}}
  .loopStmt none (some (.binary .gt (.scalarQuery q) (.literal (.int 0))))
    (.perform (.call ["pg_stat_clear_snapshot"] []) .done) .done

def header (r : Routine) : Bool :=
  RoutineContract.headerSupported r && r.schema.all (· == "public") && r.properties.isEmpty &&
    r.defaults.isEmpty && r.arguments == [⟨none,⟨.int,[]⟩,.input⟩] && r.result == .voidFunction

structure Open (r : Routine) : Type where
  signature : header r = true
  exactBody : (r.body == .plpgsql body) = true

def certify (r : Routine) : Option (Open r) := do
  if h : header r then
    if block : (r.body == .plpgsql body) = true then return ⟨h,block⟩
  none

inductive Stops : List Nat → Nat → Prop where
  | done : Stops [0] 0
  | clear (tail : Stops xs n) : Stops (1::xs) (n+1)

def count? : (xs : List Nat) → Option {n // Stops xs n}
  | [0] => some ⟨0,.done⟩
  | 1::xs => do
    let n ← count? xs
    return ⟨n.val+1,.clear n.property⟩
  | _ => none

theorem observed (h : Stops xs n) : xs = List.replicate n 1 ++ [0] := by
  induction h with
  | done => rfl
  | clear _ ih => simp [ih,List.replicate_succ]

def decode? (j : Json) : Option (Option Int × List Nat) := do
  let [v] ← (j.getObjValAs? (List Json) "routineInvocationArguments").toOption | none
  let .int pid ← InvocationFlow.decodeValue ⟨.int,[]⟩ v | none
  let base := Json.mkObj [("tables",.arr #[]),("routineInvocationArguments",.arr #[v])]
  if pid.any (· > 0) then
    let counts ← (j.getObjValAs? (List Nat) "plpgsqlBackendCounts").toOption
    guard (counts.length ≤ 1024 && j == base.setObjVal! "plpgsqlBackendCounts" (toJson counts))
    return (pid,counts)
  guard (j == base)
  return (pid,[0])

structure Entry (r : Routine) (j : Json) where
  program : Open r
  pid : Option Int
  counts : List Nat
  supplied : decode? j = some (pid,counts)
  clears : Nat
  stops : Stops counts clears

def check? (w : Open r) (j : Json) : Option (Entry r j) := do
  match h : decode? j with
  | none => none
  | some (pid,xs) =>
    let n ← count? xs
    return ⟨w,pid,xs,h,n.val,n.property⟩

def conditions := [
  "Stock PostgreSQL 16.15 pg_stat_activity and pg_stat_clear_snapshot(), positive unique process identifiers, ordinary permissions and no hooks or cancellation.",
  "For positive pids the supplied observations hold on successive evaluations of the count query, including the final zero."]

def Open.report (_ : Open r) := Json.mkObj [
  ("kind","backend-polling"),("stage","function-invocation"),("conditions",toJson conditions),
  ("obligations",toJson ["Supply the integer argument. Positive pids also require plpgsqlBackendCounts through termination."])]

def Entry.report (e : Entry r j) := Json.mkObj [
  ("pid",toJson e.pid),("snapshotClears",toJson e.clears),("queries",toJson e.counts.length)]

end SQLean.PLpgSQL.BackendPolling
