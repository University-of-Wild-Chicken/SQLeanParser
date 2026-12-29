import SQLean.PLpgSQL.BackendPolling
import SQLean.InitialCatalog.Creation
import SQLean.PostgresScript.PLDefinition

/-! A DO block polling a PID after reconnect. A cached statistics snapshot
may still contain the backend. Each successful increment precedes exactly
one refresh. The final zero is a premise, never inferred from the PID. -/
namespace SQLean.PLpgSQL.InlinePolling
open Advanced BackendPolling PostgresScript.PLDefinition
open Lean (Json toJson)

def limit : Nat := 2147483647

inductive Result where
  | logged (value : Nat)
  | overflow
  deriving DecidableEq

/-- Number of refreshes completed and the eventual outcome. On overflow
the increment itself fails, so the current refresh and LOG are skipped. -/
inductive Runs : Nat → List Nat → Nat → Result → Prop where
  | done (safe : x ≤ limit) : Runs x [0] 0 (.logged x)
  | clear (safe : x < limit) (rest : Runs (x+1) xs n answer) :
      Runs x (1 :: xs) (n+1) answer
  | overflow : Runs limit (1 :: xs) 0 .overflow

def result (x n : Nat) := if x + n ≤ limit then Result.logged (x+n) else .overflow

theorem run (trace : Stops xs n) (safe : x ≤ limit) :
    Runs x xs (min n (limit - x)) (result x n) := by
  induction trace generalizing x with
  | done => simpa [result,safe] using Runs.done safe
  | @clear xs n _ ih =>
    by_cases h : x = limit
    · subst x
      simp [result,show ¬ limit + (n + 1) ≤ limit by omega]
      exact .overflow
    · have smaller : x < limit := by omega
      rw [show min (n+1) (limit-x) = min n (limit-(x+1)) + 1 by omega,
          show result x (n+1) = result (x+1) n by
            unfold result
            rw [show x+(n+1) = x+1+n by omega]]
      exact .clear smaller (ih smaller)

theorem deterministic (a : Runs x xs i left) (b : Runs x xs j right) : i = j ∧ left = right := by
  induction a generalizing j right with
  | done => cases b; exact ⟨rfl,rfl⟩
  | overflow =>
    cases b with
    | overflow => exact ⟨rfl,rfl⟩
    | clear h _ => exact False.elim (Nat.lt_irrefl _ h)
  | clear h _ ih =>
    cases b with
    | overflow => exact False.elim (Nat.lt_irrefl _ h)
    | clear _ rest =>
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

theorem exact (trace : Stops xs n) (safe : x ≤ limit) :
    Runs x xs i answer ↔ i = min n (limit-x) ∧ answer = result x n := by
  constructor
  · exact fun h => deterministic h (run trace safe)
  · rintro ⟨rfl,rfl⟩
    exact run trace safe

def query (pid : Nat) : Advanced.Query := {body := .select {
    items := [.expression .countAll], source := some (.table "pg_stat_activity"),
    whereClause := some (.binary .eq (.column none "pid" none) (.literal (.int pid)))}}

def loop (counter : Name) (initial pid : Nat) (message : String) : PLProgram :=
  let x := Advanced.Expr.column none counter none
  .declared [.scalar ⟨counter,⟨.int,[]⟩,false,false,some (.literal (.int initial))⟩]
    (.loopStmt none (some (.binary .gt (.scalarQuery (query pid)) (.literal (.int 0))))
      (.assign counter (.binary .add x (.literal (.int 1)))
        (.perform (.call ["pg_stat_clear_snapshot"] []) .done))
      (.raiseMessage .log message [x] .done)) .done

structure Program (p : PLProgram) where
  counter : Name
  initial : Nat
  pid : Nat
  message : String
  distinct : counter ∉ ["found","pid","pg_stat_activity","pg_stat_clear_snapshot","log"]
  safe : initial ≤ limit
  process : 0 < pid ∧ pid ≤ limit
  format : message.toList.filter (· == '%') = ['%']
  shape : (p == loop counter initial pid message) = true

private def requireProof (P : Prop) [Decidable P] : Option (PLift P) :=
  if h : P then some ⟨h⟩ else none

def program? (p : PLProgram) : Option (Program p) := do
  let .declared [.scalar ⟨counter,_,_,_,some (.literal (.int initial))⟩]
    (.loopStmt _ (some (.binary .gt (.scalarQuery q) _)) _ (.raiseMessage .log message ..)) _ := p | none
  let .select sel := q.body | none
  let some (.binary .eq _ (.literal (.int pid))) := sel.whereClause | none
  let ⟨distinct⟩ ← requireProof (counter ∉ ["found","pid","pg_stat_activity","pg_stat_clear_snapshot","log"])
  let ⟨safe⟩ ← requireProof (initial ≤ limit)
  let ⟨process⟩ ← requireProof (0 < pid ∧ pid ≤ limit)
  let ⟨format⟩ ← requireProof (message.toList.filter (· == '%') = ['%'])
  let ⟨shape⟩ ← requireProof ((p == loop counter initial pid message) = true)
  return ⟨counter,initial,pid,message,distinct,safe,process,format,shape⟩

def empty := Json.mkObj [("tables",.arr #[])]

inductive Observation (doc : Json) (p : Program block) where
  | bounded (compact : (doc == empty) = true)
      (all : ∀ xs n, Stops xs n → n ≤ limit - p.initial →
        ∀ i answer, Runs p.initial xs i answer ↔ i = n ∧ answer = .logged (p.initial+n))
  | explicit (xs : List Nat) (n : Nat)
      (supplied : (doc == empty.setObjVal! "plpgsqlBackendCounts" (toJson xs)) = true)
      (size : xs.length ≤ 1024) (trace : Stops xs n)
      (law : ∀ i answer, Runs p.initial xs i answer ↔
          i = min n (limit-p.initial) ∧ answer = result p.initial n)

private def observe? (doc : Json) (p : Program block) : Option (Observation doc p) := do
  if h : (doc == empty) = true then
    return .bounded h (by
      intro xs n trace bound i answer
      have safe := p.safe
      rw [exact trace safe,Nat.min_eq_left bound]
      simp [result,show p.initial + n ≤ limit by omega])
  let xs ← (doc.getObjValAs? (List Nat) "plpgsqlBackendCounts").toOption
  let ⟨supplied⟩ ← requireProof ((doc == empty.setObjVal! "plpgsqlBackendCounts" (toJson xs)) = true)
  let ⟨size⟩ ← requireProof (xs.length ≤ 1024)
  let ⟨n,trace⟩ ← count? xs
  return .explicit xs n supplied size trace (fun _ _ => exact trace p.safe)

structure Certificate (source : String) (block : PLProgram) (doc : Json) where
  outer : Advanced.parse source = .ok (.doBlock block)
  program : Program block
  observed : Observation doc program
  stored : String
  extracted : Advanced.inlinePLSource? source = some stored
  state : LanguageRoutineContract.State
  stock : InitialCatalog.initialRoutineState [] = some state
  access : LanguageRoutineContract.InlineAccess (some state)
  compiled : CompiledBlock stored block (inlineContext (some state))
  compact : CompiledBlock stored block (inlineContext none)

def check? (source : String) (doc : Json) : Option (Σ b : PLProgram, Certificate source b doc) := do
  match parsed : Advanced.parse source with
  | .ok (.doBlock b) =>
    let p ← program? b
    let observation ← observe? doc p
    let ⟨stored,read⟩ ← (Advanced.inlinePLSource? source).attach
    let ⟨s,stock⟩ ← (InitialCatalog.initialRoutineState []).attach
    let ⟨access⟩ ← (LanguageRoutineContract.checkPLAccess (some s)).toOption
    let compiled ← (checkBlock stored b (inlineContext (some s))).toOption
    let compact ← (checkBlock stored b (inlineContext none)).toOption
    return ⟨b,parsed,p,observation,stored,read,s,stock,access,compiled,compact⟩
  | _ => none

def Certificate.issue (c : Certificate source b doc) : Option SelectContract.Diagnostic :=
  match c.observed with
  | .bounded .. => none
  | .explicit _ n .. =>
    if result c.program.initial n = .overflow then
      some ⟨"postgresql.22003","The int4 counter overflows before the next statistics snapshot refresh."⟩
    else none

def Certificate.report (c : Certificate source b doc) : Json :=
  let p := c.program
  let details : List (String × Json) := match c.observed with
    | .bounded .. => []
    | .explicit _ n .. =>
      let logged := match result p.initial n with
        | .logged value => toJson value
        | .overflow => Json.null
      [("clears",toJson (min n (limit-p.initial))),("logged",logged),
       ("sqlstate",if c.issue.isSome then Json.str "22003" else Json.null)]
  Json.mkObj ([("stage",toJson "inline-entry"),("pid",toJson p.pid),("counter",toJson p.counter),
    ("initial",toJson p.initial),("maxClears",toJson (limit-p.initial)),
    ("overflowSqlstate","22003"),("refresh","pg_stat_clear_snapshot")] ++ details)

def Certificate.conditions (c : Certificate source b doc) : List String :=
  ["Use PostgreSQL 16.15 with PL/pgSQL, visible stock pg_stat_activity, unique PIDs, stock pg_stat_clear_snapshot(), integer addition, count and LOG. Assume permission, sufficient resources and no hooks or cancellation.",
   "A cached first count may include a disconnected backend. Each successful increment clears the statistics snapshot. No other changes interfere."] ++
  match c.observed with
  | .bounded .. => ["The first zero count occurs after at most maxClears positive observations. LOG receives the initial counter plus the number of refreshes."]
  | .explicit .. => ["Use the supplied counts in order until the first zero or integer overflow. An overflow skips the current refresh and the LOG."]

end SQLean.PLpgSQL.InlinePolling
