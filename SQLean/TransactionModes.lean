import SQLean.TransactionReport
import SQLean.SystemConfigContract.Spec

/-! SET TRANSACTION changes the running transaction. The ordered guards are
those of BEGIN, with no new block left open after an autocommit SET. -/
namespace SQLean.TransactionContract.Modes
open Advanced
open Lean (Json toJson)

def profileName := "sqlean-pg16-running-modes-v0.1"

def conditions := [
  "PostgreSQL 16.15 primary, stock transaction settings and hooks, ordinary client command with the supplied effective block, snapshot and savepoint state.",
  "An idle command runs alone in autocommit. A successful change to the running modes expires at the transaction boundary. Errors carry no successor."]

/-- The first failing position has a checked, ordered prefix. -/
inductive Refused : Block → List TransactionMode → Nat → Prop where
  | here (impossible : ∀ next, ¬ ModeStep b m next) : Refused b (m :: rest) 0
  | later (step : ModeStep b m next) (failure : Refused next rest i) :
      Refused b (m :: rest) (i+1)

theorem unique_step (p : ModeStep b m x) (q : ModeStep b m y) : x = y := by
  cases p <;> cases q <;> rfl

theorem Refused.excludes (r : Refused b ms i) : ∀ out, ¬ ApplyModes b ms out := by
  induction r with
  | here h => intro out ok; cases ok with | cons step _ => exact h _ step
  | later step _ ih =>
    intro out ok
    cases ok with
    | cons first rest =>
      cases unique_step step first
      exact ih _ rest

theorem Refused.bound (r : Refused b ms i) : i < ms.length := by
  induction r with
  | here => simp
  | later _ _ ih => simpa using ih

theorem Refused.unique (p : Refused b ms i) (q : Refused b ms j) : i = j := by
  induction p generalizing j with
  | here h =>
    cases q with
    | here => rfl
    | later step _ => exact False.elim (h _ step)
  | later step _ ih =>
    cases q with
    | here h => exact False.elim (h _ step)
    | later first rest =>
      cases unique_step step first
      exact congrArg Nat.succ (ih rest)

inductive Evaluation (b : Block) (ms : List TransactionMode) where
  | done (out : Block) (steps : ApplyModes b ms out)
  | stop (index : Nat) (reason : Refused b ms index)

private def prepend (p : ModeStep b m next) : Evaluation next ms → Evaluation b (m :: ms)
  | .done out tail => .done out (.cons p tail)
  | .stop i bad => .stop (i+1) (.later p bad)

def evaluate (b : Block) : (ms : List TransactionMode) → Evaluation b ms
  | [] => .done b .nil
  | .isolation k :: tail =>
    if h : b.current.isolation = k ∨ BeforeQuery b then prepend (.isolation h) (evaluate _ tail)
    else .stop 0 (.here (by intro n step; cases step; contradiction))
  | .readOnly w :: tail =>
    if h : w = true ∨ b.current.readOnly = false ∨ BeforeQuery b then prepend (.readOnly h) (evaluate _ tail)
    else .stop 0 (.here (by intro n step; cases step; contradiction))
  | .deferrable w :: tail =>
    if h : BeforeQuery b then prepend (.deferrable h) (evaluate _ tail)
    else .stop 0 (.here (by intro n step; cases step; contradiction))

theorem preserves (p : ApplyModes b ms n) :
    n.snapshotTaken = b.snapshotTaken ∧ n.savepoints = b.savepoints := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons step _ ih => cases step <;> exact ih

theorem unique_result (p : ApplyModes b ms n) (q : ApplyModes b ms n') : n = n' := by
  induction p generalizing n' with
  | nil => cases q; rfl
  | cons first _ ih =>
    cases q with
    | cons second rest =>
      cases unique_step first second
      exact ih rest

def initial (env : Environment) : Block :=
  match env.state with
  | .idle => {current := env.defaults}
  | .active b | .failed b => b

def finish (env : Environment) (out : Block) : State :=
  match env.state with
  | .idle => .idle
  | _ => .active out

inductive Key where
  | isolation | readOnly | deferrable
  deriving Repr, DecidableEq

def key? (s : String) : Option Key := do
  guard (s.toList.all (·.toNat < 128))
  match s.toLower with
  | "transaction_isolation" => some .isolation
  | "transaction_read_only" => some .readOnly
  | "transaction_deferrable" => some .deferrable
  | _ => none

inductive Request where
  | modes (items : List TransactionMode)
  | setting (key : Key) (input : GucAssignment)
  deriving Repr, DecidableEq

def read? : GucCommand → Option Request
  | .special _ (.transaction false (m :: ms)) => some (.modes (m :: ms))
  | .set _ n v => do return .setting (← key? n) ((v.map fun s => GucAssignment.values [.text s]).getD .defaultValue)
  | .assign _ [n] arg => do return .setting (← key? n) arg
  | .reset n => do return .setting (← key? n) .defaultValue
  | _ => none

def Key.current (c : Characteristics) : Key → TransactionMode
  | .isolation => .isolation c.isolation
  | .readOnly => .readOnly c.readOnly
  | .deferrable => .deferrable c.deferrable

def Key.literal? (key : Key) (s : String) : Option TransactionMode := do
  guard (s.toList.all (·.toNat < 128))
  match key with
  | .isolation =>
    match s.toLower with
    | "read committed" => return .isolation .readCommitted
    | "read uncommitted" => return .isolation .readUncommitted
    | "repeatable read" => return .isolation .repeatableRead
    | "serializable" => return .isolation .serializable
    | _ => none
  | k =>
    let v ← if GucContract.accepts s true then some true
            else if GucContract.accepts s false then some false else none
    return if k == .readOnly then .readOnly v else .deferrable v

def Request.resolve (c : Characteristics) : Request → Except String (List TransactionMode)
  | .modes ms => .ok ms
  | .setting _ .defaultValue => .error "0A000"
  | .setting k .fromCurrent => .ok [k.current c]
  | .setting k (.values [value]) =>
    match k.literal? (SystemConfigContract.spelling value) with
    | some m => .ok [m]
    | none => .error "22023"
  | .setting _ (.values _) => .error "22023"

def live (env : Environment) : Bool :=
  match env.state with | .failed _ => false | _ => true

structure Success (env : Environment) (req : Request) (after : State) : Prop where
  ready : live env = true
  run : ∃ ms n, req.resolve (initial env).current = .ok ms ∧
    ApplyModes (initial env) ms n ∧ after = finish env n

inductive Decision (env : Environment) (req : Request) where
  | ok (ms : List TransactionMode) (out : Block) (ready : live env = true)
      (parsed : req.resolve (initial env).current = .ok ms) (steps : ApplyModes (initial env) ms out)
  | failed (aborted : live env = false)
  | invalid (code : String) (ready : live env = true) (bad : req.resolve (initial env).current = .error code)
  | forbidden (ms : List TransactionMode) (ready : live env = true)
      (parsed : req.resolve (initial env).current = .ok ms) (index : Nat) (blocked : Refused (initial env) ms index)

def check (env : Environment) (req : Request) : Decision env req :=
  if h : live env then
    match p : req.resolve (initial env).current with
    | .error code => .invalid code h p
    | .ok ms =>
      match evaluate (initial env) ms with
      | .done out steps => .ok ms out h p steps
      | .stop i bad => .forbidden ms h p i bad
  else .failed (by simpa using h)

def Decision.result : Decision env req → Except String State
  | .ok _ n .. => .ok (finish env n)
  | .failed .. => .error "25P02"
  | .invalid code .. => .error code
  | .forbidden .. => .error "25001"

theorem Decision.iff_success (r : Decision env req) :
    r.result = .ok after ↔ Success env req after := by
  cases r with
  | ok ms n ready parsed steps =>
    constructor
    · intro eq
      exact ⟨ready,ms,n,parsed,steps,(Except.ok.inj eq).symm⟩
    · rintro ⟨_,ms',n',p',s',rfl⟩
      cases Except.ok.inj (parsed.symm.trans p')
      cases unique_result steps s'
      rfl
  | failed h =>
    exact iff_of_false (by intro e; cases e) (fun a => by rw [a.ready] at h; contradiction)
  | invalid code _ h =>
    refine iff_of_false (by intro e; cases e) ?_
    rintro ⟨_,_,_,p,_,_⟩
    rw [h] at p; contradiction
  | forbidden _ _ h _ blocked =>
    refine iff_of_false (by intro e; cases e) ?_
    rintro ⟨_,_,_,p,steps,_⟩
    cases Except.ok.inj (h.symm.trans p)
    exact blocked.excludes _ steps

/-- Before the first snapshot and outside subtransactions, any sequence
of already decoded modes can be applied, including repeated settings. -/
theorem before_query (fresh : BeforeQuery b) (ms : List TransactionMode) :
    ∃ out, ApplyModes b ms out := by
  induction ms generalizing b with
  | nil => exact ⟨_,.nil⟩
  | cons m rest ih =>
    have next : ∃ n, ModeStep b m n ∧ BeforeQuery n := by
      cases m with
      | isolation => exact ⟨_,.isolation (.inr fresh),fresh⟩
      | readOnly => exact ⟨_,.readOnly (.inr (.inr fresh)),fresh⟩
      | deferrable => exact ⟨_,.deferrable fresh,fresh⟩
    obtain ⟨mid,p,h⟩ := next
    obtain ⟨out,t⟩ := ih h
    exact ⟨out,.cons p t⟩

def Valid (env : Environment) (cmd : GucCommand) (after : State) : Prop :=
  ∃ req, read? cmd = some req ∧ Success env req after

theorem Decision.statement (r : Decision env req) (bound : read? cmd = some req) :
    r.result = .ok after ↔ Valid env cmd after := by
  rw [r.iff_success]
  constructor
  · exact fun proof => ⟨req,bound,proof⟩
  · rintro ⟨q,eq,h⟩
    cases Option.some.inj (bound.symm.trans eq)
    exact h

theorem Decision.excludes (r : Decision env req) (bound : read? cmd = some req)
    (failed : r.result = .error code) : ¬ ∃ out, Valid env cmd out := by
  rintro ⟨out,h⟩
  have ok := (r.statement bound).mpr h
  rw [failed] at ok
  contradiction

theorem idle (defaults : Characteristics) (m : TransactionMode) (ms : List TransactionMode) :
    Valid ⟨defaults,.idle⟩ (.special sc (.transaction false (m :: ms))) .idle := by
  obtain ⟨n,p⟩ := before_query (b := {current := defaults}) ⟨rfl,rfl⟩ (m :: ms)
  exact ⟨.modes (m :: ms),rfl,rfl,m :: ms,n,rfl,p,rfl⟩

def Decision.fields (r : Decision env req) : List (String × Json) :=
  let common := [("inputTransactionState",env.toJson)]
  match r with
  | .ok ms n .. => common ++ [("outputTransactionState",({env with state := finish env n} : Environment).toJson),
        ("transactionModes", toJson (ms.map TransactionMode.sql)),("commandTag", toJson "SET")]
  | .forbidden ms _ _ i _ =>
    common ++ [("transactionModes",toJson (ms.map TransactionMode.sql)),("failedModeIndex",toJson i)]
  | _ => common

end SQLean.TransactionContract.Modes
