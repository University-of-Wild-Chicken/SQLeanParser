import SQLean.RoutineContract.SessionExecution
import SQLean.SessionGucContract.Stock

/-! SQL routines whose utility statements have a stock setting transition.
The typed plan checks the return requirement before execution. A projection
retains each read and each symbolic SET/RESET action up to the first
refusal. No display value, reset value or entry snapshot is fabricated. -/
namespace SQLean.RoutineContract.SQLSessionProjection
open Advanced SelectContract SessionGucContract
open Lean (Json toJson)

inductive Trace : List GucCommand → Type where
  | done : Trace []
  | read (key : SessionExecution.key n = true) (one : n.toLower ≠ "all")
      (next : Trace cs) : Trace (.show n :: cs)
  | write (w : Stock.Checked cmd) (ok : w.action.issue = none)
      (next : Trace cs) : Trace (cmd :: cs)
  | refuse (w : Stock.Checked cmd) (code : String)
      (bad : w.action = .refuse code) : Trace (cmd :: cs)

def trace? : (cs : List GucCommand) → Option (Trace cs)
  | [] => some .done
  | .show n :: rest => do
    if key : SessionExecution.key n = true then
      if single : n.toLower ≠ "all" then return .read key single (← trace? rest)
    none
  | cmd :: rest => do
    let w ← Stock.inspect? cmd
    if ok : w.action.issue = none then return .write w ok (← trace? rest)
    match bad : w.action with
    | .refuse code => return .refuse w code bad
    | _ => none

def Trace.issue : Trace cs → Option String
  | .done => none
  | .read _ _ next | .write _ _ next => next.issue
  | .refuse _ code _ => some ("postgresql." ++ code)

def Trace.count : Trace cs → Nat
  | .done | .refuse .. => 0
  | .read _ _ next | .write _ _ next => next.count + 1

theorem Trace.complete (t : Trace cs) (ok : t.issue = none) :
    t.count = cs.length := by
  induction t with
  | done => rfl
  | refuse => contradiction
  | read _ _ _ ih | write _ _ _ ih => exact congrArg Nat.succ (ih ok)

/-- Require only the stock entries that are reached. Each continuation
uses exactly its predecessor's output state. -/
def Trace.Completion : Trace cs → State → Prop
  | .done, _ => True
  | .read (n := n) _ _ next, s => Nonempty (Stock.Readable s n) ∧ next.Completion s
  | .write (cmd := cmd) w _ next, s =>
      Nonempty (Stock.Completion s w.assignment) ∧
      ∀ c : SessionGucContract.Certificate s cmd, next.Completion c.output.state
  | .refuse w _ _, s => Nonempty (Stock.Completion s w.assignment)

def diagnostic (code : String) : Diagnostic :=
  ⟨"postgresql." ++ code,"PostgreSQL session setting precondition failed"⟩

private theorem failed (w : Stock.Checked cmd) (bad : w.action = .refuse code)
    (c : Stock.Completion s w.assignment) :
    SessionGucContract.check s cmd 1024 .supplied = .error (.invalid (diagnostic code)) := by
  have err : transition s cmd = .error (.sql code) := by
    rw [w.transfer c,bad]; rfl
  simp [SessionGucContract.check,c.valid]
  split <;> rename_i h <;> rw [err] at h <;> cases h
  rfl

def failure : Except Diagnostic State → Option String
  | .ok _ => none
  | .error diag => some diag.code

/-- The symbolic decision agrees with a concrete execution through the
first failure, including the number of statements completed before it. -/
theorem Trace.transfer (t : Trace cs) (h : t.Completion s) :
    ∃ outputs result, SessionExecution.Run .supplied s cs outputs result ∧
      outputs.length = t.count ∧ failure result = t.issue := by
  induction t generalizing s with
  | done => exact ⟨[],.ok s,.done,rfl,rfl⟩
  | read _ single _ ih =>
    obtain ⟨⟨c⟩,rest⟩ := h
    obtain ⟨os,z,run,size,issue⟩ := ih rest
    exact ⟨_,z,.step (c.certificate single) run,congrArg Nat.succ size,issue⟩
  | write w ok _ ih =>
    obtain ⟨⟨c⟩,rest⟩ := h
    obtain ⟨step⟩ := w.accepts c ok
    obtain ⟨os,z,run,size,issue⟩ := ih (rest step)
    exact ⟨_,z,.step step run,congrArg Nat.succ size,issue⟩
  | refuse w code bad =>
    obtain ⟨c⟩ := h
    exact ⟨[],.error (diagnostic code),.failure (failed w bad c),rfl,rfl⟩

private def primitive (t : DataType) : Bool :=
  (routineType t).any (fun x => x matches .int32 | .int64 | .bool | .text)

def eligible (r : Routine) : Bool :=
  !r.replace && r.schema.all (· == "public") && r.arguments.all (fun a => primitive a.type) &&
  match r.result with
  | .procedure | .voidFunction => true
  | .scalar t => primitive t
  | _ => false

/-- No value-dependent result conversion, including a conversion of an
unknown string constant to the requested output type. -/
def exactResult (r : Routine) : Option Advanced.Query → Bool
  | none => true
  | some q => Id.run do
    let .scalar t := r.result | return false
    let some ty := routineType t | return false
    let .select s := q.body | return false
    let [.expression e _] := s.items | return false
    match e with
    | .null => return true
    | .literal (.bool _) | .isNull (.contextValue .currentUser) _ => return ty == .bool
    | .literal (.int n) => return 0 ≤ n && n ≤ 2147483647 && ty == .int32
    | .literal (.text _) => return ty == .text
    | .parameter (.numbered n) =>
      return n > 0 && r.arguments[n-1]?.any (fun a => routineType a.type == some ty)
    | _ => return false

inductive Verdict (r : Routine) where
  | missing (proof : SessionExecution.MissingResult r)
  | invocation (p : SessionExecution.Plan) (shape : SessionExecution.plan? r = some p)
      (safe : exactResult r p.result = true) (checked : SessionExecution.Tail r p.result)
      (trace : Trace p.steps)

structure Certificate (r : Routine) where
  header : eligible r = true
  verdict : Verdict r

def check? (r : Routine) : Option (Certificate r) := do
  if header : eligible r = true then
    if let some missing := SessionExecution.missingResult? r then return ⟨header,.missing missing⟩
    match shape : SessionExecution.plan? r with
    | none => none
    | some p =>
      if safe : exactResult r p.result = true then
        let tail ← SessionExecution.tail? r p.result
        return ⟨header,.invocation p shape safe tail.down (← trace? p.steps)⟩
      none
  else none

def Certificate.issue (c : Certificate r) : Option Diagnostic :=
  match c.verdict with
  | .missing _ => some ⟨"postgresql.42P13","A final utility command cannot supply a scalar SQL function result"⟩
  | .invocation _ _ _ _ t =>
    t.issue.map fun code => ⟨code,"PostgreSQL session setting precondition failed"⟩

private def action (w : Stock.Checked cmd) : Json :=
  let op := if w.assignment.reset then "RESET" else "SET"
  Json.mkObj [("command",toJson op),("key",toJson w.assignment.name.toLower),
    ("local",toJson (w.assignment.scope == .localScope)),("action",w.action.json)]

def Trace.entries : Trace cs → List Json
  | .done => []
  | .read (n := n) _ _ next =>
    Json.mkObj [("command",toJson "SHOW"),("key",toJson n.toLower)] :: next.entries
  | .write w _ next => action w :: next.entries
  | .refuse w _ _ => [action w]

def Certificate.fields (c : Certificate r) : List (String × Json) :=
  ("stage",toJson "sql-body") :: match c.verdict with
  | .missing _ => [("failurePhase",toJson "validation")]
  | .invocation _ _ _ _ t =>
    ("settingPlan",toJson t.entries) :: if t.issue.isSome then
      [("failurePhase",toJson "execution"),("failedStatement",toJson (t.count + 1))] else []

def conditions : List String := [
  "PostgreSQL 16.15 with the built-in SQL validator enabled. Namespace, signature, registration privileges and language checks succeed. The invoker can call the routine with arguments of the declared types.",
  "Each reached setting has its standard readable USERSET entry, bounds and privileges in the same legal active transaction after snapshot acquisition. Stock hooks and 8 kB blocks apply. No concurrent changes or parallel restrictions intervene.",
  "The plan records symbolic actions through the first refusal. SHOW reads the effective value. RESET uses the session reset value. SET LOCAL lasts through the transaction. No session images or rows are asserted."]

end SQLean.RoutineContract.SQLSessionProjection
