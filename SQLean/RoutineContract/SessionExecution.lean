import SQLean.RoutineContract.InitialExecution

/-! Quoted SQL routines can run a series of session commands. PostgreSQL
validates the final statement before the first utility executes. On a
successful call each command uses the previous command's output, including
the distinct transaction-local, post-commit and rollback values. -/
namespace SQLean.RoutineContract.SessionExecution
open Advanced SelectContract
open Lean (Json toJson)

abbrev State := SessionGucContract.State
abbrev Site := SessionGucContract.Site

private def key (n : String) : Bool :=
  ["work_mem","maintenance_work_mem","client_min_messages","search_path","application_name",
   "statement_timeout","lock_timeout","enable_nestloop","enable_hashjoin",
   "extra_float_digits","enable_seqscan","synchronous_commit"].contains n.toLower

private def allowed : GucCommand → Bool
  | .set _ n _ | .reset n => key n
  | .assign _ [n] _ | .readPath false [n] => key n
  | .show n => !n.isEmpty && n.toLower != "all"
  | .readPath true ns => !ns.isEmpty && ns != ["all"]
  | _ => false

private def putativeResult (q : Advanced.Query) : Bool :=
  match q with
  | ⟨.select ⟨[.expression e _],none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    (e matches .literal _ | .null | .parameter (.numbered _) | .isNull (.contextValue .currentUser) _)
  | _ => false

structure Plan where
  steps : List GucCommand
  result : Option Advanced.Query

def split : List RoutineCommand → Option Plan
  | [] => some ⟨[],none⟩
  | [.ordinary (.query q)] => if putativeResult q then some ⟨[],some q⟩ else none
  | .guc c :: rest => do
    guard (allowed c)
    let tail ← split rest
    return ⟨c :: tail.steps,tail.result⟩
  | _ => none

def Plan.commands (p : Plan) : List RoutineCommand :=
  p.steps.map RoutineCommand.guc ++ p.result.toList.map (fun q => .ordinary (.query q))

theorem all_commands (h : split cs = some plan) : plan.commands = cs := by
  induction cs generalizing plan with
  | nil => simp [split] at h; simp [← h,Plan.commands]
  | cons c cs ih =>
    cases c with
    | guc cmd =>
      simp [split,Option.bind_eq_some_iff,guard] at h
      obtain ⟨_,tail,h',rfl⟩ := h
      exact congrArg (List.cons (.guc cmd)) (ih h')
    | ordinary c =>
      cases c <;> cases cs <;> simp [split] at h
      obtain ⟨_,rfl⟩ := h
      rfl
    | _ => simp [split] at h

def plan? (r : Routine) : Option Plan := do
  guard (headerSupported r && r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
    r.arguments.all (fun a => a.mode == .input) &&
    r.properties.all (fun p => p matches .volatility "volatile") &&
    (functionBehavior r).isOk &&
    (r.result matches .procedure | .voidFunction | .scalar _))
  let .quotedCommands cs := r.body | none
  let plan ← split cs
  guard (!plan.steps.isEmpty)
  return plan

inductive Tail (r : Routine) : Option Advanced.Query → Prop where
  | utility (noResult : (r.result == .procedure || r.result == .voidFunction) = true) : Tail r none
  | select (proof : RoutineContract.Certificate .basicV37 [] {r with body := .quoted [.query q]} {}) :
      Tail r (some q)

private def tail? (r : Routine) : (q : Option Advanced.Query) → Option (PLift (Tail r q))
  | none => do
    if h : (r.result == .procedure || r.result == .voidFunction) = true then return ⟨.utility h⟩
    none
  | some q => do
    let body ← (RoutineContract.check .basicV37 [] {r with body := .quoted [.query q]} 1024 {}).toOption
    return ⟨.select body.down⟩

inductive Run (site : Site) : State → List GucCommand → List SessionGucContract.Output →
    Except Diagnostic State → Prop where
  | done : Run site s [] [] (.ok s)
  | step (c : SessionGucContract.Certificate s cmd site)
      (rest : Run site c.output.state tail results result) :
      Run site s (cmd :: tail) (c.output :: results) result
  | failure (e : SessionGucContract.check s cmd 1024 site = .error (.invalid diag)) :
      Run site s (cmd :: tail) [] (.error diag)

structure Trace (site : Site) (s : State) (steps : List GucCommand) where
  outputs : List SessionGucContract.Output
  result : Except Diagnostic State
  valid : Run site s steps outputs result

def run (site : Site) (s : State) : (steps : List GucCommand) → Option (Trace site s steps)
  | [] => some ⟨[],.ok s,.done⟩
  | cmd :: cs => do
    match h : SessionGucContract.check s cmd 1024 site with
    | .ok cert =>
      let rest ← run site cert.output.state cs
      return ⟨cert.output :: rest.outputs,rest.result,.step cert rest.valid⟩
    | .error (.invalid d) => return ⟨[],.error d,.failure h⟩
    | _ => none

theorem Run.complete (h : Run site s cmds outputs (.ok final)) :
    outputs.length = cmds.length := by
  generalize eq : (Except.ok final : Except Diagnostic State) = res at h
  induction h with
  | done => rfl
  | failure => contradiction
  | step _ _ ih => simp [ih eq]

structure Certificate (r : Routine) (site : Site) (s : State) where
  plan : Plan
  shape : plan? r = some plan
  transaction : s.phase = "active" ∧ s.snapshotTaken = true
  verified : Tail r plan.result
  trace : Trace site s plan.steps

def check? (r : Routine) (site : Site) (s : State) : Option (Certificate r site s) := do
  if active : s.phase = "active" ∧ s.snapshotTaken = true then
    match h : plan? r with
    | none => none
    | some p =>
      let checked ← tail? r p.result
      return ⟨p,h,active,checked.down,← run site s p.steps⟩
  else none

/-- SHOW has a descriptor as a standalone statement but does not
satisfy the return requirement on a scalar SQL function. The final
statement is checked before the first SHOW lookup or SET value. -/
structure MissingResult (r : Routine) where
  plan : Plan
  shape : plan? r = some plan
  tail : plan.result = none
  type : DataType
  scalar : r.result = .scalar type

def missingResult? (r : Routine) : Option (MissingResult r) := do
  match shape : plan? r, scalar : r.result with
  | some p,.scalar t =>
    if absent : p.result = none then return ⟨p,shape,absent,t,scalar⟩
    none
  | _,_ => none

/-- Form the union of the setting projections before the first step.
Later steps never access an independent fresh image. -/
def initial? (r : Routine) : Option State := do
  let p ← plan? r
  let xs ← p.steps.mapM SQLean.InitialCatalog.settings
  let head ← xs.head?
  return {head with
    phase := "active", snapshotTaken := true,
    entries := (xs.flatMap (·.entries)).eraseDups,
    closedNames := (xs.flatMap (·.closedNames)).eraseDups,
    timeZones := (xs.flatMap (·.timeZones)).eraseDups}

structure Initial (source : String) where
  routine : Routine
  parsed : Advanced.parse source = .ok (.routine routine)
  registered : InitialExecution.Registered source routine
  start : State
  projected : initial? routine = some start
  cert : Certificate routine .bootstrap start

def fresh? (source : String) : Option (Initial source) := do
  match parsed : Advanced.parse source with
  | .ok (.routine r) =>
    match projected : initial? r with
    | none => none
    | some start =>
      let ok ← InitialExecution.registration? source r parsed
      return ⟨r,parsed,ok.down,start,projected,← check? r .bootstrap start⟩
  | _ => none

def conditions : List String :=
  ["The quoted SQL routine runs inside an active transaction after snapshot acquisition. The supplied values describe the session at entry. The invoker owns the call and no hooks, concurrent changes or nonstandard conversions intervene.",
   "A successful call preserves SET LOCAL until transaction end. Only the settings changed by the call are reported, with their effective, commit and rollback values. A failed call publishes no successor."]

def Certificate.fields (c : Certificate r site s) : List (String × Json) :=
  let commands := c.trace.outputs.map fun o =>
    Json.mkObj [("command",toJson o.tag), ("rows",toJson o.rows)]
  let steps := [("stage",toJson "sql-body"),("sessionCommands",toJson commands)]
  match c.trace.result with
  | .error _ => ("failedStatement",toJson (commands.length + 1)) :: steps
  | .ok final =>
    let changes := final.entries.filterMap fun e =>
      if s.entries.contains e then none else
        some (e.name,Json.mkObj [("current",toJson e.current.display),
          ("onCommit",toJson e.onCommit.display),("onRollback",toJson e.onRollback.display)])
    ("changedSettings",Json.mkObj changes) :: steps

end SQLean.RoutineContract.SessionExecution
