import SQLean.PLpgSQL.Initial
import SQLean.ForeignContract.Checker

/-! Inline EXECUTE of server DDL. A symbolic command describes where each
session value must occur. At entry we render and reparse the actual strings,
require the proposed typed substitution, and thread the typed foreign catalog
through those commands up to and including the first failure. No wrapper,
handler or validator is invoked by the checker. -/
namespace SQLean.PLpgSQL.ServerCommands
open Advanced ForeignContract
open Lean (Json toJson)

structure Session where
  database : String
  port : Option Nat
  deriving Lean.FromJson, Lean.ToJson

def Session.legal (s : Session) : Bool :=
  idOK s.database && s.database.toList.all (fun c => c.isAlphanum || ['_', '-', '.', ' '].contains c) &&
    s.port.all (fun n => 0 < n && n ≤ 65535)

inductive Fragment where
  | literal (s : String)
  | database
  | port
  deriving DecidableEq, BEq

def read (s : Session) : Fragment → Option String
  | .literal v => some v
  | .database => some s.database
  | .port => s.port.map toString

def render (s : Session) (parts : List Fragment) := (parts.mapM (read s)).map String.join

def fragments : Nat → Advanced.Expr → Option (List Fragment)
  | 0, _ => none
  | _+1, .literal (.text s) => some [.literal s]
  | _+1, .call ["current_database"] [] | _+1, .contextValue .currentCatalog => some [.database]
  | _+1, .call ["current_setting"] [.literal (.text "port")] => some [.port]
  | n+1, .concat a b => do return (← fragments n a) ++ (← fragments n b)
  | _, _ => none

def project : Nat → PLProgram → Option (List (List Fragment))
  | 0, _ => none
  | _+1, .done => some []
  | n+1, .executeSQL (.runtime e) [] .discard rest => do
    return (← fragments 32 e) :: (← project n rest)
  | _, _ => none

inductive Action where
  | create (skip portFirst : Bool) (wrapper : Name)
  | alter

structure Template where
  target : Name
  action : Action

def Template.bind (t : Template) (s : Session) : Option ForeignDDL := do
  match t.action with
  | .alter => return .serverAlter t.target none [.set "dbname" s.database]
  | .create skip rev wrapper =>
    let db := ForeignOption.add "dbname" s.database
    let port := ForeignOption.add "port" (toString (← s.port))
    return .serverCreate t.target skip none none wrapper (if rev then [port,db] else [db,port])

def Template.slots (t : Template) : List Fragment :=
  match t.action with
  | .create _ true _ => [.port, .database]
  | .create _ false _ => [.database, .port]
  | .alter => [.database]

def parse? (sql : String) : Option ForeignDDL := do
  guard (sql.utf8ByteSize ≤ 4096 && !sql.contains ';' && !sql.contains '\u0000')
  let tree ← (PostgresGrammar.parse sql).toOption
  guard (PostgresGrammar.ReductionErrors.first tree.lexical.pieces tree.grammatical.tree).isNone
  let .foreignDDL c ← (Advanced.parse sql).toOption | none
  return c

/-- Probes only infer a candidate symbolic substitution. Neither a decision
nor a catalog effect can use it without checking the actual generated SQL. -/
def template? (parts : List Fragment) : Option Template := do
  let a : Session := ⟨"sqlean_db_a", some 31471⟩
  let b : Session := ⟨"sqlean_db_b", some 31472⟩
  let c ← parse? (← render a parts)
  let t : Template ← match c with
    | .serverCreate name skip none none wrapper [.add head _, _] =>
      some ⟨name,.create skip (head == "port") wrapper⟩
    | .serverAlter name none _ => some ⟨name,.alter⟩
    | _ => none
  let slots := parts.filter (fun f => match f with | .literal _ => false | _ => true)
  guard (idOK t.target && slots == t.slots && t.bind a == some c)
  if let .create _ _ fdw := t.action then guard (idOK fdw)
  let other ← parse? (← render b parts)
  guard (t.bind b == some other)
  return t

structure Plan where
  parts : List Fragment
  template : Template
  symbolic : template? parts = some template

private def plan? (parts : List Fragment) : Option Plan :=
  match h : template? parts with
  | none => none
  | some t => some ⟨parts,t,h⟩

structure Open (p : PLProgram) where
  plans : List Plan
  nonempty : 0 < plans.length
  source : project 65 p = some (plans.map Plan.parts)

def certify (p : PLProgram) : Option (Open p) := do
  let parts ← project 65 p
  let plans ← parts.mapM plan?
  if nonempty : 0 < plans.length then
    if source : project 65 p = some (plans.map Plan.parts) then
      return ⟨plans,nonempty,source⟩
  none

def evaluate (p : PLProgram) (s : Session) :=
  (project 65 p).bind (fun fs => fs.mapM (render s))

theorem Open.correct (w : Open p) (s : Session) :
    evaluate p s = (w.plans.map Plan.parts).mapM (render s) := by
  rw [evaluate,w.source]
  rfl

def instantiate? (s : Session) (p : Plan) : Option (String × ForeignDDL) := do
  let sql ← render s p.parts
  let cmd ← parse? sql
  guard (decide (p.template.bind s = some cmd))
  return (sql,cmd)

theorem instantiated {s p sql cmd} (h : instantiate? s p = some (sql,cmd)) :
    render s p.parts = some sql ∧ parse? sql = some cmd ∧ p.template.bind s = some cmd := by
  unfold instantiate? at h
  cases a : render s p.parts with
  | none => simp [a] at h
  | some text =>
    cases b : parse? text with
    | none => simp [a,b] at h
    | some c =>
      by_cases t : p.template.bind s = some c
      · simp [a,b,t] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨rfl,b,t⟩
      · simp [a,b,t,guard] at h; contradiction

def sqlstate? : ForeignContract.Error → Option String
  | .missing => some "42704"
  | .duplicate => some "42710"
  | .permission => some "42501"
  | _ => none

inductive Outcome where
  | success (after : ForeignContract.State)
  | failure (state : String)

inductive Run (session : Session) :
    ForeignContract.State → List Plan → List String → Outcome → Prop where
  | done (wf : wellFormed s = true) : Run session s [] [] (.success s)
  | next (parsed : instantiate? session p = some (sql,cmd))
      (cert : ForeignContract.Certificate (some s) cmd)
      (tail : Run session cert.after ps trace out) :
      Run session s (p :: ps) (sql :: trace) out
  | stop (wf : wellFormed s = true)
      (parsed : instantiate? session p = some (sql,cmd))
      (failure : transition s cmd = .error issue) (code : sqlstate? issue = some state) :
      Run session s (p :: ps) [sql] (.failure state)

/-- Denotational first-error semantics. No failed prefix produces an output catalog. -/
def interpret (d : Session) (s : ForeignContract.State) :
    List Plan → Option (List String × Outcome)
  | [] => some ([],.success s)
  | p :: ps => do
    let (sql,c) ← instantiate? d p
    match transition s c with
    | .ok next =>
      let (trace,out) ← interpret d next ps
      return (sql :: trace, out)
    | .error e => return ([sql],.failure (← sqlstate? e))

theorem Run.sound (r : Run d s plans trace out) :
    interpret d s plans = some (trace,out) := by
  induction r with
  | done => rfl
  | next parsed cert _ ih =>
    have same := Option.some.inj cert.supplied
    simp [interpret,parsed,same,cert.step,ih]
  | stop _ parsed failure code => simp [interpret,parsed,failure,code]

theorem Run.deterministic (a : Run d s plans trace out) (b : Run d s plans trace' out') :
    trace = trace' ∧ out = out' :=
  Prod.mk.inj (Option.some.inj (a.sound.symm.trans b.sound))

theorem Run.excludes (r : Run d s plans trace (.failure state)) :
    ¬ Run d s plans other (.success after) := by
  intro ok
  cases (r.deterministic ok).2

theorem Run.lengths (r : Run d s plans trace out) :
    match out with
    | .success _ => trace.length = plans.length
    | .failure _ => 0 < trace.length ∧ trace.length ≤ plans.length := by
  induction r with
  | done => rfl
  | @next _ _ _ _ _ _ out _ _ _ ih =>
    cases out <;> simp_all only [List.length_cons] <;> omega
  | stop => simp

structure Result (d : Session) (s : ForeignContract.State) (ps : List Plan) where
  trace : List String
  out : Outcome
  proof : Run d s ps trace out

def run? (d : Session) (s : ForeignContract.State) (wf : wellFormed s = true) :
    (ps : List Plan) → Option (Result d s ps)
  | [] => some ⟨[],.success s,.done wf⟩
  | p :: ps => do
    match parsed : instantiate? d p with
    | none => none
    | some (sql,c) =>
      match step : transition s c with
      | .ok _ =>
        let cert ← (ForeignContract.check (some s) c 512).toOption
        let tail ← run? d cert.after cert.output ps
        return ⟨sql :: tail.trace,tail.out,.next parsed cert tail.proof⟩
      | .error e =>
        match code : sqlstate? e with
        | none => none
        | some state => return ⟨[sql],.failure state,.stop wf parsed step code⟩

def environment? (schema : String) : Option (Session × ForeignContract.State) := do
  let doc ← (Json.parse schema).toOption
  let d ← (doc.getObjValAs? Session "plpgsqlServerSession").toOption
  let some s ← (ForeignContract.decode schema).toOption | none
  guard (doc == Json.mkObj [("tables",.arr #[]),("plpgsqlServerSession",toJson d),
    ("foreignState",toJson s)] && d.legal && wellFormed s)
  guard (s.wrappers.all (fun w => w.validator.isNone && (!s.superuser || w.usage)) &&
    s.servers.all (fun v => !s.superuser || v.usage))
  return (d,s)

structure Execution (p : PLProgram) (schema : String) where
  openBody : Open p
  session : Session
  state : ForeignContract.State
  supplied : environment? schema = some (session,state)
  result : Result session state openBody.plans

def execute? (w : Open p) (schema : String) : Option (Execution p schema) := do
  match supplied : environment? schema with
  | none => none
  | some (d,s) =>
    if wf : wellFormed s = true then
      return ⟨w,d,s,supplied,← run? d s wf w.plans⟩
    none

def conditions := [
  "The supplied session matches current_database() and current_setting('port') when read. UTF8, stock pg_catalog lookup, concatenation and PL/pgSQL are in force.",
  "The complete local wrapper and server inventory has no validators. USAGE is effective and ownership checks use the supplied actor or superuser flag without inherited owner powers.",
  "DDL is permitted in this transaction. No event trigger, extension context, concurrent change or hook interferes with the generated commands."]

def Open.report (w : Open p) :=
  Json.mkObj [("kind","server-commands"),("stage","inline-execution"),
    ("targets",toJson (w.plans.map (·.template.target))),("conditions",toJson conditions),
    ("obligations",toJson ["Supply the foreign catalog and the actor's effective privileges.",
      "Supply the database name and any port read by the attempted commands. Each generated statement must reparse as the projected server DDL."])]

def Execution.fields (e : Execution p schema) : List (String × Json) :=
  let trace := e.result.trace
  let failed : Option Nat := match e.result.out with
    | .success _ => none
    | .failure _ => some trace.length
  [("serverCommands",Json.mkObj [("stage","inline-execution"),("attempted",toJson trace.length),
    ("completed",toJson (trace.length - (if failed.isSome then 1 else 0))),("failedAt",toJson failed),
    ("sql",toJson trace)])] ++ match e.result.out with
    | .success after => [("outputForeignState",toJson after)]
    | .failure _ => []

def Execution.issue (e : Execution p schema) : Option SelectContract.Diagnostic :=
  match e.result.out with
  | .success _ => none
  | .failure state => some ⟨"postgresql." ++ state,
      "Generated server command " ++ toString e.result.trace.length ++ " fails in the supplied catalog"⟩

end SQLean.PLpgSQL.ServerCommands
