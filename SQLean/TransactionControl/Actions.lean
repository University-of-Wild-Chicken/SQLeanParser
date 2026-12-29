import SQLean.TransactionPrerequisites
import SQLean.SessionGucContract.Checker

/-! Project the first error or an ALL timing change without materializing
a lock graph. A compact input ranges over live sessions. An explicit
session image can also describe a failed transaction. -/
namespace SQLean.TransactionControlContract.Actions
open Advanced
open Lean (Json toJson)

structure Facts where
  phase : Option Phase := none
  database : Option Name := none
  names : Option TableNamespace.State := none

def read? (source : String) : Option Facts := do
  let fields ← ((Json.parse source).bind Json.getObj?).toOption
  let state ← (SessionGucContract.decode source).toOption
  let phase ← state.mapM fun s => do
    guard (SessionGucContract.legal s && !s.recovery)
    match s.phase with
    | "failed" => some Phase.failed
    | "active" => some Phase.active
    | "idle" => some Phase.idle
    | _ => none
  let parsed ← DefinitionPrerequisites.decode (Json.obj (fields.erase "sessionSettings")).compress
  guard parsed.coherent
  match parsed.data with
  | .unspecified => return ⟨phase,parsed.database,none⟩
  | .tables n => return ⟨phase,parsed.database,some n⟩
  | .types _ => none

inductive Action where
  | timing (defer : Bool)
  | refuse (code : String)
  deriving BEq, DecidableEq, Repr

def Action.issue : Action → Option String
  | .timing _ => none
  | .refuse code => some code

def listed (n : TableNamespace.State) (t : TruncateTarget) :=
  ((t.schema.map (fun ns => [ns])).getD n.searchPath).any fun ns => n.relations.contains (ns,t.name)

/-- A full catalog refines the partial inputs. Only visible relation names
are needed, never an assumption about the kind, privileges or locks on a
present relation. -/
structure Agree (f : Facts) (s : State) : Prop where
  phase : match f.phase with
    | none => s.transaction ≠ .failed
    | some p => s.transaction = p
  database : ∀ db, f.database = some db → s.database = db
  schemas : ∀ n, f.names = some n → s.schemas = n.namespaces
  relations : ∀ n, f.names = some n → ∀ t o, resolveTable s t = some o → listed n t = true

private def lookup? (f : Facts) (db ns : Option Name) (target : Option TruncateTarget) :
    Option String :=
  if db.isSome && f.database.isNone then none
  else if db.any (fun d => f.database != some d) then some "0A000"
  else match f.names with
  | none => none
  | some n =>
    if ns == some "pg_temp" then none
    else if !ns.all n.namespaces.contains then some "3F000"
    -- Outside the effective path the schema can lack USAGE.
    else if ns.all n.searchPath.contains && target.any (fun t => !listed n t) then some "42P01"
    else none

def plan (f : Facts) (cmd : TransactionControl) : Option Action :=
  if f.phase = some .failed then some (.refuse "25P02") else
  match cmd with
  | .lockTable t .. =>
    match f.phase with
    | some .idle => some (.refuse "25P01")
    | some .active => (lookup? f t.database t.schema (some t)).map .refuse
    | _ => none
  | .setConstraints none defer =>
    if defer = true ∨ f.phase = some .idle then some (.timing defer) else none
  | .setConstraints (some (r,_)) _ => (lookup? f r.database r.schema none).map .refuse

private theorem lookup_bound (a : Agree f s)
    (database : db.all (· == s.database) = true) (known : ns.all s.schemas.contains = true)
    (found : ∀ t, target = some t → ∃ o, resolveTable s t = some o) :
    lookup? f db ns target = none := by
  have same : db.any (fun d => f.database != some d) = true → f.database = none ∧ db.isSome := by
    cases db with
    | none => simp
    | some d =>
      simp at database
      cases g : f.database with
      | none => simp
      | some v => simp [database,a.database v g]
  unfold lookup?
  split
  · rfl
  next first =>
    split
    next wrong => simp [(same wrong).1,(same wrong).2] at first
    cases h : f.names with
    | none => rfl
    | some n =>
      have existsName : ns.all n.namespaces.contains = true := by
        simpa [a.schemas n h] using known
      have seen : target.any (fun t => !listed n t) = false := by
        cases target with
        | none => rfl
        | some t =>
          obtain ⟨o,b⟩ := found t rfl
          simp [a.relations n h t o b]
      simp [existsName,seen]

private theorem phase_live (a : Agree f s) (live : s.transaction ≠ .failed) :
    f.phase ≠ some .failed := by
  intro h
  exact live (by simpa [h] using a.phase)

/-- Every refusal excludes even the transition underlying a completed
certificate. Later names cannot override an unresolved first reference. -/
theorem excludes (a : Agree f s) (bad : plan f cmd = some (.refuse code)) :
    ¬ Transition s cmd after [] := by
  intro result
  cases result with
  | lock live resolved =>
    have active := a.phase
    cases resolved with
    | cons database known _ bound _ _ _ =>
      have no := lookup_bound (target := some _) a database known
        (fun _ eq => by cases eq; exact ⟨_,bound⟩)
      cases hp : f.phase with
      | none => simp [plan,hp] at bad
      | some p =>
        have same : p = .active := by simpa [hp,live,eq_comm] using active
        simp [plan,hp,same,no] at bad
  | set live _ resolved _ =>
    have ok := phase_live a live
    cases resolved with
    | all => simp [plan,ok] at bad
    | named binding =>
      cases binding with
      | cons database known _ _ _ _ _ =>
        have no := lookup_bound (target := none) a database known (by simp)
        simp [plan,ok,no] at bad

private theorem idle_clear (valid : consistent tables s = true) (idle : s.transaction = .idle) :
    s.constraints.all (!·.pending) = true := by
  simp only [consistent,Bool.and_eq_true] at valid
  apply List.all_eq_true.mpr
  intro c member
  have h := List.all_eq_true.mp valid.2 c member
  simp [idle,show (Phase.idle != Phase.idle) = false from rfl] at h
  simp [h.2.1]

private theorem timing_shape (ok : plan f cmd = some (.timing defer)) :
    cmd = .setConstraints none defer ∧ f.phase ≠ some .failed ∧
      (defer = true ∨ f.phase = some .idle) := by
  have phase : f.phase ≠ some .failed := by
    intro h
    simp [plan,h] at ok
  cases cmd with
  | lockTable t ts mode nw =>
    cases hp : f.phase with
    | none => simp [plan,hp] at ok
    | some p => cases p <;> simp [plan,hp,Option.map_eq_some_iff] at ok
  | setConstraints names d =>
    cases names with
    | some r => simp [plan,phase,Option.map_eq_some_iff] at ok
    | none =>
      simp only [plan,phase,↓reduceIte] at ok
      split at ok
      next choice => cases ok; exact ⟨rfl,phase,choice⟩
      · cases ok

/-- The symbolic action acts on every deferrable constraint in an active
transaction. Idle SET warns and leaves the input unchanged. No pending
event is assumed to pass. -/
theorem timing (a : Agree f s) (valid : consistent tables s = true)
    (ordinary : ordinaryConstraints s = true) (ok : plan f cmd = some (.timing defer)) :
    Transition s cmd (changed s s.constraints defer) [] := by
  obtain ⟨rfl,phase,choice⟩ := timing_shape ok
  apply Transition.set _ ordinary .all
  · exact choice.imp_right fun h => idle_clear valid (by simpa [h] using a.phase)
  · have h := a.phase
    cases hp : f.phase with
    | none => simpa [hp] using h
    | some p =>
      have eq : s.transaction = p := by simpa [hp] using h
      intro bad
      exact phase (by rw [hp,← eq,bad])

private theorem defer_consistent (valid : consistent tables s = true) :
    consistent tables (changed s s.constraints true) = true := by
  unfold changed
  split
  · exact valid
  next live =>
    let adjust (c : Timing) := if s.constraints.contains c && c.deferrable then
      {c with deferred := true} else c
    have keys : (fun c => ((adjust c).table, (adjust c).name)) = (fun c => (c.table,c.name)) := by
      funext c
      unfold adjust
      split <;> rfl
    change consistent tables { s with constraints := s.constraints.map adjust } = true
    have hasKey (id : TableId) (name : Name) :
        (s.constraints.map adjust).any (fun c => c.table == id && c.name == name &&
          [.primaryKey,.unique].contains c.kind) =
        s.constraints.any (fun c => c.table == id && c.name == name &&
          [.primaryKey,.unique].contains c.kind) := by
      rw [List.any_map]
      congr 1
      funext c
      simp only [Function.comp_def,adjust]
      split <;> rfl
    simp only [consistent,Bool.and_eq_true,List.map_map,Function.comp_def,keys,hasKey] at valid ⊢
    refine ⟨valid.1,?_⟩
    apply List.all_eq_true.mpr
    intro next member
    obtain ⟨c,h,rfl⟩ := List.mem_map.mp member
    have before := List.all_eq_true.mp valid.2 c h
    unfold adjust
    split
    next hd =>
      have deferrable := (Bool.and_eq_true _ _ |>.mp hd).2
      simp [deferrable,bne,live] at before ⊢
      exact before.1
    · exact before

/-- A successful projected timing change lifts to a full certificate for
every matching ordinary catalog. An idle command never changes the state. -/
def complete (a : Agree f s) (valid : consistent tables s = true)
    (ordinary : ordinaryConstraints s = true) (ok : plan f cmd = some (.timing defer)) :
    Certificate tables (some s) cmd where
  before := s
  given := rfl
  validBefore := valid
  after := changed s s.constraints defer
  transition := timing a valid ordinary ok
  validAfter := by
    cases defer with
    | true => exact defer_consistent valid
    | false =>
      have idle := (timing_shape ok).2.2.resolve_left (by decide)
      have h : s.transaction = .idle := by simpa [idle] using a.phase
      simpa [changed,h,show (Phase.idle == Phase.idle) = true from rfl] using valid

structure Report (source : String) (cmd : TransactionControl) where
  facts : Facts
  read : read? source = some facts
  result : Action
  derivation : plan facts cmd = some result

def inspect? (source : String) (cmd : TransactionControl) : Option (Report source cmd) := do
  match h : read? source with
  | none => none
  | some f =>
    match k : plan f cmd with
    | none => none
    | some action => return ⟨f,h,action,k⟩

def conditions := [
  "Single top-level PostgreSQL 16.15 command on a primary. Without sessionSettings the backend is idle or active, never aborted.",
  "The supplied database and complete tableNamespace, when present, describe this backend, including the effective search path. No concurrent changes or special triggers.",
  "ALL changes every deferrable constraint in the transaction. Idle SET only warns. No result claims a commit or a checked pending event."]

def Action.json : Action → Json
  | .timing defer => Json.mkObj [("kind",toJson "setAll"),("deferred",toJson defer)]
  | .refuse code => Json.mkObj [("kind",toJson "refuse"),("sqlState",toJson code)]

def Report.json (r : Report source cmd) : Json :=
  let phase := match r.facts.phase with
    | some .idle => "idle" | some .active => "active" | some .failed => "failed" | none => "live"
  let status := if r.result.issue.isSome then "invalid" else "valid"
  let j := (TransactionPrerequisites.controlJson cmd).setObjVal! "resolution" (toJson "transaction-action")
  let j := (j.setObjVal! "conditions" (toJson conditions)).setObjVal! "obligations" (.arr #[])
  let j := (j.setObjVal! "status" (toJson status)).setObjVal! "phase" (toJson phase)
  j.setObjVal! "action" r.result.json

def Report.output (r : Report source cmd) : List (String × Json) :=
  [("commandTag",toJson "SET CONSTRAINTS"),("resultRows",.arr #[])] ++
  match r.facts.phase with
  | some .idle => [("warnings",toJson ["SET CONSTRAINTS can only be used in transaction blocks"])]
  | some .active => [("warnings",.arr #[])]
  | _ => []

end SQLean.TransactionControlContract.Actions
