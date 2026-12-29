import SQLean.TransactionPrerequisites

/-! Compile a LOCK command into a mode-specific request. A completion supplies
the ordinary-table descriptors and matching transaction state. Resolve in
source order, distinguish waiting from failure, and add each grant once. -/
namespace SQLean.TransactionControlContract.LockActions
open Advanced

def alternatives (mode : TableLockMode) : List Privilege :=
  [.select, .insert, .update, .delete, .truncate].filter fun p =>
    allowed ⟨⟨"",""⟩,[p],[],[]⟩ mode

def blockers (mode : TableLockMode) : List TableLockMode :=
  [.accessShare, .rowShare, .rowExclusive, .shareUpdateExclusive, .share,
   .shareRowExclusive, .exclusive, .accessExclusive].filter (conflicts mode)

theorem allowed_iff (o : TableAccess) (m : TableLockMode) :
    o.privileges.any (alternatives m).contains = allowed o m := by
  unfold allowed
  congr 1
  funext p
  cases m <;> cases p <;> rfl

theorem conflicts_iff (o : TableAccess) (m : TableLockMode) :
    o.others.any (blockers m).contains = o.others.any (conflicts m) := by
  congr 1
  funext p
  cases m <;> cases p <;> rfl

inductive Obstacle where
  | refuse (sqlState : String)
  | wait
  | expand
  deriving Repr, DecidableEq

private def absent (s : State) (t : TruncateTarget) : Obstacle :=
  match (relationId s t).bind (fun id => s.otherRelations.find? (fun o => o.id == id)) with
  | some o => if [.view,.partitionedTable].contains o.kind then .expand else .refuse "42809"
  | none => .refuse "42P01"

private def request (s : State) (mode : TableLockMode) (nowait : Bool) (t : TruncateTarget) :
    Except Obstacle TableAccess :=
  if !t.database.all (· == s.database) then .error (.refuse "0A000")
  else if !t.schema.all s.schemas.contains then .error (.refuse "3F000")
  else if t.schema.any s.unusableSchemas.contains then .error (.refuse "42501")
  else match resolveTable s t with
    | none => .error (absent s t)
    | some o =>
      if !o.privileges.any (alternatives mode).contains then .error (.refuse "42501")
      else if o.others.any (blockers mode).contains then
        .error (if nowait then .refuse "55P03" else .wait)
      else .ok o

private theorem request_iff (s : State) (mode : TableLockMode) (nowait : Bool)
    (t : TruncateTarget) (o : TableAccess) :
    request s mode nowait t = .ok o ↔
      t.database.all (· == s.database) = true ∧ t.schema.all s.schemas.contains = true ∧
      t.schema.any s.unusableSchemas.contains = false ∧ resolveTable s t = some o ∧
      allowed o mode = true ∧ o.others.any (conflicts mode) = false := by
  constructor
  · intro ok
    unfold request at ok
    split at ok
    · contradiction
    next db =>
      split at ok
      · contradiction
      next ns =>
        split at ok
        · contradiction
        next usage =>
          split at ok
          · contradiction
          next v hit =>
            rw [allowed_iff,conflicts_iff] at ok
            split at ok
            · contradiction
            next acl =>
              split at ok
              · contradiction
              next free =>
                cases ok
                exact ⟨by simpa using db, by simpa using ns, by simpa using usage, hit,
                  by simpa using acl, by simpa using free⟩
  · rintro ⟨db,ns,usage,bound,acl,free⟩
    simp [request,db,ns,usage,bound,allowed_iff,conflicts_iff,acl,free]

private def gather (s : State) (mode : TableLockMode) (nowait : Bool) :
    List TruncateTarget → Except Obstacle (List TableId)
  | [] => .ok []
  | t :: ts =>
    match request s mode nowait t with
    | .error e => .error e
    | .ok o =>
      match gather s mode nowait ts with
      | .error e => .error e
      | .ok ids => .ok (o.id :: ids)

private theorem gather_iff (s : State) (mode : TableLockMode) (nowait : Bool)
    (ts : List TruncateTarget) (ids : List TableId) :
    gather s mode nowait ts = .ok ids ↔ LockBindings s mode ts ids := by
  induction ts generalizing ids with
  | nil =>
    constructor
    · intro h
      cases h
      exact .nil
    · intro h
      cases h
      rfl
  | cons t ts ih =>
    constructor
    · intro result
      rw [gather] at result
      split at result
      · contradiction
      next o granted =>
        obtain ⟨db,ns,usage,bound,acl,free⟩ := (request_iff ..).mp granted
        split at result
        · contradiction
        next rest tail =>
          cases result
          exact .cons db ns usage bound acl free ((ih rest).mp tail)
    · intro binding
      cases binding with
      | cons db ns usage bound acl free tail =>
        have ok := (request_iff s mode nowait t _).mpr ⟨db,ns,usage,bound,acl,free⟩
        simp [gather,ok,(ih _).mpr tail]

def evaluate (s : State) (mode : TableLockMode) (nowait : Bool) (ts : List TruncateTarget) :
    Except Obstacle State :=
  match s.transaction with
  | .failed => .error (.refuse "25P02")
  | .idle => .error (.refuse "25P01")
  | .active =>
    match gather s mode nowait ts with
    | .error e => .error e
    | .ok ids => .ok (locked s ids mode)

/-- For every possible completion, the request succeeds precisely when
the ordinary-table judgment admits that exact successor. -/
theorem iff_success (s : State) (mode : TableLockMode) (nowait : Bool)
    (first : TruncateTarget) (rest : List TruncateTarget) (after : State) :
    evaluate s mode nowait (first :: rest) = .ok after ↔
      Transition s (.lockTable first rest mode nowait) after [] := by
  constructor
  · intro h
    unfold evaluate at h
    split at h
    · contradiction
    · contradiction
    next active =>
      split at h
      · contradiction
      next ids hit =>
        cases h
        exact .lock active ((gather_iff ..).mp hit)
  · intro step
    cases step with
    | lock active bound =>
      simp [evaluate,active,(gather_iff s mode nowait _ _).mpr bound]

private theorem sameId (xs : List TableAccess) (unique : (xs.map TableAccess.id).Nodup)
    (a : f ∈ xs) (b : g ∈ xs) (eq : f.id = g.id) : f = g := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp a with rfl | fa <;> rcases List.mem_cons.mp b with rfl | gb
    · rfl
    · exact False.elim (unique.1 (List.mem_map.mpr ⟨_,gb,eq.symm⟩))
    · exact False.elim (unique.1 (List.mem_map.mpr ⟨_,fa,eq⟩))
    · exact ih unique.2 fa gb

private theorem unblocked (bindings : LockBindings s m ts ids)
    (unique : (s.relations.map TableAccess.id).Nodup)
    (o : TableAccess) (member : o ∈ s.relations) (hit : o.id ∈ ids) :
    o.others.any (conflicts m) = false := by
  induction bindings with
  | nil => contradiction
  | @cons t v _ _ _ _ _ bound _ free _ ih =>
    rcases List.mem_cons.mp hit with eq | later
    · unfold resolveTable at bound
      cases h : relationId s t with
      | none => simp [h] at bound
      | some id =>
        have found : s.relations.find? (fun r => r.id == id) = some v := by simpa [h] using bound
        have same := sameId _ unique member (List.mem_of_find?_eq_some found) eq
        exact same.symm ▸ free
    · exact ih later

private theorem idEq (a b : TableId) : (a == b) = true ↔ a = b := by
  cases a
  cases b
  change (_ == _ && _ == _) = true ↔ _
  simp

local instance : LawfulBEq TableId where
  eq_of_beq := (idEq _ _).mp
  rfl := (idEq _ _).mpr rfl

local instance : LawfulBEq TableLockMode where
  eq_of_beq := by intro m n h; cases m <;> cases n <;> first | rfl | contradiction
  rfl := by intro m; cases m <;> rfl

/-- Adding all grants preserves consistency even for repeated targets,
prior grants on this backend and compatible grants on other backends. -/
theorem preserved (valid : consistent tables s = true) (active : s.transaction = .active)
    (bindings : LockBindings s m ts ids) : consistent tables (locked s ids m) = true := by
  let update (o : TableAccess) := if ids.contains o.id && !o.held.contains m then
      {o with held := o.held ++ [m]} else o
  have keys : (s.relations.map update).map TableAccess.id = s.relations.map TableAccess.id := by
    rw [List.map_map]
    apply congrArg (List.map · s.relations)
    funext o
    simp only [Function.comp_apply,update]
    split <;> rfl
  change consistent tables {s with relations := s.relations.map update} = true
  simp only [consistent,keys,Bool.and_eq_true] at valid ⊢
  refine ⟨⟨⟨valid.1.1.1,?_⟩,valid.1.2⟩,valid.2⟩
  apply List.all_eq_true.mpr
  intro next member
  obtain ⟨o,h,rfl⟩ := List.mem_map.mp member
  have before := List.all_eq_true.mp valid.1.1.2 o h
  unfold update
  split
  next selected =>
    have unique : (s.relations.map TableAccess.id).Nodup := by
      exact of_decide_eq_true valid.1.1.1.1.1.1.1.2
    have grant := (Bool.and_eq_true _ _).mp selected
    have free := unblocked bindings unique o h (List.contains_iff_mem.mp grant.1)
    have fresh : m ∉ o.held := by simpa using grant.2
    simp only [Bool.and_eq_true,decide_eq_true_eq] at before ⊢
    refine ⟨⟨⟨⟨before.1.1.1.1,?_⟩,before.1.1.2⟩,?_⟩,?_⟩
    · rw [List.nodup_append]
      exact ⟨before.1.1.1.2, by simp, fun a left b right eq =>
        fresh (by simpa [eq,List.mem_singleton.mp right] using left)⟩
    · simp [active,show (Phase.active != Phase.idle) = true from rfl]
    · simp [before.2,free]
  · exact before

/-- The compact input contains no transaction-control registry. Completing
it supplies the registry together with its matching ordinary-table list. -/
structure Report (source : String) (cmd : TransactionControl) where
  context : ObjectPrerequisites.Compact source
  openDatabase : context.input.database = none
  empty : Advanced.decodeCatalogJson source = .ok []
  first : TruncateTarget
  rest : List TruncateTarget
  mode : TableLockMode
  nowait : Bool
  shape : cmd = .lockTable first rest mode nowait
  exactNames : (first :: rest).all (fun t =>
    exactName t.name && t.database.all exactName && t.schema.all exactName && t.schema != some "pg_temp") = true

def inspect? (source : String) (cmd : TransactionControl) : Option (Report source cmd) :=
  match cmd with
  | .lockTable first rest mode nowait => do
    let context ← ObjectPrerequisites.compact? source
    if db : context.input.database = none then
      match empty : Advanced.decodeCatalogJson source with
      | .ok [] =>
        if ok : (first :: rest).all (fun t =>
            exactName t.name && t.database.all exactName && t.schema.all exactName && t.schema != some "pg_temp") then
          return ⟨context,db,empty,first,rest,mode,nowait,rfl,ok⟩
        none
      | _ => none
    none
  | _ => none

def Report.apply (r : Report source cmd) (s : State) :=
  evaluate s r.mode r.nowait (r.first :: r.rest)

theorem Report.success (r : Report source cmd) (s after : State) :
    r.apply s = .ok after ↔ Transition s cmd after [] := by
  rw [show Transition s cmd after [] = Transition s (.lockTable r.first r.rest r.mode r.nowait) after []
    from congrArg (fun c => Transition s c after []) r.shape]
  exact iff_success ..

/-- Instantiate an emitted action at an arbitrary consistent completion
where the mode-specific request succeeds. -/
def Report.complete (r : Report source cmd) (valid : consistent tables s = true)
    (ok : r.apply s = .ok after) : Certificate tables (some s) cmd where
  before := s
  given := rfl
  validBefore := valid
  after := after
  transition := (r.success s after).mp ok
  validAfter := by
    have h := (iff_success ..).mp (show evaluate s r.mode r.nowait (r.first :: r.rest) = .ok after from ok)
    cases h with
    | lock active bound => exact preserved valid active bound

open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 on a primary. Supply transactionControl with matching ordinary-table descriptors, effective namespaces, grants and existing locks. The compact input leaves that registry open.",
  "After checking the transaction phase, resolve targets in order. Each needs schema USAGE and one listed table privilege. Acquire the requested mode once per resolved ordinary table.",
  "No queued waiters, concurrent changes, recovery, hooks or parallel workers. Views, partitions and inherited lock expansion need additional evidence. Waiting requires scheduling evidence."]

private def privilegeName : Privilege → String
  | .select => "select"
  | .insert => "insert"
  | .update => "update"
  | .delete => "delete"
  | .truncate => "truncate"

def Report.json (r : Report source cmd) : Json :=
  let action := Json.mkObj [
    ("kind",toJson "acquireTableLocks"),("requiredPhase",toJson "active"),
    ("idle",toJson "25P01"),("failed",toJson "25P02"),
    ("otherDatabase",toJson "0A000"),("missingSchema",toJson "3F000"),
    ("missingRelation",toJson "42P01"),("wrongKind",toJson "42809"),("denied",toJson "42501"),
    ("anyPrivilege",toJson ((alternatives r.mode).map privilegeName)),
    ("conflictingModes",toJson ((blockers r.mode).map TableLockMode.sql)),
    ("onConflict",toJson (if r.nowait then "55P03" else "wait")),
    ("onSuccess",toJson "addModeOnce")]
  let report := (TransactionPrerequisites.controlJson cmd).setObjVal! "status" (toJson "valid")
  let report := report.setObjVal! "resolution" (toJson "conditional-lock")
  let report := report.setObjVal! "conditions" (toJson conditions)
  report.setObjVal! "action" action

end SQLean.TransactionControlContract.LockActions
