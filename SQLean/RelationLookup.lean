import SQLean.RelationAlterContract.Json
import SQLean.RelationAlterContract.Prerequisites
import SQLean.RelationSettingsContract.Checker
import SQLean.SessionGucContract.Checker
import SQLean.DDLContract.SchemaCreate
import SQLean.TriggerContract.Checker
import SQLean.RuleContract.Checker
import SQLean.SchemaJson
import SQLean.RelationOwnerLookup

/-! Reuse a closed pg_class lookup without reconstructing the unobserved
columns of a second contract. The judgments below quantify over every
full inventory agreeing on the observed target. -/
namespace SQLean.RelationLookup
open Advanced
local notation "AState" => RelationAlterContract.State
local notation "SState" => RelationSettingsContract.State

def isolated (src key : String) : Bool := Id.run do
  let some j := (Lean.Json.parse src).toOption | return false
  let some fields := j.getObj?.toOption | return false
  return fields.contains key && fields.contains "tables" &&
    fields.toList.all fun (k,v) => k == key ||
      (["tables","rawModeVariables"].contains k && v == Lean.Json.arr #[])

private def stable (path : List Name) : Bool :=
  path.all fun n => n != "pg_temp" && !n.startsWith "pg_temp_"

/-- A namespace inventory closes only names in usable schemas. A destination
outside the search path might be inaccessible or missing. -/
def vacant (s : TableNamespace.State) (schema : Option Name) (n : Name) : Bool :=
  let path := (schema.map List.singleton).getD s.searchPath
  TableNamespace.idOK n && stable path && path.all fun ns =>
    s.searchPath.contains ns && !s.relations.contains (ns,n)

/-- No full relation inventory respecting the closed names can supply a
target row. Indexes, sequences and views share this namespace. -/
theorem no_row {α : Type} (s : TableNamespace.State) (schema : Option Name) (n : Name)
    (absent : vacant s schema n = true) (row : Name → Option α)
    (complete : ∀ ns ∈ s.searchPath, ∀ x, row ns = some x → (ns,n) ∈ s.relations) :
    ((schema.map List.singleton).getD s.searchPath).findSome? row = none := by
  unfold vacant at absent
  rw [Option.eq_none_iff_forall_not_mem]
  intro x hit
  obtain ⟨_, ns, _, member, found, _⟩ := List.findSome?_eq_some_iff.mp hit
  obtain ⟨visible,missing⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp absent).2 ns (by simp [member]))
  simp [complete ns (List.contains_iff_mem.mp visible) x found] at missing

def conditions := [
  "Stable PostgreSQL 16.15 search path, owner privileges and closed relation names. Statements are standalone without event triggers or concurrent DDL.",
  "An unchanged result preserves every matching completion of the supplied inventory."]

inductive Outcome where
  | skipped | unchanged | rejected (sqlstate : String)
  deriving BEq, Repr

namespace Alter
open RelationAlterContract

/-- Only information needed before evaluating the action list. -/
structure Target where
  kind : String
  owned : Bool
  heapColumns : Option (List Name)
  deriving BEq, Repr

def first (kind : RelationCommandKind) (guarded : Bool) (hit : Option Target)
    (actions : List RelationAlterStep) : Option Outcome :=
  match hit with
  | none => some (if guarded then .skipped else .rejected "42P01")
  | some r =>
    if !RelationSettingsContract.accepts kind r.kind then
      if r.owned then some (.rejected "42809") else none
    else if !r.owned then some (.rejected "42501")
    else match r.heapColumns, actions with
      | some cols, [step] => (attributeFailure? cols step).map fun e => .rejected e.val
      | _, _ => none

/-- Reuse the same qualified lookup for all relationSettings projections. -/
def relation? (s : SState) (name : ForeignRelationName) :
    Option (Option RelationSettingsContract.Relation) := do
  guard (name.indirection.isEmpty && stable s.searchPath)
  let (path,n) ← match name.path with
    | [n] => some (s.searchPath,n)
    | [ns,n] => some ([ns],n)
    | [db,ns,n] => if db == s.database then some ([ns],n) else none
    | _ => none
  guard (stable path && path.all s.usableSchemas.contains && s.closedNames.contains n)
  let some r := path.findSome? fun ns => s.relations.find? (fun r => r.schema == ns && r.name == n)
    | return none
  guard (!r.systemProtected && (!s.superuser || r.owned))
  return some r

def lookup? (s : SState) (name : ForeignRelationName) : Option (Option Target) := do
  let some r ← relation? s name | return none
  let cols := if r.kind == "r" && !r.hasChildren then some (r.columns.map (·.name)) else none
  return some ⟨r.kind,r.owned,cols⟩

/-- The two inventories have the same lookup on this spelling. A matching
row can omit all constraint, identity and dependency observations. -/
def Agrees (s : State) (n : ForeignRelationName) (guarded : Bool) : Option Target → Prop
  | none => findRelation s n guarded =
      if guarded then .ok none else .error (.rejected "42P01")
  | some t => ∃ r, findRelation s n guarded = .ok (some r) ∧
      r.kind = t.kind ∧ (r.owned || s.superuser) = t.owned ∧
      ∀ cols, t.heapColumns = some cols → r.kind = "r" ∧ r.systemProtected = false ∧
        r.hasChildren = false ∧ r.columns.map (·.name) = cols

theorem vacant_agrees (ns : TableNamespace.State) (s : State)
    (absent : vacant ns schema n = true) (path : s.searchPath = ns.searchPath)
    (closed : s.closedNames.contains n = true)
    (usable : ∀ k ∈ ns.searchPath, s.schemas.contains k = true ∧ s.usableSchemas.contains k = true)
    (complete : ∀ r ∈ s.relations, r.id.schema ∈ ns.searchPath → (r.id.schema,r.id.name) ∈ ns.relations) :
    Agrees s ⟨schema.toList ++ [n],[]⟩ guarded none := by
  have miss := no_row ns schema n absent
    (fun k => s.relations.find? (·.id == ⟨k,n⟩)) (by
      intro k visible r found
      have check := List.find?_some found
      change (r.id.schema == k && r.id.name == n) = true at check
      simp only [Bool.and_eq_true,beq_iff_eq] at check
      rw [← check.1,← check.2]
      exact complete r (List.mem_of_find?_eq_some found) (check.1.symm ▸ visible))
  have key := List.contains_iff_mem.mp closed
  cases schema with
  | none =>
    change ns.searchPath.findSome? (fun k => s.relations.find? (·.id == ⟨k,n⟩)) = none at miss
    cases guarded <;>
      simp [Agrees,findRelation,path,key,miss,Bind.bind,Except.bind,pure,Except.pure] <;> rfl
  | some k =>
    simp [vacant,stable,List.singleton] at absent
    obtain ⟨known,read⟩ := usable k absent.2.1
    have existsNs := List.contains_iff_mem.mp known
    have allowed := List.contains_iff_mem.mp read
    change [k].findSome? (fun j => s.relations.find? (·.id == ⟨j,n⟩)) = none at miss
    cases guarded <;>
      simp [Agrees,findRelation,key,existsNs,allowed,absent.1.2.1,miss,List.singleton,
        Bind.bind,Except.bind,pure,Except.pure] <;> rfl

def expected (s : State) : Outcome → Eval State
  | .skipped | .unchanged => .ok s
  | .rejected code => .error (.rejected code)

theorem at_target (s : State) (c : RelationAlteration)
    (wf : legal s = true) (raw : ConstraintActions.relation c = none)
    (target : c.target = .relation guarded inh name steps)
    (agrees : Agrees s name guarded hit) (decided : first c.kind guarded hit steps = some result) :
    evaluate s c = expected s result := by
  cases hit with
  | none =>
    cases guarded <;> simp [Agrees,first] at agrees decided <;>
      simp [evaluate,wf,raw,target,agrees,decided.symm,expected,Bind.bind,Except.bind] <;> rfl
  | some r =>
    obtain ⟨rel,found,same,owned,plain⟩ := agrees
    cases k : RelationSettingsContract.accepts c.kind r.kind <;> cases own : r.owned <;>
      simp [first,k,own] at decided
    · simp [evaluate,wf,raw,target,found,same,owned,k,own,decided.symm,expected,Bind.bind,Except.bind]; rfl
    · simp [evaluate,wf,raw,target,found,same,owned,k,own,decided.symm,expected,Bind.bind,Except.bind]; rfl
    · split at decided
      next cols step available =>
        obtain ⟨_,mapped,rfl⟩ := Option.map_eq_some_iff.mp decided
        obtain ⟨failure,_,rfl⟩ := Option.map_eq_some_iff.mp (show (attributeFailure? cols step).map Subtype.val = _ from mapped)
        obtain ⟨heap,regular,leaf,fields⟩ := plain cols available
        exact failure.property.rejects s c wf raw target found heap regular leaf fields
          (same.symm ▸ k) (owned.trans own)
      · contradiction

def move (spaces : List Name) (su : Bool) (src dst : Name) (roles : List SchemaRole) :
    Option Outcome := Id.run do
  unless roles.all (fun role => role matches .currentUser | .currentRole | .sessionUser) do return none
  unless spaces.contains src && spaces.contains dst do return some (.rejected "42704")
  if src != dst || !su then return none
  return some (if src == "pg_global" then .rejected "22023" else .unchanged)

theorem at_space (s : State) (c : RelationAlteration)
    (wf : legal s = true) (raw : ConstraintActions.relation c = none)
    (target : c.target = .allInTablespace src roles dst nowait)
    (priv : s.superuser = true → s.tablespaces.contains dst = true → s.writableSpaces.contains dst = true)
    (decided : move s.tablespaces s.superuser src dst roles = some result) :
    evaluate s c = expected s result := by
  simp only [move,Id.run,pure] at decided
  split at decided
  next implicitRoles =>
    split at decided
    next present =>
      split at decided
      · contradiction
      next valid =>
        simp at valid
        have same : src = dst := by grind
        have su : s.superuser = true := by grind
        subst src
        have write := priv su (by simpa using present)
        simp at present write implicitRoles
        cases g : dst == "pg_global" <;>
          simp [g] at decided <;>
          simp [evaluate,raw,wf,target,present,su,g,write,expected,decided.symm] <;>
          split <;> first | rfl | (exfalso; apply_assumption; right; exact implicitRoles)
    next missing =>
      simp at decided
      simp only [evaluate,raw,wf,target,missing,expected,decided.symm,↓reduceIte] <;> rfl
  · contradiction

inductive Observation where
  | relation (hit : Option Target)
  | space (names : List Name) (su : Bool)

private def observe? (source : String) (cmd : RelationAlteration) : Option Observation := do
  match cmd.target with
  | .relation _ _ name _ =>
    if let some s := DDLContract.SchemaCreate.namesOnly? source then
      guard name.indirection.isEmpty
      let (schema,n) ← match name.path with
        | [n] => some (none,n)
        | [ns,n] => some (some ns,n)
        | _ => none
      guard (vacant s schema n)
      return .relation none
    if let some o := RelationOwnerLookup.inventory? source then
      guard name.indirection.isEmpty
      let (db,schema,n) ← match name.path with
        | [n] => some (none,none,n)
        | [ns,n] => some (none,some ns,n)
        | [db,ns,n] => some (some db,some ns,n)
        | _ => none
      let hit ← RelationOwnerLookup.lookup? o db schema n
      return .relation (hit.map fun r => ⟨r.kind,r.owned,none⟩)
    guard (isolated source "relationSettings")
    let some s ← (RelationSettingsContract.decode source).toOption | none
    guard (RelationSettingsContract.legal s)
    return .relation (← lookup? s name)
  | .allInTablespace src _ dst _ =>
    if let some o := RelationOwnerLookup.inventory? source then
      let (names,su) ← RelationOwnerLookup.spaces? o src dst
      return .space names su
    guard (isolated source "sessionSettings")
    let some s ← (SessionGucContract.decode source).toOption | none
    let (actor,_) ← SessionGucContract.authorization? s
    let hooks ← s.hooks?
    guard (s.phase == "idle" && (s.entries.find? (·.name.toLower == "transaction_read_only")).all
      (·.current.display == "off"))
    return .space hooks.tablespaces actor.superuser

def Matches (s : State) (cmd : RelationAlteration) (o : Observation) : Prop :=
  match cmd.target,o with
  | .relation guarded _ n _, .relation hit => Agrees s n guarded hit
  | .allInTablespace src _ dst _, .space names su =>
    s.tablespaces.contains src = names.contains src ∧
    s.tablespaces.contains dst = names.contains dst ∧ s.superuser = su ∧
      (s.superuser = true → s.tablespaces.contains dst = true → s.writableSpaces.contains dst = true)
  | _,_ => False

def resolve (cmd : RelationAlteration) (o : Observation) : Option Outcome :=
  match cmd.target,o with
  | .relation guarded _ _ steps, .relation hit => first cmd.kind guarded hit steps
  | .allInTablespace src roles dst _, .space names su => move names su src dst roles
  | _,_ => none

structure Checked (source : String) (cmd : RelationAlteration) where
  observation : Observation
  supplied : observe? source cmd = some observation
  raw : ConstraintActions.relation cmd = none
  action : Prerequisites.Admissible cmd
  result : Outcome
  choice : resolve cmd observation = some result

theorem Checked.agrees (cert : Checked src c) (wf : legal s = true)
    (same : Matches s c cert.observation) :
    evaluate s c = expected s cert.result := by
  have choice := cert.choice
  cases target : c.target <;> cases obs : cert.observation <;>
    simp only [Matches,resolve,target,obs] at same choice <;> try contradiction
  · exact at_target s c wf cert.raw target same choice
  · obtain ⟨src,dst,rfl,priv⟩ := same
    apply at_space s c wf cert.raw target priv
    simpa only [move,src,dst] using choice

theorem Checked.skipped (cert : Checked src c) (wf : legal s = true)
    (same : Matches s c cert.observation) (success : cert.result = .skipped ∨ cert.result = .unchanged) :
    Transition s c s := by
  refine ⟨wf,cert.agrees wf same |>.trans ?_,wf,cert.action⟩
  rcases success with ok|ok <;> rw [ok] <;> rfl

theorem Checked.excludes (cert : Checked src c) (wf : legal s = true)
    (same : Matches s c cert.observation) (failure : cert.result = .rejected code) :
    ¬ ∃ after, Transition s c after := by
  have step := cert.agrees wf same
  rw [failure] at step
  exact noSuccessor (code := code) step

def inspect? (source : String) (cmd : RelationAlteration) : Option (Checked source cmd) := do
  let ⟨o,supplied⟩ ← (observe? source cmd).attach
  if raw : ConstraintActions.relation cmd = none then
    let ⟨ok⟩ ← Prerequisites.evidence cmd
    let ⟨result,choice⟩ ← (resolve cmd o).attach
    return ⟨o,supplied,raw,ok,result,choice⟩
  none

end Alter

namespace Settings
open RelationSettingsContract

structure Target where
  schema : Name
  name : Name
  kind : String
  owned : Bool
  leaf : Bool
  superuser : Bool
  permanent : Bool
  columns : List (Name × Nat)
  triggers : Option (List (Name × Bool)) := none
  rules : Option (List Name) := none
  deriving Repr, BEq

def lookup? (s : AState) (id : TruncateTarget) : Option (Option Target) := do
  let path := (id.schema.map List.singleton).getD s.searchPath
  guard (stable path && id.database.all (· == s.database) && path.all s.usableSchemas.contains &&
    s.closedNames.contains id.name)
  let some r := path.findSome? fun ns =>
    s.relations.find? (fun r => r.id.schema == ns && r.id.name == id.name)
    | return none
  guard (!r.systemProtected && (!s.superuser || r.owned))
  let permanent := s.relationships.any fun l => l.tables.any fun t => t.id == r.id && t.permanent
  return some ⟨r.id.schema,r.id.name,r.kind,r.owned,!r.hasChildren,s.superuser,permanent,
    r.columns.map (fun col => (col.name,col.ordinal)),none,none⟩

/-- The CREATE RULE and CREATE TRIGGER inventories can close the two sets
of switch names without providing any index or storage settings. Use only
an exact, agreeing target in both catalogs. -/
private def extend? (source : String) (s : AState) (t : Target) : Option Target := do
  let obj ← ((← (Lean.Json.parse source).toOption).getObj?).toOption
  guard (obj.contains "relationAlterState" && (obj.contains "triggerState" || obj.contains "ruleState"))
  guard (obj.toList.all fun (k,v) =>
    ["tables","relationAlterState","triggerState","ruleState"].contains k ||
    (k == "rawModeVariables" && v == Lean.Json.arr #[]))
  let ts ← (Advanced.parseCatalogJson source).toOption
  let [table] := ts | none
  guard (table.schema == some t.schema && table.name == t.name &&
    table.columns.map (·.name) == t.columns.map Prod.fst)
  let check := fun db path usable => db == s.database && path == s.searchPath &&
    usable == s.usableSchemas
  let triggers ← match ← (TriggerContract.decode source).toOption with
    | none => pure none
    | some env => do
      let [target] := env.targets | none
      guard (TriggerContract.legal ts env && check env.database env.searchPath env.usableSchemas &&
        target.schema == t.schema && target.name == t.name && !target.systemProtected &&
        target.kind == t.kind && !target.hasPartitions &&
        target.attributes.zipIdx.all (fun (n,i) => n.all (fun col => t.columns.lookup col == some (i+1))) &&
        env.triggers.all (fun trg => trg.schema == t.schema && trg.relation == t.name))
      pure (some (env.triggers.map fun trg => (trg.name,trg.internal)))
  let rules ← match ← (RuleContract.decode source).toOption with
    | none => pure none
    | some env => do
      let [target] := env.targets | none
      guard (RuleContract.legal ts env && check env.database env.searchPath env.usableSchemas &&
        target.schema == t.schema && target.name == t.name && target.kind == t.kind &&
        target.owned == t.owned && !target.systemProtected &&
        env.rules.all (fun rule => rule.schema == t.schema && rule.relation == t.name))
      pure (some (env.rules.map (·.name)))
  return {t with triggers, rules}

def observed? (source : String) (s : AState) (id : TruncateTarget) : Option (Option Target) := do
  let hit ← lookup? s id
  if isolated source "relationAlterState" then return hit
  return some (← extend? source s (← hit))

/-- Absent from the observation are the old statistics targets, storage,
compression, security flags, triggers, indexes and owned sequences. -/
structure Matches (t : Target) (r : Relation) : Prop where
  schema : r.schema = t.schema
  name : r.name = t.name
  kind : r.kind = t.kind
  owned : r.owned = t.owned
  unprotected : r.systemProtected = false
  leaf : t.leaf = true → r.hasChildren = false
  permanent : t.permanent = true → r.persistence = "p"
  /- Only a confirmed leaf can support a column-dependent action. Owner
  lookups never infer missing columns from the absence of a column list. -/
  columns : t.leaf = true → ∀ n, ((r.columns.find? (·.name == n)).map (·.ordinal)) = t.columns.lookup n
  triggers : ∀ xs, t.triggers = some xs → (r.triggers.map fun x => (x.name,x.internal)) = xs
  rules : ∀ ns, t.rules = some ns → r.rules.map (·.name) = ns

inductive Edit where
  | unchanged
  | rowSecurity (force enabled : Bool)
  | stats (name : Name) (ordinal : Nat) (value : Int)
  | reset (name : Name) (ordinal : Nat) (storage : Bool)
  | identity (code : String)
  | triggers (which : TriggerSelection) (enabled : EventEnable)
  | rule (name : Name) (enabled : EventEnable)
  deriving Repr, BEq

def Edit.patch (r : Relation) : Edit → Relation
  | .unchanged => r
  | .rowSecurity true enabled => {r with forceSecurity := enabled}
  | .rowSecurity false enabled => {r with rowSecurity := enabled}
  | .stats n _ value => match r.columns.find? (·.name == n) with
    | some col => updateColumn r {col with statistics := value}
    | none => r
  | .reset n _ storage => match r.columns.find? (·.name == n) with
    | some col => updateColumn r (if storage then {col with storage := col.defaultStorage}
        else {col with compression := ""})
    | none => r
  | .identity code => {r with identity := code, indexes := r.indexes.map fun i => {i with replica := false}}
  | .triggers sel enabled => {r with triggers := r.triggers.map fun trg =>
      if (RelationSettingsContract.selected trg sel) then {trg with mode := mode enabled} else trg}
  | .rule n enabled => {r with rules := r.rules.map fun rule =>
      if rule.name == n then {rule with mode := mode enabled} else rule}

def Edit.propagates : Edit → Bool
  | .reset .. => true
  | _ => false

inductive Result where
  | skipped | failed (e : Error) | edited (e : Edit)
  deriving Repr

def triggerResult (xs : List (Name × Bool)) (su : Bool) (sel : TriggerSelection)
    (m : EventEnable) : Result :=
  let hit := xs.filter fun (n,internal) => match sel with
    | .named k => n == k
    | .all => true
    | .user => !internal
  if (sel matches .named _) && hit.isEmpty then .failed .unknown
  else if !su && hit.any Prod.snd then .failed .privilege
  else .edited (.triggers sel m)

def ruleResult (xs : List Name) (n : Name) (m : EventEnable) : Result :=
  if xs.contains n then .edited (.rule n m) else .failed .unknown

private def plain (n : Name) := !["ctid","xmin","xmax","cmin","cmax","tableoid"].contains n

/-- The only persistence actions that may be stripped are SET LOGGED
on a known permanent relation. No nontrivial rewrite can be reordered. -/
inductive Steps (t : Target) : List RelationSetting → Result → Prop where
  | empty : Steps t [] (.edited .unchanged)
  | logged (permanent : t.permanent = true) (next : Steps t rest result) :
      Steps t (.logged true :: rest) result
  | oids : Steps t [.withoutOids] (.edited .unchanged)
  | security : Steps t [.rowSecurity force b] (.edited (.rowSecurity force b))
  | standard : Steps t [.replicaIdentity .standard] (.edited (.identity "d"))
  | full : Steps t [.replicaIdentity .full] (.edited (.identity "f"))
  | nothing : Steps t [.replicaIdentity .nothing] (.edited (.identity "n"))
  | user : Steps t [.trigger .user m] (.edited (.triggers .user m))
  | all (su : t.superuser = true) : Steps t [.trigger .all m] (.edited (.triggers .all m))
  | triggers (known : t.triggers = some rows) :
      Steps t [.trigger sel m] (triggerResult rows t.superuser sel m)
  | rules (known : t.rules = some rows) : Steps t [.rule n m] (ruleResult rows n m)
  | storage (ordinary : plain n = true) (found : t.columns.lookup n = some i) :
      Steps t [.storage n none] (.edited (.reset n i true))
  | compression (ordinary : plain n = true) (found : t.columns.lookup n = some i) :
      Steps t [.compression n none] (.edited (.reset n i false))
  | position : Steps t [.statistics (.numbered pos) v] (.failed .feature)
  | statistics (ordinary : plain n = true) (valid : -1 ≤ v) (found : t.columns.lookup n = some i) :
      Steps t [.statistics (.named n) v] (.edited (.stats n i (min v 10000)))
  | absent (ordinary : plain n = true) (missing : t.columns.lookup n = none)
      (action : (∃ v, a = .statistics (.named n) v ∧ -1 ≤ v) ∨
        (∃ v, a = .compression n v) ∨ (∃ v, a = .storage n v)) :
      Steps t [a] (.failed .column)

def steps? (t : Target) : (xs : List RelationSetting) → Option {r // Steps t xs r}
  | [] => some ⟨_,.empty⟩
  | .logged true :: rest => do
    if h : t.permanent then
      let next ← steps? t rest
      return ⟨_,.logged h next.property⟩
    else none
  | [.withoutOids] => some ⟨_,.oids⟩
  | [.rowSecurity ..] => some ⟨_,.security⟩
  | [.replicaIdentity .standard] => some ⟨_,.standard⟩
  | [.replicaIdentity .full] => some ⟨_,.full⟩
  | [.replicaIdentity .nothing] => some ⟨_,.nothing⟩
  | [.trigger .user _] => some ⟨_,.user⟩
  | [.trigger sel _] =>
    match known : t.triggers with
    | some _ => some ⟨_,.triggers known⟩
    | none =>
      match sel with
      | .all => if su : t.superuser then some ⟨_,.all su⟩ else none
      | _ => none
  | [.rule ..] =>
    match known : t.rules with
    | some _ => some ⟨_,.rules known⟩
    | none => none
  | [.statistics (.numbered _) _] => some ⟨_,.position⟩
  | [.statistics (.named n) v] =>
    if h : plain n then
      if ok : -1 ≤ v then
        match found : t.columns.lookup n with
        | none => some ⟨_,.absent h found (.inl ⟨_,rfl,ok⟩)⟩
        | some _ => some ⟨_,.statistics h ok found⟩
      else none
    else none
  | [.compression n strategy] =>
    if h : plain n then
      match found : t.columns.lookup n, strategy with
      | none, _ => some ⟨_,.absent h found (.inr (.inl ⟨_,rfl⟩))⟩
      | some _, none => some ⟨_,.compression h found⟩
      | _, _ => none
    else none
  | [.storage n strategy] =>
    if h : plain n then
      match found : t.columns.lookup n, strategy with
      | none, _ => some ⟨_,.absent h found (.inr (.inr ⟨_,rfl⟩))⟩
      | some _, none => some ⟨_,.storage h found⟩
      | _, _ => none
    else none
  | _ => none

/-- A relation owner may know nothing about children. Nonrecursive
settings on a heap still have an exact, local effect. -/
def localOnly (t : Target) (xs : List RelationSetting) := t.leaf || !xs.any recurse

theorem Steps.preparation {t : Target} {r : Relation} (h : Steps t xs result)
    (same : Matches t r) (heap : t.kind = "r") (localAction : localOnly t xs = true)
    (s : State) (c : AlterRelationSettings) : prepare s c r false xs = .ok false := by
  have kind := same.kind.trans heap
  have safe : r.hasChildren = false ∨ xs.any recurse = false := by
    simp [localOnly] at localAction
    simpa using localAction.imp_left same.leaf
  clear localAction
  induction h with
  | logged permanent _ ih =>
    have eq := same.permanent permanent
    have h := ih (by simpa [recurse] using safe)
    simp [prepare,kind,recurse,allowed,persistence,eq,h,Bind.bind,Except.bind,pure,Except.pure]
  | absent _ _ a =>
    rcases a with ⟨_,rfl,_⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
      simp [recurse] at safe <;> simp [prepare,kind,safe,allowed,recurse]
  | _ => simp [recurse] at safe <;> simp [prepare,kind,safe,allowed,recurse]

private def directAction : RelationSetting → Bool
  | .storage .. | .compression .. => false
  | _ => true

theorem Steps.no_index {t : Target} (h : Steps t xs result) (ok : result = .edited edit)
    (direct : edit.propagates = false) (r other : Relation) : propagateIndex r xs other false = other := by
  have plain : xs.all directAction = true := by
    induction h <;> simp_all [directAction,Edit.propagates] <;> grind
  clear h
  induction xs with
  | nil => simp [propagateIndex]; split <;> first | rfl | (split <;> rfl)
  | cons a rest ih =>
    simp only [List.all_cons,Bool.and_eq_true] at plain
    obtain ⟨head,tail⟩ := plain
    have back := ih tail
    cases a <;> try contradiction
    all_goals simp [propagateIndex] at back ⊢ <;> exact back

def Result.action (r : Relation) : Result → Except Error Relation
  | .skipped => .ok r
  | .failed e => .error e
  | .edited e => .ok (e.patch r)

theorem Steps.action {t : Target} {r : Relation} (h : Steps t xs result)
    (same : Matches t r) (heap : t.kind = "r") (safe : localOnly t xs = true)
    (s : State) (su : s.superuser = t.superuser) :
    xs.foldlM (applyOne s) r = result.action r := by
  have kind := same.kind.trans heap
  induction h with
  | empty => rfl
  | logged permanent _ ih =>
    have eq := same.permanent permanent
    have step : applyOne s r (.logged true) = .ok r := by
      simp [applyOne,persistence,eq,Bind.bind,Except.bind,pure,Except.pure]
      rw [← eq]
    have rest := ih (by simpa [localOnly,recurse] using safe)
    simp only [List.foldlM_cons,step,Bind.bind,Except.bind,rest]
  | oids => rfl
  | @security force _ => cases force <;> rfl
  | standard | full | nothing => rfl
  | all admin =>
    simp [List.foldlM_cons,applyOne,selected,su,admin,Result.action,Edit.patch,Bind.bind,Except.bind] <;> rfl
  | user =>
    have noInternal : ((r.triggers.filter fun t => !t.internal).any (·.internal)) = false := by
      simp
    simp [List.foldlM_cons,applyOne,selected,noInternal,Result.action,Edit.patch,Bind.bind,Except.bind] <;> rfl
  | @triggers rows sel m known =>
    rw [← same.triggers rows known]
    cases sel <;>
      simp [List.foldlM_cons,applyOne,triggerResult,selected,List.filter_map,Function.comp_def,
        su,Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw,pure,Except.pure] <;>
      (repeat' split) <;> simp_all [Result.action,Edit.patch,selected]
  | @rules rows n m known =>
    rw [← same.rules rows known]
    simp [List.foldlM_cons,applyOne,ruleResult,
      Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw,pure,Except.pure]
    (repeat' split) <;> simp_all [Result.action,Edit.patch]
  | @storage n i ordinary found | @compression n i ordinary found =>
    have leaf : t.leaf = true := by simpa [localOnly,recurse] using safe
    obtain ⟨col,known,eq⟩ := Option.map_eq_some_iff.mp ((same.columns leaf n).trans found)
    simp [List.foldlM_cons,applyOne,findColumn,known,Result.action,Bind.bind,
      Except.bind,pure,Except.pure,Edit.patch,plain] at * <;> grind
  | position => simp [List.foldlM_cons,applyOne,kind,Result.action,Bind.bind,Except.bind]; rfl
  | @absent n _ ordinary missing a =>
    have leaf : t.leaf = true := by
      rcases a with ⟨_,rfl,_⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simpa [localOnly,recurse] using safe
    have miss := (same.columns leaf n).trans missing
    simp only [Option.map_eq_none_iff] at miss
    rcases a with ⟨v,rfl,vok⟩ | ⟨v,rfl⟩ | ⟨v,rfl⟩ <;>
      simp [List.foldlM_cons,applyOne,kind,findColumn,miss,plain,Result.action,Bind.bind,
        Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at * <;> grind
  | @statistics n v i ordinary valid found =>
    have leaf : t.leaf = true := by simpa [localOnly,recurse] using safe
    obtain ⟨col,known,eq⟩ := Option.map_eq_some_iff.mp ((same.columns leaf n).trans found)
    have neg : ¬v < -1 := by omega
    simp [List.foldlM_cons,applyOne,kind,findColumn,known,neg,Result.action,Bind.bind,
      Except.bind,pure,Except.pure,Edit.patch,plain] at * <;> grind

inductive Decision (c : AlterRelationSettings) : Option Target → Result → Prop where
  | missing : Decision c none (if c.ifExists then .skipped else .failed .missing)
  | unauthorized (denied : t.owned = false) :
      Decision c (some t) (.failed .privilege)
  | wrongKind (owns : t.owned = true) (wrong : accepts c.kind t.kind = false) :
      Decision c (some t) (.failed .kind)
  | wrongAction (owns : t.owned = true) (kind : accepts c.kind t.kind = true)
      (action : c.settings = a :: rest) (wrong : (allowed a).contains t.kind = false) :
      Decision c (some t) (.failed .kind)
  | heap (owns : t.owned = true) (kind : accepts c.kind t.kind = true)
      (table : t.kind = "r") (localAction : localOnly t c.settings = true) (h : Steps t c.settings result) :
      Decision c (some t) result

def decide? (c : AlterRelationSettings) : (hit : Option Target) → Option {r // Decision c hit r}
  | none => some ⟨_,.missing⟩
  | some t => do
    if owns : t.owned then
      if kind : accepts c.kind t.kind then
        match actions : c.settings with
        | [] => none
        | a :: _ =>
          if wrong : (allowed a).contains t.kind = false then
            return ⟨_,.wrongAction owns kind actions wrong⟩
          if table : t.kind = "r" then
            if localAction : localOnly t c.settings then
              let d ← steps? t c.settings
              return ⟨_,.heap owns kind table localAction d.property⟩
          none
      else return ⟨_,.wrongKind owns (Bool.eq_false_iff.mpr kind)⟩
    else return ⟨_,.unauthorized (Bool.eq_false_iff.mpr owns)⟩

def target (s : State) (c : AlterRelationSettings) : Option Relation :=
  ((c.relation.schema.map List.singleton).getD s.searchPath).findSome? fun ns =>
    s.relations.find? fun r => r.name == c.relation.name && r.schema == ns

def visible (s : State) (c : AlterRelationSettings) : Bool :=
  c.relation.database.all (· == s.database) && c.relation.schema.all s.usableSchemas.contains &&
    s.closedNames.contains c.relation.name && !c.settings.isEmpty

def Agrees (s : State) (c : AlterRelationSettings) : Option Target → Prop
  | none => target s c = none
  | some t => ∃ r, target s c = some r ∧ Matches t r ∧ s.superuser = t.superuser

theorem vacant_agrees (ns : TableNamespace.State) (s : State) (c : AlterRelationSettings)
    (absent : vacant ns c.relation.schema c.relation.name = true) (path : s.searchPath = ns.searchPath)
    (complete : ∀ r ∈ s.relations, r.schema ∈ ns.searchPath → (r.schema,r.name) ∈ ns.relations) :
    Agrees s c none := by
  simp only [Agrees,target,path]
  apply no_row ns c.relation.schema c.relation.name absent
  intro k visible r found
  have check := List.find?_some found
  obtain ⟨name,schema⟩ := Bool.and_eq_true_iff.mp check
  rw [← eq_of_beq name,← eq_of_beq schema]
  exact complete r (List.mem_of_find?_eq_some found) ((eq_of_beq schema).symm ▸ visible)

/-- The entire post-state is determined as an update of the input, with
no guessed previous statistics value, trigger mode or security bit. -/
def expected (s : State) (c : AlterRelationSettings) (hit : Option Target) : Result → Except Error State
  | .skipped => .ok s
  | .failed e => .error e
  | .edited e => match hit,target s c with
    | some t,some r => .ok {s with relations := s.relations.map (fun other =>
        if other.name == t.name && other.schema == t.schema then e.patch r
        else if e.propagates then propagateIndex (e.patch r) c.settings other false else other)}
    | _,_ => .error .outside

theorem Steps.not_skipped {t : Target} (h : Steps t xs result) : result ≠ .skipped := by
  induction h <;> simp_all [ruleResult,triggerResult] <;> repeat' first | contradiction | split | (simp; done)

theorem agrees (s : State) (c : AlterRelationSettings) (ord : invalidOrdinal c = false)
    (ready : visible s c = true) (same : Agrees s c hit) (d : Decision c hit result) :
    change s c = expected s c hit result := by
  unfold visible at ready
  simp only [change,ord,Bool.false_eq_true,↓reduceIte,applySettings,ready]
  cases d with
  | missing =>
    change target s c = none at same
    unfold target at same
    cases c.ifExists <;> simp [same,expected] <;> rfl
  | unauthorized denied =>
    obtain ⟨r,found,eq,su⟩ := same
    unfold target at found
    simp [found,eq.owned,denied,expected] <;> rfl
  | wrongKind owns wrong =>
    obtain ⟨r,found,eq,su⟩ := same
    unfold target at found
    simp [found,eq.owned,owns,eq.unprotected,eq.kind,wrong,expected] <;> rfl
  | wrongAction owns kind action wrong =>
    obtain ⟨r,found,eq,su⟩ := same
    unfold target at found
    simp at wrong
    simp [found,eq.owned,owns,eq.unprotected,eq.kind,kind,expected,action,prepare,wrong] <;> rfl
  | heap owns kind table localAction steps =>
    obtain ⟨r,found,eq,su⟩ := same
    unfold target at found
    have prepared := steps.preparation eq table localAction s c
    have performed := steps.action eq table localAction s su
    have ok := steps.not_skipped
    cases result with
    | skipped => contradiction
    | failed _ =>
      simp [found,eq.owned,owns,eq.unprotected,eq.kind,kind,prepared,performed,expected,
        Result.action,Bind.bind,Except.bind]
    | edited e =>
      cases prop : e.propagates with
      | false =>
        have unaltered := steps.no_index rfl prop (e.patch r)
        simp [found,eq.owned,owns,eq.unprotected,eq.kind,kind,prepared,performed,expected,
          target,Result.action,eq.name,eq.schema,Bind.bind,Except.bind,prop,unaltered] <;> rfl
      | true =>
        simp [found,eq.owned,owns,eq.unprotected,eq.kind,kind,prepared,performed,expected,
          target,Result.action,eq.name,eq.schema,Bind.bind,Except.bind,prop] <;> rfl

def ownerTarget (r : RelationOwnerLookup.Hit) : Target :=
  ⟨r.schema,r.name,r.kind,r.owned,false,r.superuser,false,[],none,none⟩

inductive Observed (src : String) (id : TruncateTarget) : Option Target → Prop where
  | owners (o : ObjectOwnerContract.State) (supplied : RelationOwnerLookup.inventory? src = some o)
      (found : RelationOwnerLookup.lookup? o id.database id.schema id.name = some hit) :
      Observed src id (hit.map ownerTarget)
  | relation (s : AState) (supplied : RelationAlterContract.decode src = .ok (some s))
      (legal : RelationAlterContract.legal s = true) (found : observed? src s id = some hit) :
      Observed src id hit
  | names (s : TableNamespace.State) (supplied : DDLContract.SchemaCreate.namesOnly? src = some s)
      (localDatabase : id.database = none) (missing : vacant s id.schema id.name = true) :
      Observed src id none

structure Checked (src : String) (c : AlterRelationSettings) where
  hit : Option Target
  observed : Observed src c.relation hit
  ordinal : invalidOrdinal c = false
  result : Result
  proof : Decision c hit result

def inspect? (src : String) (c : AlterRelationSettings) : Option (Checked src c) := do
  guard (!c.settings.isEmpty)
  if ordinal : invalidOrdinal c = false then
    if let some ⟨o,supplied⟩ := (RelationOwnerLookup.inventory? src).attach then
      let id := c.relation
      let ⟨hit,found⟩ ← (RelationOwnerLookup.lookup? o id.database id.schema id.name).attach
      let d ← decide? c (hit.map ownerTarget)
      return ⟨_,.owners o supplied found,ordinal,d.val,d.property⟩
    match supplied : DDLContract.SchemaCreate.namesOnly? src with
    | some s =>
      if db : c.relation.database = none then
        if missing : vacant s c.relation.schema c.relation.name then
          return ⟨none,.names s supplied db missing,ordinal,_,.missing⟩
      none
    | none =>
      match supplied : RelationAlterContract.decode src with
      | .ok (some s) =>
        if legal : RelationAlterContract.legal s then
          let ⟨hit,observed⟩ ← (observed? src s c.relation).attach
          let d ← decide? c hit
          return ⟨hit,.relation s supplied legal observed,ordinal,d.val,d.property⟩
        none
      | _ => none
  else none

theorem Checked.excludes (cert : Checked src c) (ready : visible s c = true)
    (same : Agrees s c cert.hit) (failure : cert.result = .failed e) :
    ¬ Nonempty (Certificate (some s) c) := by
  have step := agrees s c cert.ordinal ready same cert.proof
  rw [failure] at step
  exact no_certificate_of_failure (why := e) step

end Settings
end SQLean.RelationLookup
