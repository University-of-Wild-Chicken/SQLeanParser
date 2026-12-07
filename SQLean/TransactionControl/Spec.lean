import SQLean.SelectContract.Spec

namespace SQLean.TransactionControlContract
open Advanced SelectContract

def profileName := "sqlean-pg16-transaction-control-v0.1"

inductive Phase where | idle | active | failed deriving Repr, BEq, DecidableEq
inductive Privilege where | select | insert | update | delete | truncate deriving Repr, BEq, DecidableEq
inductive ConstraintKind where | check | foreignKey | unique | primaryKey | exclusion | trigger deriving Repr, BEq, DecidableEq

structure TableId where
  schema : Name
  name : Name
  deriving Repr, BEq, DecidableEq

inductive OtherKind where
  | index | sequence | materializedView | composite | foreignTable | partitionedTable | view
  deriving Repr, BEq, DecidableEq

structure OtherRelation where
  id : TableId
  kind : OtherKind
  deriving Repr, BEq, DecidableEq

structure TableAccess where
  id : TableId
  privileges : List Privilege
  held : List TableLockMode
  others : List TableLockMode
  deriving Repr, BEq, DecidableEq

structure Timing where
  table : TableId
  name : Name
  kind : ConstraintKind
  deferrable : Bool
  initiallyDeferred : Bool
  deferred : Bool
  pending : Bool
  deriving Repr, BEq, DecidableEq

structure State where
  transaction : Phase
  database : Name
  schemas : List Name
  searchPath : List Name
  relations : List TableAccess
  constraints : List Timing
  otherRelations : List OtherRelation := []
  unusableSchemas : List Name := []
  deriving Repr, BEq, DecidableEq

def allowed (o : TableAccess) (m : TableLockMode) : Bool :=
  o.privileges.any fun
    | .update | .delete | .truncate => true
    | .select => m == .accessShare
    | .insert => [.accessShare, .rowShare, .rowExclusive].contains m

/-- PostgreSQL 16 LockConflicts for standard heavyweight relation locks. -/
def conflicts (m other : TableLockMode) : Bool :=
  match m with
  | .accessShare => other == .accessExclusive
  | .rowShare => [.exclusive, .accessExclusive].contains other
  | .rowExclusive => [.share, .shareRowExclusive, .exclusive, .accessExclusive].contains other
  | .shareUpdateExclusive => [.shareUpdateExclusive, .share, .shareRowExclusive, .exclusive, .accessExclusive].contains other
  | .share => [.rowExclusive, .shareUpdateExclusive, .shareRowExclusive, .exclusive, .accessExclusive].contains other
  | .shareRowExclusive => ![.accessShare, .rowShare].contains other
  | .exclusive => other != .accessShare
  | .accessExclusive => true

def exactName (s : String) := !s.isEmpty && s.utf8ByteSize ≤ 63 && !s.contains (Char.ofNat 0)

def consistent (catalog : Catalog) (s : State) : Bool :=
  let ids := s.relations.map (·.id)
  let catalogIds := catalog.filterMap (fun t => t.schema.map (fun n => TableId.mk n t.name))
  let others := s.otherRelations.map (·.id)
  let namedKeys := catalog.all fun t => t.namedKeys.all fun k =>
    let id : TableId := ⟨t.schema.getD "", t.name⟩
    s.constraints.any (fun c => c.table == id && c.name == k.1 && [.primaryKey, .unique].contains c.kind) &&
      s.otherRelations.any (fun o => o.kind == .index && o.id == ⟨id.schema,k.1⟩)
  namedKeys && (ids ++ others).Nodup && others.all (fun o => s.schemas.contains o.schema && exactName o.name) &&
  exactName s.database && s.schemas.all exactName && s.schemas.Nodup && s.searchPath.Nodup &&
  s.unusableSchemas.Nodup && s.unusableSchemas.all s.schemas.contains && s.searchPath.all (fun n => !s.unusableSchemas.contains n) &&
  s.searchPath.all s.schemas.contains && ids.Nodup && catalogIds.length == catalog.length && catalogIds.Nodup &&
  catalogIds.all ids.contains && ids.all catalogIds.contains &&
  s.relations.all (fun o => exactName o.id.name && s.schemas.contains o.id.schema && o.held.Nodup && o.others.Nodup &&
    (s.transaction != .idle || o.held.isEmpty) && o.held.all (fun m => !o.others.any (conflicts m))) &&
  (s.constraints.map (fun c => (c.table, c.name))).Nodup &&
  s.constraints.all (fun c => exactName c.name && ids.contains c.table &&
    (!c.deferrable || c.kind != .check) && (c.deferrable || (!c.initiallyDeferred && !c.deferred)) &&
    (!c.pending || c.deferred) && (s.transaction != .idle || (!c.pending && c.deferred == c.initiallyDeferred)))

def relationId (s : State) (r : TruncateTarget) : Option TableId := do
  let ns ← ((r.schema.map (fun n => [n])).getD s.searchPath).find? fun n =>
    s.relations.any (fun t => t.id == ⟨n,r.name⟩) || s.otherRelations.any (fun o => o.id == ⟨n,r.name⟩)
  return ⟨ns, r.name⟩

def resolveTable (s : State) (r : TruncateTarget) : Option TableAccess := do
  let id ← relationId s r
  s.relations.find? (fun t => t.id == id)

def ordinaryConstraints (s : State) := !s.otherRelations.any (fun o => [.partitionedTable, .foreignTable].contains o.kind)

/-- Non-unique constraint names select *all* matches in the first namespace
which contains one, including nondeferrable matches. -/
def resolveConstraints (s : State) (r : ConstraintRef) : List Timing :=
  let candidates := (r.schema.map (fun n => [n])).getD s.searchPath
  ((candidates.map fun n => s.constraints.filter (fun c => c.table.schema == n && c.name == r.name)).find? (!·.isEmpty)).getD []

inductive LockBindings (s : State) (mode : TableLockMode) : List TruncateTarget → List TableId → Prop where
  | nil : LockBindings s mode [] []
  | cons (database : t.database.all (· == s.database) = true) (schemaKnown : t.schema.all s.schemas.contains = true)
      (usage : t.schema.any s.unusableSchemas.contains = false)
      (bound : resolveTable s t = some o) (acl : allowed o mode = true)
      (free : o.others.any (conflicts mode) = false) (tail : LockBindings s mode ts ids) :
      LockBindings s mode (t :: ts) (o.id :: ids)

inductive ConstraintBindings (s : State) (defer : Bool) : List ConstraintRef → List Timing → Prop where
  | nil : ConstraintBindings s defer [] []
  | cons (database : r.database.all (· == s.database) = true) (schemaKnown : r.schema.all s.schemas.contains = true)
      (usage : r.schema.any s.unusableSchemas.contains = false)
      (bound : resolveConstraints s r = xs) (found : xs ≠ [])
      (eligible : defer = false ∨ xs.all (·.deferrable) = true)
      (tail : ConstraintBindings s defer rs more) : ConstraintBindings s defer (r :: rs) (xs ++ more)

inductive Chosen (s : State) (defer : Bool) : Option (ConstraintRef × List ConstraintRef) → List Timing → Prop where
  | all : Chosen s defer none s.constraints
  | named (binding : ConstraintBindings s defer (first :: rest) targets) : Chosen s defer (some (first,rest)) targets

def locked (s : State) (ids : List TableId) (m : TableLockMode) : State :=
  {s with relations := s.relations.map fun t =>
    if ids.contains t.id && !t.held.contains m then {t with held := t.held ++ [m]} else t}

def changed (s : State) (targets : List Timing) (defer : Bool) : State :=
  if s.transaction == .idle then s else
  {s with constraints := s.constraints.map fun c =>
    if targets.contains c && c.deferrable then {c with deferred := defer} else c}

inductive Transition (s : State) : Advanced.TransactionControl → State → List OutputColumn → Prop where
  | lock (live : s.transaction = .active) (resolved : LockBindings s mode (first :: rest) ids) :
      Transition s (.lockTable first rest mode nowait) (locked s ids mode) []
  | set (live : s.transaction ≠ .failed) (covered : ordinaryConstraints s = true) (resolved : Chosen s defer names targets)
      (canApply : defer = true ∨ targets.all (!·.pending) = true) :
      Transition s (.setConstraints names defer) (changed s targets defer) []

structure Certificate (catalog : Catalog) (supplied : Option State) (cmd : Advanced.TransactionControl) where
  before : State
  given : supplied = some before
  validBefore : consistent catalog before = true
  after : State
  transition : Transition before cmd after []
  validAfter : consistent catalog after = true

end SQLean.TransactionControlContract
