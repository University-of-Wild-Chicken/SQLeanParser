import SQLean.MaintenanceContract.Spec

namespace SQLean.MaintenanceContract.Indexes
open Advanced PrivilegeContract

def profileName := "sqlean-pg16-index-maintenance-v0.1"

structure Entry where
  schema : Name
  name : Name
  table : Name
  clustered : Bool
  valid : Bool
  clusterableMethod : Bool
  hasPredicate : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure Registry where
  superuser : Bool
  indexes : List Entry
  deriving Repr, BEq, DecidableEq, Inhabited

def tableId (e : Entry) : ObjectId := ⟨.table,e.table,some e.schema⟩

def layout (s : State) (r : Registry) : Bool :=
  wellFormed s && (r.indexes.map (fun i => (i.schema,i.name))).Nodup &&
    ((r.indexes.filter Entry.clustered).map tableId).Nodup &&
    r.indexes.all (fun e => nameOK e.name && s.objects.any (fun o => o.id == tableId e) &&
      s.objects.all (fun o => ![PrivilegeObjectKind.table,.sequence].contains o.id.kind ||
        o.id.name != e.name || o.id.schema != some e.schema))

structure Flags where
  verbose : Bool := false
  concurrently : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

def flags (cluster : Bool) (opts : List MaintenanceOption) : Except OptionError Flags :=
  opts.foldlM (init := {}) fun f o => do
    if o.name == "verbose" then return {f with verbose := ← boolean o.value}
    if !cluster && o.name == "concurrently" then return {f with concurrently := ← boolean o.value}
    if !cluster && o.name == "tablespace" then throw .unregistered
    throw .syntax

def permits (s : State) (r : Registry) (o : Object) := r.superuser || o.owner == s.currentUser

inductive Class where | relation (id : ObjectId) | index (entry : Entry)
  deriving Repr, BEq, DecidableEq

/-- Relations and indexes compete in the same pg_class namespace. -/
def lookup (s : State) (r : Registry) (ref : ConstraintRef) : Option Class := do
  guard (ref.database.all (· == s.database) && ref.schema.all s.usableSchemas.contains)
  let path := ref.schema.map (fun n => [n]) |>.getD s.searchPath
  let ids := (s.objects.filter (fun o => [PrivilegeObjectKind.table,.sequence].contains o.id.kind && o.id.name == ref.name)).map
    (fun o => (o.id.schema,Class.relation o.id))
  let indexes := (r.indexes.filter (·.name == ref.name)).map (fun i => (some i.schema,Class.index i))
  let found := ids ++ indexes
  let ns ← path.find? (fun n => found.any (fun row => row.1 == some n))
  let [(_,v)] := found.filter (fun row => row.1 == some ns) | none
  return v

def own (s : State) (r : Registry) (id : ObjectId) : Bool :=
  s.objects.any fun o => o.id == id && permits s r o

inductive Error where
  | gap | absentClusterIndex | wrongIndex | unsuitable | transaction | aborted | otherDatabase
  | option (e : OptionError)
  deriving Repr, BEq, DecidableEq

structure Result where
  flags : Flags
  after : Registry
  /-- Indexes in the supplied ordinary user-table projection. -/
  selected : List Entry
  deriving Repr, BEq, DecidableEq, Inhabited

def setting (s : State) (reg : Registry) (session : Phase) : IndexMaintenance → Except Error Result
  | .cluster opts none => do
    let f ← (flags true opts).mapError .option
    unless session == .idle do throw .transaction
    let selected := reg.indexes.filter (fun e => e.clustered && own s reg (tableId e))
    unless selected.all (fun e => e.valid && e.clusterableMethod && !e.hasPredicate) do throw .unsuitable
    return ⟨f,reg,selected⟩
  | .cluster opts (some (ref, index)) => do
    let f ← (flags true opts).mapError .option
    let some (.relation t) := lookup s reg ref | throw .gap
    unless t.kind == .table && own s reg t do throw .gap
    let e ← match index with
      | some n => do
        let some e := reg.indexes.find? (fun e => some e.schema == t.schema && e.name == n) | throw .gap
        unless tableId e == t do throw .wrongIndex
        pure e
      | none => do
        let some e := reg.indexes.find? (fun e => tableId e == t && e.clustered) | throw .absentClusterIndex
        pure e
    unless e.valid && e.clusterableMethod && !e.hasPredicate do throw .unsuitable
    let changed := reg.indexes.map (fun x => if tableId x == t then {x with clustered := x == e} else x)
    return ⟨f,{reg with indexes := changed},[e]⟩
  | .reindex opts target => do
    let f ← (flags false opts).mapError .option
    if f.concurrently && session != .idle then throw .transaction
    let selected ← match target with
      | .index ref => do
        let some (.index e) := lookup s reg ref | throw .gap
        unless own s reg (tableId e) && e.valid do throw .gap
        pure [e]
      | .table ref => do
        let some (.relation t) := lookup s reg ref | throw .gap
        unless t.kind == .table && own s reg t do throw .gap
        pure (reg.indexes.filter (fun e => tableId e == t))
      | .schema n => do
        unless session == .idle do throw .transaction
        unless own s reg ⟨.schema,n,none⟩ do throw .gap
        pure (reg.indexes.filter (·.schema == n))
      | .database sys db => do
        unless session == .idle do throw .transaction
        if sys && f.concurrently then throw .unsuitable
        unless db.all (· == s.database) do throw .otherDatabase
        unless own s reg ⟨.database,s.database,none⟩ do throw .gap
        pure (if sys then [] else reg.indexes)
    unless selected.all Entry.valid do throw .gap
    return ⟨f,reg,selected⟩

structure Certificate (state : Option State) (indexes : Option Registry) (phase : Phase) (cmd : IndexMaintenance) where
  catalog : State
  before : Registry
  result : Result
  supplied : state = some catalog ∧ indexes = some before
  usable : phase ≠ .failed
  wellFormed : layout catalog before = true
  transition : setting catalog before phase cmd = .ok result
  postcondition : layout catalog result.after = true

end SQLean.MaintenanceContract.Indexes
