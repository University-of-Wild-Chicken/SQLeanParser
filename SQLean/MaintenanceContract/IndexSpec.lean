import SQLean.MaintenanceContract.Spec
import SQLean.InitialCatalog.Relations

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
  | gap | absentRelation | absentSchema | absentClusterIndex | wrongIndex | unsuitable | transaction | aborted | otherDatabase
  | option (e : OptionError)
  deriving Repr, BEq, DecidableEq

structure Result where
  flags : Flags
  after : Registry
  /-- Indexes in the supplied ordinary user-table projection. -/
  selected : List Entry
  deriving Repr, BEq, DecidableEq, Inhabited

private def ordinary (ns : Name) : Bool :=
  !ns.startsWith "pg_" && ns != "information_schema"

/-- A missing object is conclusive only in the complete projection of
ordinary tables and indexes. Preserve the open scope for system objects,
inaccessible namespaces, cross-database names and existing sequences. -/
private def missing (s : State) (ref : ConstraintRef) : Error := Id.run do
  if !ref.database.all (· == s.database) || !nameOK ref.name then return .gap
  if let some ns := ref.schema then
    if !ordinary ns || !nameOK ns then return .gap
    if !s.namespaces.contains ns then return .absentSchema
    if !s.usableSchemas.contains ns then return .gap
  else if InitialCatalog.relationNames.contains ref.name ||
      !s.searchPath.all (fun ns => ns == "pg_catalog" || ordinary ns) then return .gap
  return .absentRelation

private def tableTarget (s : State) (reg : Registry) (ref : ConstraintRef) : Except Error ObjectId :=
  match lookup s reg ref with
  | none => .error (missing s ref)
  | some (.index _) => .error .wrongIndex
  | some (.relation t) =>
    if t.kind == .table && own s reg t then .ok t else .error .gap

private def indexTarget (s : State) (reg : Registry) (ref : ConstraintRef) : Except Error Entry :=
  match lookup s reg ref with
  | none => .error (missing s ref)
  | some (.relation t) => .error (if t.kind == .table then .wrongIndex else .gap)
  | some (.index e) =>
    if own s reg (tableId e) && e.valid then .ok e else .error .gap

inductive Conflict where
  | tableName (ref : ConstraintRef)
  | concurrentSystem
  deriving Repr, BEq

/-- An index and its own table cannot occupy the same pg_class name.
System catalogs cannot be rebuilt concurrently. Check flag syntax first. -/
def conflict : IndexMaintenance → Option Conflict
  | .cluster opts (some (t,some n)) =>
    if (flags true opts).isOk && n == t.name then some (.tableName t) else none
  | .reindex opts (.database true _) =>
    if (flags false opts).toOption.any (·.concurrently) then some .concurrentSystem else none
  | _ => none

private def firstFailure (s : State) (reg : Registry) (session : Phase) : Conflict → Error
  | .tableName t =>
    match tableTarget s reg t with
    | .error e => e
    | .ok _ => .wrongIndex
  | .concurrentSystem => if session == .idle then .unsuitable else .transaction

private def selectTargets (s : State) (reg : Registry) (session : Phase) : IndexMaintenance → Except Error Result
  | .cluster opts none => do
    let f ← (flags true opts).mapError .option
    unless session == .idle do throw .transaction
    let selected := reg.indexes.filter (fun e => e.clustered && own s reg (tableId e))
    unless selected.all (fun e => e.valid && e.clusterableMethod && !e.hasPredicate) do throw .unsuitable
    return ⟨f,reg,selected⟩
  | .cluster opts (some (ref, index)) => do
    let f ← (flags true opts).mapError .option
    let t ← tableTarget s reg ref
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
        pure [← indexTarget s reg ref]
      | .table ref => do
        let t ← tableTarget s reg ref
        pure (reg.indexes.filter (fun e => tableId e == t))
      | .schema n => do
        unless session == .idle do throw .transaction
        if ordinary n && nameOK n && !s.namespaces.contains n then throw .absentSchema
        unless own s reg ⟨.schema,n,none⟩ do throw .gap
        pure (reg.indexes.filter (·.schema == n))
      | .database sys db => do
        unless session == .idle do throw .transaction
        unless db.all (· == s.database) do throw .otherDatabase
        unless own s reg ⟨.database,s.database,none⟩ do throw .gap
        pure (if sys then [] else reg.indexes)
    unless selected.all Entry.valid do throw .gap
    return ⟨f,reg,selected⟩

def setting (s : State) (reg : Registry) (session : Phase) (cmd : IndexMaintenance) : Except Error Result :=
  match conflict cmd with
  | some why => .error (firstFailure s reg session why)
  | none => selectTargets s reg session cmd

structure Certificate (state : Option State) (indexes : Option Registry) (phase : Phase) (cmd : IndexMaintenance) where
  catalog : State
  before : Registry
  result : Result
  supplied : state = some catalog ∧ indexes = some before
  usable : phase ≠ .failed
  wellFormed : layout catalog before = true
  transition : setting catalog before phase cmd = .ok result
  postcondition : layout catalog result.after = true

theorem noCertificate {cmd why} (h : conflict cmd = some why) (catalog indexes session) :
    ¬ Nonempty (Certificate catalog indexes session cmd) := by
  rintro ⟨cert⟩
  have checked := cert.transition
  simp [setting,h] at checked

/-- Even a table without indexes must resolve in pg_class. A broad
database or schema rebuild does not name an individual relation. -/
def requiredRelation? : IndexMaintenance → Option ConstraintRef
  | .cluster _ (some (ref,_)) | .reindex _ (.index ref) | .reindex _ (.table ref) => some ref
  | _ => none

theorem lookupRequired {s reg ref session cmd}
    (cert : Certificate (some s) (some reg) session cmd)
    (required : requiredRelation? cmd = some ref) :
    lookup s reg ref ≠ none := by
  intro missing
  have selected := cert.transition
  rw [← Option.some.inj cert.supplied.1, ← Option.some.inj cert.supplied.2] at selected
  cases problem : conflict cmd with
  | some why => exact noCertificate problem _ _ _ ⟨cert⟩
  | none =>
    simp only [setting,problem] at selected
    cases cmd with
    | cluster opts rel =>
      obtain _ | ⟨r,idx⟩ := rel
      · contradiction
      have eq : r = ref := Option.some.inj required
      subst r
      cases h : flags true opts <;>
        simp [selectTargets,h,tableTarget,missing,Bind.bind,Except.bind,Except.mapError] at selected
    | reindex opts target =>
      cases target with
      | database | schema => contradiction
      | index r | table r =>
        have eq : r = ref := Option.some.inj required
        subst r
        cases h : flags false opts <;>
          simp [selectTargets,h,tableTarget,indexTarget,missing,Bind.bind,Except.bind,Except.mapError] at selected
        repeat' first | contradiction | split at selected

end SQLean.MaintenanceContract.Indexes
