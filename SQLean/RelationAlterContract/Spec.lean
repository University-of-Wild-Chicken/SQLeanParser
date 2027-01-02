import SQLean.RelationSettingsContract.Spec
import SQLean.ForeignContract.Spec
import SQLean.TypeDefinitionContract.Spec

namespace SQLean.RelationAlterContract
open Advanced
abbrev TypeId := TypeDefinitionContract.Id
abbrev Options := ForeignContract.Options

def profileName := "sqlean-pg16-relation-alterations-v0.1"

structure Attribute where
  name : Name
  type : Name
  ordinal : Nat
  notNull : Bool
  identity : String
  generated : String
  defaultSql : Option String
  options : Options
  foreignOptions : Options
  deriving Repr, BEq, DecidableEq, Inhabited

structure Check where
  name : Name
  kind : String
  validated : Bool
  deferrable : Bool
  deferred : Bool
  independent : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure Relation where
  id : TypeId
  kind : String
  owned : Bool
  systemProtected : Bool
  hasChildren : Bool
  empty : Bool
  physicalSlots : Nat
  columns : List Attribute
  constraints : List Check
  options : Options
  toastOptions : Option Options
  foreignOptions : Options
  foreignValidatorAbsent : Bool
  tablespace : Name
  accessMethod : Option Name
  deriving Repr, BEq, DecidableEq, Inhabited

structure PhysicalField where
  name : Name
  typeOid : Nat
  modifier : Int
  collation : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

structure InheritanceField extends PhysicalField where
  inheritanceCount : Nat
  isLocal : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure TableLinks where
  id : TypeId
  parents : List TypeId
  ofType : Option TypeId
  permanent : Bool
  partition : Bool
  transitionTrigger : Bool
  fields : List InheritanceField
  deriving Repr, BEq, DecidableEq, Inhabited

structure CompositeType where
  id : TypeId
  freestanding : Bool
  usable : Bool
  fields : List PhysicalField
  deriving Repr, BEq, DecidableEq, Inhabited

structure ClusterIndex where
  id : TypeId
  table : TypeId
  clusterable : Bool
  partialIndex : Bool
  valid : Bool
  clustered : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Extra facts for isolated heap edits. Each independent heap has an
exact owner and no unlisted dependent objects, event hooks, replication
or partition dependencies. Role names are complete. The collation inventory
is complete for the indicated names in the active database encoding. -/
structure Environment where
  actor : Name
  sessionRole : Name
  roles : List Name
  independentHeaps : List (TypeId × Name)
  stockScalars : Bool
  closedCollations : List Name
  collations : List TypeId
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Isolated int4 identity sequences with stock ascending increments,
bounds and cache. No other backend or session consumes sequence values.
The last value and is_called flag are part of the successor. -/
structure IdentitySequence where
  start : Int
  increment : Int
  minimum : Int
  maximum : Int
  cache : Int
  cycle : Bool
  lastValue : Int
  isCalled : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

def IdentitySequence.legal (seq : IdentitySequence) : Bool :=
  seq.increment == 1 && seq.minimum == 1 && seq.maximum == 2147483647 && seq.cache == 1 &&
    seq.minimum ≤ seq.start && seq.start ≤ seq.maximum &&
    seq.minimum ≤ seq.lastValue && seq.lastValue ≤ seq.maximum

/-- A slot explicitly closes a generated name in the table's schema.
None certifies that the name is free. A present sequence is permanent,
owned by the table owner and internally dependent on just this column,
with no other dependents. Missing slots make no absence assertion. -/
structure IdentitySlot where
  table : TypeId
  column : Name
  sequence : Name
  owned : Option IdentitySequence
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A standalone partitioned table with no partitions, pending detaches
or inherited catalog edges, and one local int4 key. Strategy codes use
pg_partitioned_table.partstrat. -/
structure PartitionKey where
  table : TypeId
  column : Name
  strategy : String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Partial projection of pg_attribute.attstattarget. Omission of a
column leaves its statistics target unknown. -/
structure ColumnStatistics where
  table : TypeId
  column : Name
  value : Int
  deriving Repr, BEq, DecidableEq, Inhabited

/-- PG16 per-attribute storage and compression. The type's storage
strategy supplies the value for SET STORAGE DEFAULT. -/
structure HeapColumnSettings where
  name : Name
  ordinal : Nat
  defaultStorage : String
  storage : String
  compression : String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Complete local settings of a selected heap. This projection omits
index, rule and trigger changes. The lz4 flag is a build capability. -/
structure HeapSettings where
  table : TypeId
  rowSecurity : Bool
  forceSecurity : Bool
  replicaIdentity : String
  lz4 : Bool
  columns : List HeapColumnSettings
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Complete contents of one live attribute in the supplied snapshot.
Omission means that its values are unknown. An empty list means zero rows. -/
structure Int4Values where
  table : TypeId
  column : Name
  values : List (Option Int)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The provider binds one local CHECK to its complete pg_constraint.conbin
expression. Only a stock int4 operator over a live attribute and one signed
int4 constant is represented. Names identify catalog slots, never expressions.
Omission of a slot leaves its expression unknown. -/
structure Int4Check where
  table : TypeId
  constraintName : Name
  column : Name
  attnum : Nat
  operatorOid : Nat
  columnFirst : Bool
  constant : Int
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A local immediate UNIQUE constraint and its internally owned B-tree.
The catalog provider joins conindid, conkey, indkey and pg_depend by OID.
The index uses the stock int4_ops class and default ordering. A reference
certifies a normal dependency from an inbound foreign key. -/
structure UniqueIndex where
  table : TypeId
  constraintName : Name
  index : TypeId
  column : Name
  attnum : Nat
  nullsNotDistinct : Bool
  referenced : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Complete indexes of the selected tables and the physical attributes and
direct parents recorded for inheritance or typed-table edits. -/
structure Relationships where
  tables : List TableLinks
  indexes : List ClusterIndex
  types : List CompositeType
  closedTypes : List Name
  environment : Option Environment := none
  identitySlots : Option (List IdentitySlot) := none
  partitionKeys : Option (List PartitionKey) := none
  statistics : Option (List ColumnStatistics) := none
  settings : Option (List HeapSettings) := none
  int4Values : Option (List Int4Values) := none
  uniqueIndexes : Option (List UniqueIndex) := none
  int4Checks : Option (List Int4Check) := none
  deriving Repr, BEq, DecidableEq, Inhabited

structure State where
  database : Name
  schemas : List Name
  usableSchemas : List Name
  searchPath : List Name
  closedNames : List Name
  relations : List Relation
  tablespaces : List Name
  writableSpaces : List Name
  defaultSpace : Name
  methods : List Name
  superuser : Bool
  relationships : Option Relationships := none
  deriving Repr, BEq, DecidableEq, Inhabited

def Environment.legal (s : State) (l : Relationships) (e : Environment) : Bool :=
  e.roles.Nodup && e.roles.all DDLContract.exactName &&
  e.roles.contains e.actor && e.roles.contains e.sessionRole &&
  e.closedCollations.Nodup && e.closedCollations.all DDLContract.exactName &&
  e.collations.Nodup && e.collations.all (fun i => s.schemas.contains i.schema && e.closedCollations.contains i.name) &&
  (e.independentHeaps.map Prod.fst).Nodup &&
  e.independentHeaps.all fun (id,owner) =>
    e.roles.contains owner && (l.tables.any (·.id == id)) &&
    s.relations.any fun r => r.id == id && r.kind == "r" && r.accessMethod == some "heap" &&
      !r.systemProtected && (owner != e.actor || r.owned)

def IdentitySlot.legal (s : State) (l : Relationships) (slot : IdentitySlot) : Bool :=
  s.superuser && DDLContract.exactName slot.sequence && DDLContract.userColumn slot.column &&
  slot.sequence == slot.table.name ++ "_" ++ slot.column ++ "_seq" &&
  !s.closedNames.contains slot.sequence && slot.owned.all IdentitySequence.legal &&
  l.environment.any (fun e => e.independentHeaps.contains (slot.table,e.actor)) &&
  !l.indexes.any (·.table == slot.table) &&
  l.tables.any (fun t => t.id == slot.table && t.permanent && !t.partition && !t.transitionTrigger &&
    t.parents.isEmpty && t.ofType.isNone && t.fields.any (fun f => f.name == slot.column &&
      f.typeOid == 23 && f.modifier == -1 && f.collation == 0 && f.isLocal && f.inheritanceCount == 0)) &&
  s.relations.any fun r =>
    r.id == slot.table && r.empty && !r.hasChildren && r.constraints.isEmpty &&
    r.columns.any fun c => c.name == slot.column && c.type == "int4" && c.notNull &&
      c.generated.isEmpty && c.defaultSql.isNone && c.identity.isEmpty == slot.owned.isNone

def PartitionKey.legal (s : State) (key : PartitionKey) : Bool :=
  s.superuser && ["l","r","h"].contains key.strategy &&
  s.relations.any fun r =>
    r.id == key.table && r.kind == "p" && r.owned && r.empty && !r.hasChildren &&
    !r.systemProtected && r.constraints.isEmpty &&
    r.columns.any (fun c => c.name == key.column && c.type == "int4" && c.generated.isEmpty)

def HeapSettings.legal (s : State) (h : HeapSettings) : Bool :=
  ["d","n","f"].contains h.replicaIdentity &&
  s.relations.any fun r =>
    r.id == h.table && r.kind == "r" && r.accessMethod == some "heap" &&
    r.columns.length == h.columns.length &&
    (r.columns.zip h.columns).all fun (a,c) =>
      a.name == c.name && a.ordinal == c.ordinal &&
      RelationSettingsContract.storageCodes.contains c.defaultStorage &&
      RelationSettingsContract.storageCodes.contains c.storage &&
      ["","p","l"].contains c.compression &&
      (c.defaultStorage != "p" || (c.storage == "p" && c.compression.isEmpty)) &&
      (a.type != "int4" || c.defaultStorage == "p") && (a.type != "text" || c.defaultStorage == "x")

private def int4Field (t : TableLinks) (c : Attribute) : Bool :=
  c.type == "int4" && t.fields.any fun f =>
    f.name == c.name && f.typeOid == 23 && f.modifier == -1 && f.collation == 0

def Int4Values.legal (s : State) (l : Relationships) (data : Int4Values) : Bool := Id.run do
  let some t := l.tables.find? (·.id == data.table) | return false
  let some r := s.relations.find? (·.id == data.table) | return false
  let some c := r.columns.find? (·.name == data.column) | return false
  return r.kind == "r" && r.empty == data.values.isEmpty && int4Field t c &&
    data.values.all fun v => match v with
      | none => !c.notNull
      | some n => -2147483648 ≤ n && n ≤ 2147483647

namespace UniqueIndex

/-- Only NULLS NOT DISTINCT compares NULL keys with one another. -/
def accepts (j : UniqueIndex) (vs : List (Option Int)) : Bool :=
  if j.nullsNotDistinct then decide vs.Nodup else decide (vs.filterMap id).Nodup

theorem accepts_iff (j : UniqueIndex) (vs : List (Option Int)) :
    j.accepts vs = true ↔
      (if j.nullsNotDistinct then vs.Nodup else (vs.filterMap id).Nodup) := by
  unfold accepts
  split <;> simp

private def entry (j : UniqueIndex) : Check :=
  ⟨j.constraintName,"u",true,false,false,!j.referenced⟩

private def clusterIndex (j : UniqueIndex) : ClusterIndex :=
  ⟨j.index,j.table,true,false,true,false⟩

private def relation (j : UniqueIndex) (s : State) (heap : Relation) : Relation :=
  {(default : Relation) with
    id := j.index, kind := "i", owned := heap.owned, empty := heap.empty,
    physicalSlots := 1, columns := [⟨j.column,"int4",1,false,"","",none,[],[]⟩],
    tablespace := s.defaultSpace, accessMethod := some "btree"}

private def data? (j : UniqueIndex) (l : Relationships) : Option Int4Values :=
  l.int4Values.bind fun rows => rows.find? (fun v => v.table == j.table && v.column == j.column)

def legal (s : State) (l : Relationships) (j : UniqueIndex) : Bool := Id.run do
  let some t := l.tables.find? (·.id == j.table) | return false
  let some heap := s.relations.find? (·.id == j.table) | return false
  let some col := heap.columns.find? (·.name == j.column) | return false
  return heap.kind == "r" && heap.accessMethod == some "heap" &&
    DDLContract.exactName j.constraintName && j.index == ⟨j.table.schema,j.constraintName⟩ &&
    DDLContract.userColumn j.column && col.ordinal == j.attnum && int4Field t col &&
    heap.constraints.contains j.entry && s.relations.contains (j.relation s heap) &&
    l.indexes.contains j.clusterIndex && (j.data? l).all (fun d => j.accepts d.values) &&
    !(j.referenced && l.environment.any fun e => e.independentHeaps.any (·.1 == j.table))

end UniqueIndex

namespace Int4Check

def comparison? (d : Int4Check) : Option DDLContract.TableStorage.Int4Comparison := do
  let op : ComparisonOp ← match d.operatorOid with
    | 96 => some .eq | 518 => some .ne | 97 => some .lt
    | 523 => some .le | 521 => some .gt | 525 => some .ge
    | _ => none
  return ⟨d.column,op,d.columnFirst,d.constant⟩

def data? (d : Int4Check) (l : Relationships) : Option Int4Values :=
  l.int4Values.bind fun rows => rows.find? (fun v => v.table == d.table && v.column == d.column)

/-- Cross-check the constraint identity, flags, pg_attribute slot and
expression. Validated CHECKs must agree with any known complete column. -/
def legal (s : State) (l : Relationships) (d : Int4Check) : Bool := Id.run do
  let some r := s.relations.find? (·.id == d.table) | return false
  let some t := l.tables.find? (·.id == d.table) | return false
  let some c := r.constraints.find? (·.name == d.constraintName) | return false
  let some col := r.columns.find? (·.name == d.column) | return false
  let some p := d.comparison? | return false
  return r.kind == "r" && r.accessMethod == some "heap" &&
    DDLContract.exactName c.name && c.kind == "c" && c.independent && !c.deferrable && !c.deferred &&
    DDLContract.userColumn col.name && int4Field t col && col.ordinal == d.attnum &&
    -2147483648 ≤ d.constant && d.constant ≤ 2147483647 &&
    (!c.validated || (d.data? l).all (fun vs => p.passes vs.values))

end Int4Check

def Relationships.legal (s : State) (l : Relationships) : Bool :=
  l.int4Checks.all (fun ds => (ds.map (fun d => (d.table,d.constraintName))).Nodup &&
    ds.all (Int4Check.legal s l)) &&
  l.uniqueIndexes.all (fun links =>
    (links.map (·.index)).Nodup && (links.map (fun j => (j.table,j.constraintName))).Nodup &&
    links.all (UniqueIndex.legal s l)) &&
  l.int4Values.all (fun rows =>
    (rows.map (fun d => (d.table,d.column))).Nodup &&
    rows.all fun d => d.legal s l && rows.all fun other =>
      other.table != d.table || other.values.length == d.values.length) &&
  l.environment.all (Environment.legal s l) &&
  l.settings.all (fun heaps => (heaps.map (·.table)).Nodup &&
    heaps.all (fun h => h.legal s && l.tables.any (·.id == h.table))) &&
  l.statistics.all (fun rows =>
    (rows.map (fun x => (x.table,x.column))).Nodup &&
    rows.all (fun x => -1 ≤ x.value && x.value ≤ 10000 &&
      s.relations.any (fun r => r.id == x.table && r.columns.any (·.name == x.column)))) &&
  l.partitionKeys.all (fun keys => (keys.map (·.table)).Nodup && keys.all (PartitionKey.legal s)) &&
  l.identitySlots.all (fun slots =>
    (slots.map (fun x => (x.table,x.column))).Nodup &&
    (slots.map (fun x => (x.table.schema,x.sequence))).Nodup && slots.all (IdentitySlot.legal s l)) &&
  (l.tables.map (·.id)).Nodup && (l.indexes.map (·.id)).Nodup && (l.types.map (·.id)).Nodup &&
  (l.indexes.filter (·.clustered) |>.map (·.table)).Nodup && l.closedTypes.Nodup &&
  l.types.all (fun t => l.closedTypes.contains t.id.name && s.schemas.contains t.id.schema &&
    (t.fields.map (·.name)).Nodup) &&
  l.indexes.all (fun i => s.relations.any (fun r => r.id == i.id && (r.kind == "i" ||
      (r.kind == "I" && l.partitionKeys.any (fun keys => keys.any (·.table == i.table))))) &&
    i.table.schema == i.id.schema && s.relations.any (·.id == i.table)) &&
  l.tables.all fun t =>
    t.parents.Nodup && !t.parents.contains t.id && t.parents.all (fun id => (s.relations.find? (·.id == id)).any (·.hasChildren)) &&
    t.fields.all (fun a => a.typeOid > 0 && a.inheritanceCount ≤ 32767 && (a.isLocal || a.inheritanceCount > 0)) &&
    (l.types.find? (fun ty => ty.id == t.id && !ty.freestanding)).all (fun ty => ty.fields == t.fields.map (·.toPhysicalField)) &&
    (s.relations.find? (·.id == t.id)).any fun r => (r.columns.map (·.name)) == t.fields.map (·.name)

def legal (s : State) : Bool :=
  s.relationships.all (Relationships.legal s) &&
  s.searchPath.Nodup && s.searchPath.all s.usableSchemas.contains && s.usableSchemas.all s.schemas.contains &&
    s.schemas.Nodup && s.closedNames.Nodup && s.tablespaces.contains s.defaultSpace &&
    (s.relations.map (·.id)).Nodup && s.writableSpaces.all s.tablespaces.contains &&
    s.relations.all (fun r => s.schemas.contains r.id.schema && s.closedNames.contains r.id.name &&
      ["r","p","i","I","S","v","m","f","c"].contains r.kind && r.physicalSlots ≤ 1600 &&
      (r.columns.map (·.name)).Nodup && (r.columns.map (·.ordinal)).Nodup && (r.constraints.map (·.name)).Nodup &&
      r.columns.all fun c => 0 < c.ordinal && c.ordinal ≤ r.physicalSlots && ["","a","d"].contains c.identity &&
        ["","s"].contains c.generated && (c.identity.isEmpty || (c.notNull && c.generated.isEmpty)))

inductive Issue where
  | rejected (code : String) | uncovered (detail : String)
  deriving Repr, BEq, DecidableEq
abbrev Eval (α : Type) := Except Issue α
private def err {α} (c : String) : Eval α := .error (.rejected c)
private def outside {α} (detail : String) : Eval α := .error (.uncovered detail)

def findRelation (s : State) (name : ForeignRelationName) (guarded : Bool) : Eval (Option Relation) := do
  unless name.indirection.isEmpty do err "42601"
  let (ns,n) ← match name.path with
    | [n] => pure (none,n)
    | [ns,n] => pure (some ns,n)
    | [db,ns,n] => if db == s.database then pure (some ns,n) else err "0A000"
    | _ => err "42601"
  if let some schema := ns then
    if schema == "pg_temp" then outside "session temporary schema"
    unless s.schemas.contains schema do if guarded then return none else err "3F000"
    unless s.usableSchemas.contains schema do err "42501"
  unless s.closedNames.contains n do outside "complete relation name inventory"
  let r := (ns.map List.singleton |>.getD s.searchPath).findSome? (fun schema => s.relations.find? (·.id == ⟨schema,n⟩))
  if r.isNone && !guarded then err "42P01" else pure r

private def findColumn (r : Relation) (n : Name) : Eval Attribute :=
  match r.columns.find? (·.name == n) with
  | some c => pure c
  | none => if ["ctid","xmin","xmax","cmin","cmax","tableoid"].contains n then outside "system column" else err "42703"

private def updateColumn (r : Relation) (c : Attribute) :=
  {r with columns := r.columns.map fun (old : Attribute) => if c.ordinal == old.ordinal then c else old}

private def foreignOptions (old : Options) (es : List ForeignOption) (unchecked : Bool) : Eval Options :=
  match ForeignContract.applyOptions unchecked old es with
  | .ok opts => pure opts
  | .error .duplicate => err "42710"
  | .error .missing => err "42704"
  | _ => outside "foreign data wrapper validator"

private def optionValue (entry : RelationOption) := match entry.value with
  | some (.number s) | some (.identifier s) | some (.text s) | some (.keyword s) => s
  | none => "true"

def setOption (old : Options) (name value : String) (reset : Bool) :=
  let remaining := old.filter (·.1 != name)
  if reset then remaining else remaining ++ [(name,value)]

private def editOptions (r : Relation) (col : Option Name) (reset : Bool) (entries : List RelationOption) : Eval Relation := do
  unless (entries.map (·.name)).Nodup || reset do err "22023"
  let mut changed := r
  for entry in entries do
    let value := optionValue entry
    if reset && entry.value.isSome then err "42601"
    if let some name := col then
      unless ["r","p","f","m","i","I"].contains r.kind do err "42809"
      let c ← findColumn changed name
      let [key] := entry.name | outside "qualified attribute option"
      if !reset then
        if ["n_distinct","n_distinct_inherited"].contains key then
          let some n := value.toInt? | outside "floating attribute option"
          unless n ≥ -1 && n ≤ 1000000 do outside "attribute option range"
        else err "22023"
      changed := updateColumn changed {c with options := setOption c.options key value reset}
    else
      unless r.kind == "r" || r.kind == "m" do outside "relation access method options"
      let (toast,key) ← match entry.name with
        | [k] => pure (false,k) | ["toast",k] => pure (true,k) | _ => err "22023"
      if toast && r.toastOptions.isNone then outside "relation without a TOAST table"
      let old := if toast then changed.toastOptions.getD [] else changed.options
      unless reset do
        if key == "parallel_workers" && !toast then
          let some v := value.toInt? | outside "parallel worker option input"
          unless 0 ≤ v && v ≤ 1024 do err "22023"
        else if key == "vacuum_index_cleanup" then
          unless ["auto","on","off","yes","no","true","false","1","0"].contains value.toLower do
            outside "index cleanup option input"
        else if !toast && r.accessMethod == some "heap" &&
            !DDLContract.TableStorage.heapOptions.contains key then err "22023"
        else outside "registered relation option"
      let next := setOption old key value reset
      changed := if toast then {changed with toastOptions := some next} else {changed with options := next}
  return changed

private def details (s : State) : Eval Environment := do
  let some env := s.relationships.bind (·.environment) | outside "complete alteration environment"
  return env

def heapOwner (s : State) (r : Relation) : Eval Name := do
  let some (_,owner) := (← details s).independentHeaps.find? (·.1 == r.id)
    | outside "independent heap and exact ownership"
  return owner

def localHeap (r : Relation) (t : TableLinks) : Bool :=
  t.permanent && t.ofType.isNone && !t.partition && !t.transitionTrigger &&
    t.parents.isEmpty && !r.hasChildren && t.fields.all (fun a => a.isLocal && a.inheritanceCount == 0) &&
    r.columns.all (fun c => c.generated.isEmpty && c.identity.isEmpty && c.defaultSql.isNone)

/-- Restrict changes to local attributes with neither inheritance nor
indexes or defaults whose dependencies would require a separate pass. -/
private def plainHeap (s : State) (r : Relation) (allowChecks := false) : Eval TableLinks := do
  let _ ← heapOwner s r
  let some links := s.relationships | outside "physical attributes"
  let some t := links.tables.find? (·.id == r.id) | outside "physical table"
  unless localHeap r t &&
      (r.constraints.isEmpty || (allowChecks && r.constraints.all fun c => c.kind == "c" && c.independent)) &&
      !links.indexes.any (·.table == r.id) do
    outside "heap dependencies"
  return t

private def ownerChange (s : State) (r : Relation) (role : SchemaRole) : Eval Relation := do
  unless r.kind == "r" do outside "relation owner target kind"
  let env ← details s
  let requested ← match role with
    | .currentUser | .currentRole => pure env.actor
    | .sessionUser => pure env.sessionRole
    | .named n => if env.roles.contains n then pure n else err "42704"
    | .publicRole => outside "PUBLIC owner"
  unless requested == (← heapOwner s r) do outside "ownership transfer and dependent objects"
  return r

private def noncollatable (s : State) (path : List Name) : Eval Unit := do
  let (spaces,n) ← match path with
    | [n] => pure (s.searchPath,n)
    | [ns,n] =>
      if ns == "pg_temp" then outside "temporary collation schema"
      unless s.schemas.contains ns do err "3F000"
      unless s.usableSchemas.contains ns do err "42501"
      pure ([ns],n)
    | _ => outside "database-qualified collation"
  let env ← details s
  unless env.closedCollations.contains n do outside "closed collation name"
  unless spaces.any (fun ns => env.collations.contains ⟨ns,n⟩) do err "42704"
  err "42804"

private def builtinCast (t : DataType) : Eval Unit := do
  unless t.modifiers.isEmpty && [TypeName.int,.bigInt,.smallInt,.bool,.doublePrecision].contains t.name do
    outside "USING cast target resolution"

/-- A USING expression is transformed before looking up the column being
changed. Subqueries have their own prohibition, ahead of test operands.
A whole-row reference and a named user type may need separate resolution. -/
private def transformUsing (r : Relation) (e : Advanced.Expr) : Eval Unit := do
  match ← DDLContract.firstInput builtinCast (.uncovered "USING expression recursion budget") 1024 e with
  | .defaultMarker => err "42601"
  | .sublink => err "0A000"
  | .column none n none =>
    if n == r.id.name then outside "whole-row USING reference"
    let _ ← findColumn r n
    outside "USING column expression typing"
  | .column .. => outside "qualified USING reference"
  | .ordinary =>
    let .decimal raw := e | outside "USING expression typing"
    let [whole,fraction] := raw.splitOn "." | outside "USING numeric notation"
    unless 0 < whole.length && whole.length ≤ 10 && 0 < fraction.length && fraction.length ≤ 32 &&
        (whole ++ fraction).toList.all Char.isDigit do outside "USING numeric literal range"

/-- The same integer type can preserve the catalog projection even when
a USING expression rewrites the heap. No row or dependency outcomes are
inferred from the type alone. -/
private def changeInteger (s : State) (r : Relation) (name : Name) (target : RoutineTargetType)
    (collation : Option (List Name)) (expr : Option Advanced.Expr) : Eval Relation := do
  unless r.kind == "r" do outside "ALTER TYPE relation kind"
  let .named t := target | outside "ALTER TYPE target syntax"
  unless t.base == ⟨.int,[]⟩ do outside "ALTER TYPE target"
  if let some x := expr then
    if let .unary .not (.column none input none) := x then
      if let some c := r.columns.find? (·.name == input) then
        if (← details s).stockScalars && c.type == "int4" then err "42804"
    transformUsing r x
  let c ← findColumn r name
  let table ← plainHeap s r
  if c.type == "_int4" && t.lookupType.name.isArray && expr.isNone && collation.isNone &&
      table.fields.any (fun f => f.name == name && f.typeOid == 1007 && f.modifier == -1 && f.collation == 0) then
    return r
  unless c.type == "int4" && table.fields.any (fun f => f.name == name && f.typeOid == 23 &&
      f.modifier == -1 && f.collation == 0) do outside "ALTER TYPE source"
  if let some path := collation then noncollatable s path
  unless (← details s).stockScalars do outside "stock assignment casts"
  if t.lookupType.name.isArray then
    if expr.isNone then err "42804" else outside "array USING coercion"
  if let some x := expr then
    unless r.empty do outside "USING rewrite of stored rows"
    let .decimal raw := x | outside "USING integer assignment"
    let [whole,fraction] := raw.splitOn "." | outside "USING decimal input"
    let some n := whole.toNat? | outside "USING decimal range"
    let some digit := fraction.toList.head? | outside "USING decimal scale"
    if n > 2147483647 || (n == 2147483647 && digit >= '5') then err "22003"
  return r

/-- The compact parser retains these single-action ALTER TABLE statements
separately. Map only those forms carrying exactly the unguarded, ordinary
inheritance lookup semantics of a relation alteration. -/
def bindAttribute (name : Name) : List AlterAction → Option RelationAlteration
  | [a] =>
    if a matches .setType .. | .setNotNull _ | .dropNotNull _ | .setDefault .. |
        .dropDefault _ | .dropColumn _ _ true then
      some ⟨.table,.relation false .descendants ⟨[name],[]⟩ [.legacy a]⟩
    else none
  | _ => none

private def simpleAttribute (s : State) (r : Relation) (a : AlterAction) : Eval Relation := do
  let _ ← plainHeap s r
  match a with
  | .dropColumn n guarded _ =>
    if guarded && DDLContract.userColumn n && !r.columns.any (·.name == n) then return r
    let _ ← findColumn r n
    return {r with columns := r.columns.filter (·.name != n)}
  | .setType n ty =>
    let written : ObjectTypeName := match ty.name with
      | .array e => ⟨{ty with name := e},false,false,[none]⟩
      | .declaredArray e keyword bounds => ⟨{ty with name := e},false,keyword,bounds⟩
      | _ => ⟨ty,false,false,[]⟩
    changeInteger s r n (.named written) none none
  | .setDefault n .setToDefault =>
    let _ ← findColumn r n
    err "42601"
  | .dropDefault n =>
    let _ ← findColumn r n
    return r
  | .setNotNull n | .dropNotNull n =>
    let c ← findColumn r n
    let required := a matches .setNotNull _
    if required && !c.notNull && !r.empty then outside "NOT NULL verification scan"
    return updateColumn r {c with notNull := required}
  | _ => outside "legacy alteration scheduling"

namespace Prerequisites

/-- A missing guarded target can skip even an invalid action. Retain the
single-action schedule and the special case with a leading SET LOGGED.
Arbitrary multi-pass changes may drop or replace an intermediate object. -/
def action (cmd : RelationAlteration) : Option (List Name × RelationAlterStep) :=
  match cmd.target with
  | .relation false _ n [step] | .relation false _ n [.logged true,step] =>
    some (n.path, step)
  | _ => none

/-- A freestanding composite has its own pg_class entry. With the same
lookup path it cannot share the table's name. CLUSTER searches the table's
own schema for an index, even when the table was schema-qualified. -/
def selfReference (cmd : RelationAlteration) : Bool :=
  match action cmd with
  | some (name, .inherit _ parent) | some (name, .attach parent _) | some (name, .detach parent ..) =>
    name == parent.path
  | some (name, .ofType (some ty)) => name == ty
  | some (name, .cluster (some i)) => name.getLast? == some i
  | _ => false

def incompatibleKinds (cmd : RelationAlteration) : Bool :=
  cmd.target matches .relation false _ _ [.logged true,.foreignOptions ..]

private def forbiddenInput (e : Advanced.Expr) : Bool :=
  match DDLContract.firstInput (fun _ => .ok ()) () 1024 e with
  | .ok .defaultMarker | .ok .sublink => true
  | _ => false

/-- A cast or column lookup may fail earlier. For assignment to int4 the
stock boolean-to-integer cast is explicit only. -/
def forbiddenExpression (cmd : RelationAlteration) : Bool :=
  match action cmd with
  | some (_, .changeType _ ty _ (some e)) =>
    forbiddenInput e || match ty,e with
    | .named t,.unary .not _ => t.lookupType == ⟨.int,[]⟩
    | _,_ => false
  | some (_, .constraint (.check rule)) =>
    match rule.clause with
    | .check e => forbiddenInput e
    | _ => false
  | _ => false

def wrongCollation (cmd : RelationAlteration) : Bool :=
  match action cmd with
  | some (_, .changeType _ (.named t) (some _) _) => t.lookupType == ⟨.int,[]⟩
  | _ => false

def wrongStorage (cmd : RelationAlteration) : Bool :=
  match action cmd with
  | some (_, .column false (.table (.column col [⟨none,clause,[]⟩]))) =>
    col.type == ⟨.int,[]⟩ && match clause with
    | .compression mode => mode != "default"
    | .storage mode => !["plain","default"].contains mode.toLower
    | _ => false
  | _ => false

/-- SET requires an existing option. RESET also tolerates obsolete names.
Use a superset over stock heap, index, TOAST and view options since ALTER
TABLE alone does not tell us the target kind. -/
def stockRelationOptions := DDLContract.TableStorage.heapOptions ++
  ["check_option","security_barrier","security_invoker","deduplicate_items",
   "vacuum_cleanup_index_scale_factor","buffering","fastupdate","gin_pending_list_limit",
   "pages_per_range","autosummarize","n_distinct","n_distinct_inherited"]

def unknownOption (cmd : RelationAlteration) : Bool :=
  match action cmd with
  | some (_, .reloptions column false [entry]) =>
    match entry.name with
    | [key] => if column.isSome then !["n_distinct","n_distinct_inherited"].contains key
               else !stockRelationOptions.contains key
    | _ => false
  | _ => false

def repeatedRestart (opts : List ColumnIdentityEdit) : Bool :=
  (opts.filter (fun x => x matches .restart _ | .numericRestart _)).length > 1

def invalidIdentity (cmd : RelationAlteration) : Bool :=
  match action cmd with
  | some (_, .changeIdentity _ opts) =>
    repeatedRestart opts || opts.any fun
      | .logged _ | .sequenceName _ => true
      | .numericRestart raw | .numericLiteral _ raw => raw.toList.any (fun c => ['.','e','E'].contains c)
      | _ => false
  | _ => false

/-- Necessary conditions for a successor, independent of lookup, privileges,
physical rewrite and dependency scheduling. -/
structure Admissible (cmd : RelationAlteration) : Prop where
  distinct : selfReference cmd = false
  kinds : incompatibleKinds cmd = false
  stored : forbiddenExpression cmd = false
  collation : wrongCollation cmd = false
  storage : wrongStorage cmd = false
  options : unknownOption cmd = false
  identity : invalidIdentity cmd = false

end Prerequisites

private def identityMode (always : Bool) := if always then "a" else "d"

private def editSequence (seq : IdentitySequence) (mode : String) (edit : ColumnIdentityEdit) :
    Option (IdentitySequence × String) := do
  match edit with
  | .generated always => return (seq,identityMode always)
  | .restart value =>
    let n := value.getD seq.start
    guard (seq.minimum ≤ n && n ≤ seq.maximum)
    return ({seq with lastValue := n, isCalled := false},mode)
  | .cycle cycle => return ({seq with cycle},mode)
  | .minimum none | .maximum none => return (seq,mode)
  | _ => none

/-- Resolve sequence changes only against an explicitly registered slot.
Unsupported edits fall through to the existing ordered failure checks.
The scope here is a single identity option or a restart followed by a
change in cycle or generation mode. -/
private def identityTransition? (s : State) (r : Relation) (step : RelationAlterStep) : Option State := do
  let name ← match step with
    | .addIdentity n .. | .dropIdentity n _ | .changeIdentity n _ => some n
    | _ => none
  let l ← s.relationships
  let inventory ← l.identitySlots
  let slot ← inventory.find? (fun x => x.table == r.id && x.column == name)
  let c ← r.columns.find? (·.name == name)
  let (owned,identity) ← match step,slot.owned with
    | .addIdentity _ always opts,none => do
      let cycle ← match opts with
        | [] => some false
        | [.cycle b] => some b
        | _ => none
      let seq : IdentitySequence := ⟨1,1,1,2147483647,1,cycle,1,false⟩
      pure (some seq, identityMode always)
    | .dropIdentity ..,some _ => pure (none,"")
    | .changeIdentity _ opts,some seq => do
      guard (opts.length == 1 || (opts matches [.restart _,.cycle _] | [.restart _,.generated _]))
      let (next,mode) ← opts.foldlM (fun (current,mode) edit => editSequence current mode edit) (seq,c.identity)
      pure (some next,mode)
    | _,_ => none
  let slots := inventory.map fun x => if x == slot then {x with owned} else x
  let changed := updateColumn r {c with identity}
  let relations := s.relations.map fun old => if old.id == changed.id then changed else old
  return {s with relationships := some {l with identitySlots := some slots}, relations}

/-- Bound transformation precedes the self-attachment check. Hash parents
cannot have a default partition. The same DEFAULT datum therefore gives
different diagnostics under list, range and hash strategies. -/
private def partitionError? (s : State) (r : Relation) (path : List Name)
    (step : RelationAlterStep) : Option String := do
  let l ← s.relationships
  let keys ← l.partitionKeys
  match step with
  | .attach child none =>
    guard (path == child.path && r.kind == "I" && !r.hasChildren)
    let idx ← l.indexes.find? (·.id == r.id)
    guard (idx.valid && keys.any (·.table == idx.table))
    return "55000"
  | _ =>
    let key ← keys.find? (·.table == r.id)
    match step with
    | .detach child false _ =>
      guard (path == child.path)
      return "42P01"
    | .attach child (some bound) =>
      guard (path == child.path)
      match bound with
      | .ordinary .fallback => return if key.strategy == "h" then "42P16" else "42P07"
      | .listWithDefault [none] => return if key.strategy == "l" then "42601" else "42P16"
      | .rangeWithDefault [none] [none] => return if key.strategy == "r" then "42601" else "42P16"
      | _ => none
    | _ => none

/-- The projected catalog retains pg_constraint flags. Keep the bound
comparison as well so the caller can inspect its operator and pg_attribute
number even when there are gaps in the physical tuple descriptor. -/
structure CheckCondition where
  table : TypeId
  name : Name
  comparison : DDLContract.TableStorage.Int4Comparison
  attnum : Nat
  validated : Bool
  deriving Repr, BEq, DecidableEq

def CheckCondition.link (b : CheckCondition) : Int4Check :=
  ⟨b.table,b.name,b.comparison.column,b.attnum,b.comparison.operatorOid,
    b.comparison.columnFirst,b.comparison.constant⟩

theorem CheckCondition.link_comparison (b : CheckCondition) :
    b.link.comparison? = some b.comparison := by
  rcases b with ⟨t,n,⟨col,op,first,k⟩,num,v⟩
  cases op <;> rfl

/-- Both immediate installation and later validation scan exactly the
supplied projected column. SQL NULL never witnesses a violation. -/
def checkRows (p : DDLContract.TableStorage.Int4Comparison) (vs : List (Option Int)) : Eval Unit :=
  if p.passes vs then .ok () else .error (.rejected "23514")

theorem checkRows_ok (p : DDLContract.TableStorage.Int4Comparison) (vs : List (Option Int)) :
    checkRows p vs = .ok () ↔ ∀ v ∈ vs, p.eval v ≠ some false := by
  rw [← DDLContract.TableStorage.Int4Comparison.passes_iff]
  cases h : p.passes vs <;> simp [checkRows,h]

theorem checkRows_violation (p : DDLContract.TableStorage.Int4Comparison) (vs : List (Option Int)) :
    checkRows p vs = .error (.rejected "23514") ↔ ∃ v ∈ vs, p.eval v = some false := by
  rw [← DDLContract.TableStorage.Int4Comparison.violated_iff]
  cases h : p.passes vs <;> simp [checkRows,h]

private def storedCheck? (s : State) (r : Relation) (n : Name) : Option Int4Check := do
  let ds ← s.relationships.bind (·.int4Checks)
  ds.find? (fun d => d.table == r.id && d.constraintName == n)

private def validationGap {α} : Eval α := outside "constraint validation scan"

private def validateRows (s : State) (r : Relation) (c : Check) : Eval Unit := do
  unless c.kind == "c" && c.independent do validationGap
  let some l := s.relationships | validationGap
  unless l.environment.any (·.stockScalars) do validationGap
  let .ok _ := plainHeap s r true | validationGap
  let some d := storedCheck? s r c.name | validationGap
  let some p := d.comparison? | validationGap
  let some values := d.data? l | validationGap
  checkRows p values.values

private def checkGap {α} : Eval α := outside "constraint analysis and data scan"

private def bindCheck (s : State) (r : Relation) (rule : TableRule) : Eval CheckCondition := do
  let some n := rule.name | checkGap
  let .check e := rule.clause | checkGap
  let some p := DDLContract.TableStorage.Int4Comparison.parse? e | checkGap
  unless DDLContract.exactName n && (rule.attributes.isEmpty || rule.attributes == [.notValid]) &&
      DDLContract.userColumn p.column && s.relationships.any (fun l =>
        l.environment.any (·.stockScalars) &&
        !l.identitySlots.any (fun slots => slots.any (·.table == r.id))) do checkGap
  let .ok t := plainHeap s r true | checkGap
  let some c := r.columns.find? (·.name == p.column) |
    if p.column == r.id.name || !r.constraints.isEmpty then checkGap else err "42703"
  unless int4Field t c do checkGap
  return ⟨r.id,n,p,c.ordinal,rule.attributes.isEmpty⟩

private def addCheck (s : State) (r : Relation) (rule : TableRule) : Eval Relation := do
  let bound ← bindCheck s r rule
  if r.constraints.any (·.name == bound.name) then err "42710"
  unless r.constraints.isEmpty do checkGap
  if bound.validated && !r.empty then
    let some values := (s.relationships.bind (·.int4Values)).bind fun rows =>
      rows.find? (fun v => v.table == r.id && v.column == bound.comparison.column) | checkGap
    checkRows bound.comparison values.values
  let added : Check := ⟨bound.name,"c",bound.validated,false,false,true⟩
  return {r with constraints := [added]}

private def uniqueGap {α} : Eval α := outside "relation alteration and dependent catalog effects"

private def addUnique (s : State) (r : Relation) (name column : Name)
    (nullsNotDistinct : Bool) : Eval State := do
  let some l := s.relationships | uniqueGap
  let some t := l.tables.find? (·.id == r.id) | uniqueGap
  unless DDLContract.exactName name && DDLContract.userColumn column && s.closedNames.contains name &&
      localHeap r t && l.environment.any (·.stockScalars) &&
      !l.identitySlots.any (fun slots => slots.any (·.table == r.id)) do uniqueGap
  let .ok _ := heapOwner s r | uniqueGap
  -- ComputeIndexAttrs binds the column before index_create checks names.
  let some c := r.columns.find? (·.name == column) | err "42703"
  unless int4Field t c do uniqueGap
  let j : UniqueIndex := ⟨r.id,name,⟨r.id.schema,name⟩,column,c.ordinal,nullsNotDistinct,false⟩
  if s.relations.any (·.id == j.index) then err "42P07"
  if r.constraints.any (·.name == name) then err "42710"
  unless r.constraints.isEmpty && !l.indexes.any (·.table == r.id) do uniqueGap
  if !r.empty then
    let some rows := j.data? l | uniqueGap
    unless j.accepts rows.values do err "23505"
  let relations := s.relations.map fun old =>
    if old.id == r.id then {old with constraints := [j.entry]} else old
  let links := {l with
    indexes := l.indexes ++ [j.clusterIndex],
    uniqueIndexes := some (l.uniqueIndexes.getD [] ++ [j])}
  return {s with relations := relations ++ [j.relation s r], relationships := some links}

private def dropUnique (s : State) (r : Relation) (l : Relationships)
    (j : UniqueIndex) (cascade : Bool) : Eval State := do
  let some t := l.tables.find? (·.id == r.id) | outside "constraint dependencies"
  unless localHeap r t do outside "constraint dependencies"
  if j.referenced then
    if cascade then outside "cascading foreign key removal"
    err "2BP01"
  let _ ← heapOwner s r
  let remaining := (l.uniqueIndexes.getD []).filter (·.index != j.index)
  let links := {l with
    indexes := l.indexes.filter (·.id != j.index),
    uniqueIndexes := if remaining.isEmpty then none else some remaining}
  let relations := (s.relations.filter (·.id != j.index)).map fun old =>
    if old.id == r.id then {old with constraints := old.constraints.filter (·.name != j.constraintName)}
    else old
  return {s with relations, relationships := some links}

private def alterStep (s : State) (r : Relation) (cmd : RelationAlterStep) : Eval Relation := do
  if r.systemProtected || r.hasChildren then outside "protected relation or inherited operations"
  match cmd with
  | .reloptions c reset opts => editOptions r c reset opts
  | .owner role => ownerChange s r role
  | .legacy action => simpleAttribute s r action
  | .changeType name ty collation expr => changeInteger s r name ty collation expr
  | .foreignOptions name opts =>
    unless r.kind == "f" do err "42809"
    match name with
    | some n =>
      let c ← findColumn r n
      return updateColumn r {c with foreignOptions := ← foreignOptions c.foreignOptions opts r.foreignValidatorAbsent}
    | none => return {r with foreignOptions := ← foreignOptions r.foreignOptions opts r.foreignValidatorAbsent}
  | .dropExpression name guarded =>
    unless ["r","f","p"].contains r.kind do err "42809"
    let c ← findColumn r name
    if c.generated.isEmpty then if guarded then return r else err "55000"
    return updateColumn r {c with generated := "",defaultSql := none}
  | .dropIdentity name guarded =>
    unless ["r","f","p"].contains r.kind do err "42809"
    let c ← findColumn r name
    if c.identity.isEmpty then if guarded then return r else err "55000"
    outside "owned sequence and dependencies"
  | .changeIdentity name _ | .addIdentity name .. =>
    unless ["r","p","f"].contains r.kind do err "42809"
    let c ← findColumn r name
    match cmd with
    | .changeIdentity _ opts =>
      if c.identity.isEmpty then err "55000"
      if let .restart none :: next :: _ := opts then
        if next matches .restart _ | .numericRestart _ then err "42601"
      match opts with
      | [.numericRestart literal] | [.numericLiteral _ literal] =>
        if literal.toList.any (fun ch => ['.','e','E'].contains ch) then err "22P02"
      | [.logged _] => err "XX000"
      | [.sequenceName _] => err "42601"
      | _ => pure ()
      outside "owned sequence alteration"
    | _ =>
      if !c.notNull then err "55000"
      if !c.identity.isEmpty || !c.generated.isEmpty || c.defaultSql.isSome then outside "identity conflict"
      outside "identity sequence creation"
  | .alterConstraint n attrs =>
    let some c := r.constraints.find? (·.name == n) | err "42704"
    unless c.kind == "f" do err "42809"
    unless c.independent do outside "constraint trigger dependencies"
    let deferrable := attrs.contains (.deferrable true) || attrs.contains (.initiallyDeferred true)
    return {r with constraints := r.constraints.map fun x => if x.name == n then
      {x with deferrable, deferred := attrs.contains (.initiallyDeferred true)} else x}
  | .validateConstraint n =>
    let some c := r.constraints.find? (·.name == n) | err "42704"
    unless c.kind == "c" || c.kind == "f" do err "42809"
    unless c.validated || (r.empty && c.independent) do validateRows s r c
    return {r with constraints := r.constraints.map fun x => if x.name == n then {x with validated := true} else x}
  | .dropConstraint n guarded _ =>
    let some c := r.constraints.find? (·.name == n) | if guarded then return r else err "42704"
    unless c.independent && c.kind == "c" do outside "constraint dependencies"
    return {r with constraints := r.constraints.filter (·.name != n)}
  | .detach child false true =>
    -- FINALIZE searches for the pending pg_inherits entry. Ordinary
    -- nonpartitioned relations cannot have a pending partition detach.
    if r.kind == "r" then
      let _ ← findRelation s child false
      err "42P01"
    else outside "pending partition detach"
  | .detach .. | .attach .. =>
    if r.kind == "r" then err "42P17"
    unless ["I","p"].contains r.kind do err "42809"
    outside "partition relationships, bounds and dependencies"
  | .column guarded defn =>
    unless ["r","p","f"].contains r.kind do err "42809"
    if let .columnOptions c [] [option] := defn then
      unless c.type == ⟨.int,[]⟩ && !c.primaryKey && !c.unique && c.defaultValue.isNone do
        outside "column option target"
      if r.columns.any (·.name == c.name) then if guarded then return r else err "42701"
      unless DDLContract.userColumn c.name && r.physicalSlots < 1600 do outside "column option capacity"
      if r.kind == "r" then err "42809"
      if r.kind == "f" && r.foreignValidatorAbsent && c.nullable.isNone then
        let options ← foreignOptions [] [.add option.1 option.2] true
        let col : Attribute := ⟨c.name,"int4",r.physicalSlots+1,false,"","",none,[],options⟩
        return {r with columns := r.columns ++ [col], physicalSlots := r.physicalSlots+1}
    let (col,rules) ← match defn with
      | .table (.column col rules) => pure (col,rules)
      | .table (.modifiedColumn col target [] rules) => do
        -- ATExecAddColumn takes the type OID and dimensions even when the
        -- written Typename includes SETOF.
        unless target.setOf && col.type == target.lookupType do outside "column type spelling"
        pure (col,rules)
      | _ => outside "foreign or complex column definition"
    if r.columns.any (·.name == col.name) then if guarded then return r else err "42701"
    unless DDLContract.userColumn col.name do outside "reserved column name"
    if r.physicalSlots == 1600 then err "54011"
    if col.type == ⟨.int,[]⟩ && !col.primaryKey && !col.unique && col.defaultValue.isNone then
      match rules with
      | [⟨none,.compression mode,[]⟩] => if mode != "default" then err "0A000"
      | [⟨none,.storage mode,[]⟩] =>
        unless ["plain","main","external","extended","default"].contains mode.toLower do err "22023"
        if !["plain","default"].contains mode.toLower then err "0A000"
      | _ => pure ()
    let simpleStorage := match rules with
      | [⟨none,.storage mode,[]⟩] =>
        r.kind == "r" && col.type == ⟨.int,[]⟩ && ["plain","default"].contains mode.toLower
      | [⟨none,.compression "default",[]⟩] => r.kind == "r" && col.type == ⟨.int,[]⟩
      | _ => false
    unless (simpleStorage || rules.all (fun c => c.name.isNone && c.attributes.isEmpty &&
        (c.clause == .defaultStorage || c.clause == .defaultCompression))) &&
      (rules.map (·.clause)).eraseDups.length == rules.length && !col.unique && !col.primaryKey && col.defaultValue.isNone do outside "new column constraints or defaults"
    unless col.type.modifiers.isEmpty do outside "column modifiers"
    unless [TypeName.int,.smallInt,.bigInt,.bool,.text].contains col.type.name.scalarBase do outside "new column type"
    if col.nullable == some false && !r.empty then err "23502"
    let type := (if col.type.name.isArray then "_" else "") ++ SelectContract.typeNameLabel col.type.name
    let c : Attribute := ⟨col.name,type,r.physicalSlots+1,col.nullable == some false,"","",none,[],[]⟩
    -- An int4 array is unbounded. A stock heap that lacked a TOAST
    -- relation receives one on ADD COLUMN, even when it contains no rows.
    let toast := if type == "_int4" && r.toastOptions.isNone && r.kind == "r" &&
        r.accessMethod == some "heap" then some [] else r.toastOptions
    return {r with columns := r.columns ++ [c], physicalSlots := r.physicalSlots+1, toastOptions := toast}
  | .accessMethod n =>
    unless ["r","m"].contains r.kind do err "42809"
    unless s.methods.contains n do err "42704"
    if r.accessMethod == some n then return r
    outside "access method rewrite"
  | .tablespace n =>
    unless s.tablespaces.contains n do err "42704"
    unless n == s.defaultSpace || s.writableSpaces.contains n do err "42501"
    if n == r.tablespace then return r
    outside "storage and tablespace dependencies"
  | .constraint (.check rule) =>
    if let .check .setToDefault := rule.clause then err "42601"
    if let .check e := rule.clause then
      if r.kind == "r" && rule.attributes.isEmpty &&
          !rule.name.any (fun n => r.constraints.any (·.name == n)) then
        match ← DDLContract.firstInput builtinCast (.uncovered "CHECK expression recursion budget") 1024 e with
        | .defaultMarker => err "42601"
        | .sublink => err "0A000"
        | _ => pure ()
    addCheck s r rule
  | _ => outside "relation alteration and dependent catalog effects"

private def replaceLinks (l : Relationships) (t : TableLinks) :=
  {l with tables := l.tables.map (fun (original : TableLinks) => if original.id == t.id then t else original)}

private def cluster (s : State) (r : Relation) (index : Option Name) : Eval State := do
  unless ["r","m"].contains r.kind do err "42809"
  let some l := s.relationships | outside "pg_index and index access methods"
  let selected ← index.mapM fun name => do
    unless s.closedNames.contains name do outside "complete index name lookup"
    let id : TypeId := ⟨r.id.schema,name⟩
    let some target := s.relations.find? (·.id == id) | err "42704"
    unless target.kind == "i" do err "42809"
    let some i := l.indexes.find? (·.id == id) | outside "pg_index entry"
    unless i.table == r.id do err "42809"
    unless i.clusterable && !i.partialIndex && i.valid do err "0A000"
    return id
  let indexes := l.indexes.map fun i => if i.table == r.id then {i with clustered := selected == some i.id} else i
  return {s with relationships := some {l with indexes}}

private def tableOf (s : State) (r : Relation) (name : Option (List Name)) : Eval State := do
  unless ["r","p"].contains r.kind do err "42809"
  let some l := s.relationships | outside "typed table dependency and composite type inventory"
  let some t := l.tables.find? (·.id == r.id) | outside "typed table metadata"
  let ofType ← name.mapM fun ns => do
    let (schemas,n) ← match ns with
      | [n] => pure (s.searchPath,n)
      | [sc,n] => do
        unless s.schemas.contains sc do err "3F000"
        unless s.usableSchemas.contains sc do err "42501"
        pure ([sc],n)
      | _ => outside "database-qualified composite type"
    unless l.closedTypes.contains n do outside "complete composite type names"
    let some ty := schemas.findSome? (fun sc => l.types.find? (·.id == ⟨sc,n⟩)) | err "42704"
    unless ty.freestanding do err "42809"
    unless ty.usable do err "42501"
    unless t.parents.isEmpty do err "42809"
    unless t.fields.map (·.toPhysicalField) == ty.fields do err "42804"
    return ty.id
  if name.isNone && t.ofType.isNone then err "42809"
  return {s with relationships := some (replaceLinks l {t with ofType})}

private def inheritTable (s : State) (r : Relation) (add : Bool) (name : ForeignRelationName) : Eval State := do
  unless ["r","p","f"].contains r.kind do err "42809"
  let some l := s.relationships | outside "table inheritance and physical attributes"
  let some t := l.tables.find? (·.id == r.id) | outside "child inheritance inventory"
  if t.partition || (add && (t.ofType.isSome || r.kind == "p")) then err "42809"
  let some parent ← findRelation s name false | err "42P01"
  let some p := l.tables.find? (·.id == parent.id) | outside "parent inheritance inventory"
  unless ["r","p","f"].contains parent.kind do outside "inheritance parent relation kind"
  if add then
    unless s.superuser || parent.owned do err "42501"
    unless t.permanent && p.permanent do outside "temporary inheritance"
    if parent.kind == "p" || p.partition then err "42809"
    if t.id == p.id then err "42P07"
    if r.hasChildren then outside "descendant graph for inheritance cycle detection"
    if t.transitionTrigger then err "0A000"
    if t.parents.contains p.id then err "42P07"
  else unless t.parents.contains p.id do err "42P01"
  unless parent.constraints.isEmpty do outside "merging inherited constraint identities"
  let mut fields := t.fields
  for source in p.fields do
    let some dest := fields.find? (·.name == source.name) | if add then err "42804" else outside "inherited physical attribute"
    if add then
      unless dest.typeOid == source.typeOid && dest.modifier == source.modifier do err "42804"
      unless dest.collation == source.collation do err "42P21"
      let src ← findColumn parent source.name
      let col ← findColumn r dest.name
      unless (!src.notNull || col.notNull) && src.generated == col.generated do err "42804"
      unless dest.inheritanceCount < 32767 do err "54000"
    else unless dest.inheritanceCount > 0 do outside "inherited attribute count"
    let count := if add then dest.inheritanceCount + 1 else dest.inheritanceCount - 1
    fields := fields.map fun f => if f.name == dest.name then {f with inheritanceCount := count,isLocal := f.isLocal || count == 0} else f
  let parents := if add then t.parents ++ [p.id] else t.parents.erase p.id
  let rels := s.relations.map fun (old : Relation) => if add && old.id == p.id then {old with hasChildren := true} else old
  return {s with relations := rels, relationships := some (replaceLinks l {t with parents,fields})}

/-- A single identity edit or SET NOT NULL preserves all column names and
ordinals. The identity slot carries the sequence and isolation conditions. -/
private def columnCompanion (s : State) (r : Relation) (step : RelationAlterStep) : Eval State := do
  match step with
  | .dropIdentity .. | .changeIdentity .. | .addIdentity .. =>
    if let some next := identityTransition? s r step then return next
    let _ ← alterStep s r step
    -- The only other successful identity action is a guarded no-op.
    return s
  | .legacy (.setNotNull name) =>
    let c ← findColumn r name
    if c.notNull then return s
    unless r.empty do outside "NOT NULL verification scan"
    let changed := updateColumn r {c with notNull := true}
    return {s with relations := s.relations.map fun old => if old.id == r.id then changed else old}
  | _ => outside "multi-pass ALTER TABLE scheduling"

private def statisticsUpdates (r : Relation) (initial : List ColumnStatistics)
    (steps : List RelationAlterStep) : Eval (List ColumnStatistics) := do
  let mut rows := initial
  for step in steps do
    if let .statistics column n := step then
      let .named name := column | err "0A000"
      if n < -1 then err "22023"
      let _ ← findColumn r name
      let slot := fun (x : ColumnStatistics) => x.table == r.id && x.column == name
      let value := min n 10000
      if rows.any slot then
        rows := rows.map fun x => if slot x then {x with value} else x
      else rows := rows ++ [⟨r.id,name,value⟩]
  return rows

/-- Reuse the individual settings transition on the fields it reads.
Index propagation, trigger/rule lookup, publication and persistence
changes require a larger projection and are excluded here. -/
private def settingUpdates (s : State) (r : Relation) (l : Relationships)
    (settings : List RelationSetting) : Eval (Option (List HeapSettings)) := do
  if settings.isEmpty then return l.settings
  unless settings.all (fun a => a matches .rowSecurity .. | .withoutOids | .storage .. | .compression .. |
      .replicaIdentity .standard | .replicaIdentity .nothing | .replicaIdentity .full) do
    outside "additional setting dependencies"
  if l.indexes.any (·.table == r.id) then outside "index propagation"
  let some heaps := l.settings | outside "heap settings"
  let some h := heaps.find? (·.table == r.id) | outside "target heap settings"
  let catalog : RelationSettingsContract.State :=
    { (default : RelationSettingsContract.State) with lz4 := h.lz4, superuser := s.superuser }
  let parent : RelationSettingsContract.Relation := {
    (default : RelationSettingsContract.Relation) with
    schema := r.id.schema, name := r.id.name, kind := r.kind, owned := r.owned, persistence := "p",
    rowSecurity := h.rowSecurity, forceSecurity := h.forceSecurity, identity := h.replicaIdentity,
    columns := h.columns.map fun a => ⟨a.name,a.ordinal,-1,a.defaultStorage,a.storage,a.compression,false⟩ }
  let result := settings.foldlM (RelationSettingsContract.applyOne catalog) parent
  match result with
  | .error why =>
    unless settings.length == 1 do outside "multiple setting checks"
    match why with
    | .column => err "42703"
    | .feature => err "0A000"
    | .value => err "22023"
    | _ => outside "relation setting preconditions"
  | .ok changed =>
    let output : HeapSettings := { h with
      rowSecurity := changed.rowSecurity, forceSecurity := changed.forceSecurity, replicaIdentity := changed.identity,
      columns := changed.columns.map fun a => ⟨a.name,a.ordinal,a.defaultStorage,a.storage,a.compression⟩ }
    return some (heaps.map fun old => if old.table == r.id then output else old)

/-- Independent metadata passes can be combined on success. If two
could fail, textual order alone does not determine their first error. -/
private def independent {α β} (left : Eval α) (right : Eval β) : Eval (α × β) :=
  match left,right with
  | .ok a, .ok b => .ok (a,b)
  | .error issue, .ok _ | .ok _, .error issue => .error issue
  | .error _, .error _ => outside "competing ALTER TABLE errors"

private def mixedSettings (s : State) (r : Relation) (steps : List RelationAlterStep) : Eval State := do
  let [edit] := steps.filter (fun a => !(a matches .statistics .. | .setting _))
    | outside "multi-pass ALTER TABLE scheduling"
  unless r.kind == "r" && !r.systemProtected && !r.hasChildren do outside "ordinary leaf heap"
  let some l := s.relationships | outside "physical attributes"
  let some t := l.tables.find? (·.id == r.id) | outside "physical table"
  unless t.permanent && !t.partition && !t.transitionTrigger && t.ofType.isNone && t.parents.isEmpty &&
      t.fields.all (fun f => f.isLocal && f.inheritanceCount == 0) do outside "standalone table"
  let cmds := steps.filterMap (fun | .setting value => some value | _ => none)
  let stats : Eval (Option (List ColumnStatistics)) := if steps.any (fun a => a matches .statistics ..) then
      some <$> statisticsUpdates r (l.statistics.getD []) steps else pure l.statistics
  let (after, (statistics, settings)) ← independent (columnCompanion s r edit)
    (independent stats (settingUpdates s r l cmds))
  return {after with relationships := after.relationships.map fun links => {links with statistics, settings}}

def evaluate (s : State) (cmd : RelationAlteration) : Eval State := do
  if let some code := ConstraintActions.relation cmd then err code
  unless legal s do outside "consistent relation catalog"
  match cmd.target with
  | .allInTablespace src roles dest _ =>
    unless s.tablespaces.contains src && s.tablespaces.contains dest do err "42704"
    unless roles.isEmpty || (src == dest && s.superuser &&
        roles.all (fun role => role matches .currentUser | .currentRole | .sessionUser)) do
      outside "tablespace role selection"
    if src == "pg_global" || dest == "pg_global" then err "22023"
    unless dest == s.defaultSpace || s.writableSpaces.contains dest do err "42501"
    if src == dest then return s
    outside "tablespace-wide relation and locking inventory"
  | .relation guarded _ name steps =>
    let some r ← findRelation s name guarded | return s
    unless RelationSettingsContract.accepts cmd.kind r.kind do err "42809"
    unless r.owned || s.superuser do err "42501"
    match steps with
    | [_] | [.logged true,_] => pure ()
    | _ => return ← mixedSettings s r steps
    let step ← match steps with
      | [step] => pure step
      | [.logged true,step] => do
        -- SET LOGGED on an already permanent standalone heap contributes
        -- no rewrite. Do not generalize to arbitrary textual action order.
        unless ["r","p","S"].contains r.kind do err "42809"
        match step with
        | .dropExpression .. | .validateConstraint .. | .dropConstraint .. | .alterConstraint ..
        | .ofType none | .accessMethod _ | .changeIdentity .. | .dropIdentity .. =>
          -- These metadata-only actions have separate dependency checks.
          -- SET LOGGED is inert on a permanent, uninherited base table.
          let some l := s.relationships | outside "physical attributes"
          let some t := l.tables.find? (·.id == r.id) | outside "physical table"
          unless r.kind == "r" && t.permanent && !t.partition && !t.transitionTrigger &&
              t.parents.isEmpty && !r.hasChildren do outside "persistence change"
        | _ => discard (plainHeap s r)
        if step matches .logged _ | .attach .. | .detach .. then outside "multi-pass ALTER TABLE scheduling"
        pure step
      | _ => outside "multi-pass ALTER TABLE scheduling"
    if r.systemProtected then outside "protected relation"
    match step with
    | .cluster i => return ← cluster s r i
    | .inherit add parent => return ← inheritTable s r add parent
    | .ofType ty => return ← tableOf s r ty
    | _ => pure ()
    if let some code := partitionError? s r name.path step then err code
    if let some result := identityTransition? s r step then return result
    if let .constraint (.key (some n) false distinct (.columns [col]) [] [] [] none) := step then
      return ← addUnique s r n col (distinct == some false)
    if let .dropConstraint n _ cascade := step then
      if let some l := s.relationships then
        if let some j := l.uniqueIndexes.bind fun keys =>
            keys.find? (fun key => key.table == r.id && key.constraintName == n) then
          return ← dropUnique s r l j cascade
    let next ← alterStep s r step
    let mut links := s.relationships
    if let some l := links then
      match step with
      | .constraint (.check rule) =>
        if let some defs := l.int4Checks then
          let bound ← bindCheck s r rule
          links := some {l with int4Checks := some (defs ++ [bound.link])}
      | .dropConstraint n .. =>
        if let some defs := l.int4Checks then
          let kept := defs.filter (fun d => d.table != r.id || d.constraintName != n)
          links := some {l with int4Checks := some kept}
      | _ => pure ()
      if let some t := l.tables.find? (·.id == r.id) then
        if let .legacy (.dropColumn n ..) := step then
          -- Dropped attributes leave attnum holes in pg_attribute.
          let fields := t.fields.filter (·.name != n)
          let types := l.types.map fun (ty : CompositeType) =>
            if !ty.freestanding && ty.id == r.id then {ty with fields := fields.map (·.toPhysicalField)} else ty
          let statistics := l.statistics.map fun rows => rows.filter (fun x => x.table != r.id || x.column != n)
          let int4Values := l.int4Values.map fun rows => rows.filter (fun x => x.table != r.id || x.column != n)
          links := some (replaceLinks {l with types,statistics,int4Values} {t with fields})
        if let .column .. := step then
          if t.ofType.isSome then err "42809"
          if let some c := next.columns[r.columns.length]? then
            let (oid,collation) ← match c.type with
              | "int2" => pure (21,0) | "int4" => pure (23,0) | "int8" => pure (20,0)
              | "bool" => pure (16,0) | "text" => pure (25,100) | "_int4" => pure (1007,0)
              | _ => outside "new physical column type"
            let field : InheritanceField := ⟨⟨c.name,oid,-1,collation⟩,0,true⟩
            let fields := t.fields ++ [field]
            let types := l.types.map fun (ty : CompositeType) =>
              if !ty.freestanding && ty.id == r.id then {ty with fields := fields.map (·.toPhysicalField)} else ty
            links := some (replaceLinks {l with types} {t with fields})
    return {s with relationships := links, relations := s.relations.map fun old => if old.id == r.id then next else old}

def Transition (s : State) (cmd : RelationAlteration) (after : State) :=
  legal s = true ∧ evaluate s cmd = .ok after ∧ legal after = true ∧ Prerequisites.Admissible cmd

structure Certificate (s : State) (cmd : RelationAlteration) where
  after : State
  valid : Transition s cmd after

/-- A guarded skip has no bound condition. Use the same target lookup
and expression binding as the successful transition. -/
def Certificate.checkCondition? {s cmd} (cert : Certificate s cmd) : Option CheckCondition := do
  let .relation guarded _ name steps := cmd.target | none
  if let [.validateConstraint n] := (match steps with | [.logged true,a] => [a] | _ => steps) then
    let .ok (some r) := findRelation s name guarded | none
    let c ← r.constraints.find? (·.name == n)
    guard (!c.validated && !r.empty)
    let d ← storedCheck? s r n
    let p ← d.comparison?
    return ⟨r.id,n,p,d.attnum,true⟩
  let rule ← match steps with
    | [.constraint (.check rule)] | [.logged true,.constraint (.check rule)] => some rule
    | _ => none
  let .ok (some r) := findRelation s name guarded | none
  let bound ← (bindCheck s r rule).toOption
  guard (cert.after.relations.any fun t => t.id == r.id &&
    t.constraints == [⟨bound.name,"c",bound.validated,false,false,true⟩])
  return bound

theorem noSuccessor {s cmd code} (h : evaluate s cmd = .error (.rejected code)) :
    ¬ ∃ after, Transition s cmd after := by
  rintro ⟨_,_,applied,_⟩
  rw [h] at applied
  contradiction
theorem noSuccessor_of_action (h : ConstraintActions.relation cmd = some code) :
    ¬ ∃ after, Transition s cmd after := by
  apply noSuccessor (code := code)
  unfold evaluate
  rw [h]
  rfl

/-- A closed list of physical user attributes determines these errors
on an ordinary leaf table, before default, identity or rewrite metadata
can affect the outcome. -/
inductive AttributeFailure (columns : List Name) : RelationAlterStep → String → Prop where
  | foreignOpts : AttributeFailure columns (.foreignOptions col options) "42809"
  | missing (absent : n ∉ columns) (plain : n ∉ ["ctid","xmin","xmax","cmin","cmax","tableoid"])
      (consumes : (∃ guard, step = .dropExpression n guard) ∨
        (∃ guard, step = .dropIdentity n guard) ∨
        (∃ edits, step = .changeIdentity n edits) ∨ (∃ b edits, step = .addIdentity n b edits)) :
      AttributeFailure columns step "42703"

private def missingAttribute (cols : List Name) (n : Name) (step : RelationAlterStep)
    (prove : n ∉ cols → n ∉ ["ctid","xmin","xmax","cmin","cmax","tableoid"] →
      AttributeFailure cols step "42703") : Option {code // AttributeFailure cols step code} :=
  if h : n ∉ cols ∧ n ∉ ["ctid","xmin","xmax","cmin","cmax","tableoid"] then
    some ⟨_,prove h.1 h.2⟩
  else none

def attributeFailure? (cols : List Name) : (step : RelationAlterStep) →
    Option {code // AttributeFailure cols step code}
  | .foreignOptions .. => some ⟨_,.foreignOpts⟩
  | .dropExpression n b =>
    missingAttribute cols n _ fun h ok => .missing h ok (.inl ⟨b,rfl⟩)
  | .dropIdentity n b =>
    missingAttribute cols n _ fun h ok => .missing h ok (.inr (.inl ⟨b,rfl⟩))
  | .changeIdentity n edits =>
    missingAttribute cols n _ fun h ok => .missing h ok (.inr (.inr (.inl ⟨edits,rfl⟩)))
  | .addIdentity n b edits =>
    missingAttribute cols n _ fun h ok => .missing h ok (.inr (.inr (.inr ⟨b,edits,rfl⟩)))
  | _ => none

private theorem AttributeFailure.first {s : State} {r : Relation} (h : AttributeFailure cols step code)
    (path : List Name) (heap : r.kind = "r") (ordinary : r.systemProtected = false)
    (leaf : r.hasChildren = false) (fields : r.columns.map (·.name) = cols) :
    partitionError? s r path step = none ∧ identityTransition? s r step = none ∧
    alterStep s r step = .error (.rejected code) := by
  cases h with
  | foreignOpts =>
    simp [partitionError?,identityTransition?,alterStep,heap,ordinary,leaf,Bind.bind,Except.bind,err]
  | @missing n step absent plain consumes =>
    have miss : r.columns.find? (·.name == n) = none := by
      rw [List.find?_eq_none]
      intro a member eq
      exact absent (fields ▸ List.mem_map.mpr ⟨a,member,eq_of_beq eq⟩)
    have bad : findColumn r n = .error (.rejected "42703") := by
      simp [findColumn,miss,err,plain]
    rcases consumes with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,_,rfl⟩ <;>
      simp [partitionError?,identityTransition?,alterStep,heap,ordinary,leaf,bad,miss,
        Bind.bind,Except.bind]

theorem AttributeFailure.rejects (h : AttributeFailure cols step code)
    (s : State) (c : RelationAlteration) (wf : legal s = true) (raw : ConstraintActions.relation c = none)
    (target : c.target = .relation guarded inh name [step])
    (found : findRelation s name guarded = .ok (some r))
    (heap : r.kind = "r") (ordinary : r.systemProtected = false) (leaf : r.hasChildren = false)
    (fields : r.columns.map (·.name) = cols) (kind : RelationSettingsContract.accepts c.kind r.kind = true)
    (owner : (r.owned || s.superuser) = true) : evaluate s c = .error (.rejected code) := by
  obtain ⟨part,identity,bad⟩ := h.first (s := s) name.path heap ordinary leaf fields
  simp only [evaluate,raw,wf,target,found,kind,owner,ordinary,part,identity,bad,
    Bind.bind,Except.bind,pure,Except.pure,↓reduceIte,Bool.false_eq_true]
  cases h with
  | foreignOpts => rfl
  | missing _ _ acts =>
    rcases acts with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl

/-! The internal dependency of an identity sequence determines two
mutually exclusive attribute cases. Ordinary ownership of a serial
sequence is not an internal dependency. -/
namespace IdentityGuard

inductive Test where
  | edit (edits : List ColumnIdentityEdit)
  | dropIdentity (guarded : Bool)
  | dropExpression (guarded : Bool)
  deriving Repr, BEq

def Test.step (n : Name) : Test → RelationAlterStep
  | .edit edits => .changeIdentity n edits
  | .dropIdentity g => .dropIdentity n g
  | .dropExpression g => .dropExpression n g

def Test.steps (n : Name) (preLog : Bool) (t : Test) : List RelationAlterStep :=
  if preLog then [.logged true,t.step n] else [t.step n]

/-- The observed bit for which this test produces an error or guarded no-op.
An identity column cannot also have a stored generation expression. -/
def Test.identityBit : Test → Bool
  | .dropExpression _ => true
  | _ => false

def Test.unchanged : Test → Bool
  | .dropIdentity b | .dropExpression b => b
  | .edit _ => false

/-- A permanent table has no persistence work to schedule for a leading
SET LOGGED. The metadata pass still requires its physical table record. -/
def Prepared (s : State) (r : Relation) (preLog : Bool) :=
  preLog = true → ∃ l t, s.relationships = some l ∧
    l.tables.find? (·.id == r.id) = some t ∧ t.permanent = true ∧
    t.partition = false ∧ t.transitionTrigger = false ∧ t.parents = []

/-- No occupied identity slot is compatible with a non-identity column.
An unoccupied slot (for a possible future sequence) is harmless. -/
def NoSequence (s : State) (r : Relation) (n : Name) :=
  ∀ l slots slot, s.relationships = some l → l.identitySlots = some slots →
    slots.find? (fun x => x.table == r.id && x.column == n) = some slot → slot.owned = none

private theorem absent_slot (h : NoSequence s r n) (xs : List ColumnIdentityEdit) (g : Bool) :
    identityTransition? s r (.changeIdentity n xs) = none ∧
    identityTransition? s r (.dropIdentity n g) = none := by
  cases l : s.relationships with
  | none => simp [identityTransition?,l]
  | some links =>
    cases i : links.identitySlots with
    | none => simp [identityTransition?,l,i]
    | some slots =>
      cases found : slots.find? (fun x => x.table == r.id && x.column == n) with
      | none => simp [identityTransition?,l,i,found]
      | some slot =>
        have no := h links slots slot l i found
        cases a : r.columns.find? (·.name == n) <;> simp [identityTransition?,l,i,found,no,a]

structure Completion (s : State) (cmd : RelationAlteration) (n : Name) (ordinal : Nat)
    (id : TypeId) (preLog : Bool) (test : Test) where
  legalBefore : legal s = true
  protectedByIfExists : Bool
  name : ForeignRelationName
  inheritance : TruncateInheritance
  target : cmd.target = .relation protectedByIfExists inheritance name (test.steps n preLog)
  relation : Relation
  resolved : findRelation s name protectedByIfExists = .ok (some relation)
  key : relation.id = id
  unique : ∀ x ∈ s.relations, (x.id == relation.id) = true → x = relation
  heap : relation.kind = "r"
  accepts : cmd.kind = .table
  owned : (relation.owned || s.superuser) = true
  ordinary : relation.systemProtected = false
  leaf : relation.hasChildren = false
  ready : Prepared s relation preLog
  column : Attribute
  resolvedColumn : relation.columns.find? (·.name == n) = some column
  number : column.ordinal = ordinal
  identity : column.identity.isEmpty = !test.identityBit
  disjoint : column.identity.isEmpty = false → column.generated.isEmpty = true
  slots : column.identity.isEmpty = true → NoSequence s relation n

private theorem evaluate_one (c : Completion s cmd n ord identKey preLog t)
    (raw : ConstraintActions.relation cmd = none)
    (prep : partitionError? s c.relation c.name.path (t.step n) = none)
    (seq : identityTransition? s c.relation (t.step n) = none)
    (checked : alterStep s c.relation (t.step n) =
      if t.unchanged then .ok c.relation else .error (.rejected "55000")) :
    evaluate s cmd = if t.unchanged then .ok s else .error (.rejected "55000") := by
  have same : (s.relations.map fun old => if old.id == c.relation.id then c.relation else old) =
      s.relations := by
    rw [List.map_congr_left (g := _root_.id) (by
      intro x hx
      simp only [_root_.id]
      split
      · next e => exact (c.unique x hx e).symm
      · rfl)]
    exact List.map_id _
  have valid : RelationSettingsContract.accepts cmd.kind c.relation.kind = true := by
    rw [c.accepts]; rfl
  have bound := c.target
  have live := c.resolved
  have ready := c.ready
  have owned := c.owned
  have legalBefore := c.legalBefore
  have ordinary := c.ordinary
  have heap := c.heap
  have leaf := c.leaf
  generalize ht : t.unchanged = keep at checked ⊢
  cases preLog with
  | false =>
    cases t <;> simp only [Test.step] at prep seq checked <;>
      simp only [evaluate,raw,legalBefore,bound,live,Test.steps,Test.step,valid,ordinary,
        owned,prep,seq,checked,Bind.bind,Except.bind,pure,Except.pure,↓reduceIte,
        Bool.false_eq_true] <;>
      cases keep <;> simp only [↓reduceIte,Bool.false_eq_true,same] <;>
      split <;> first | rfl | split <;> rfl
  | true =>
    obtain ⟨l,tab,e,f,p,q,tr,pa⟩ := ready rfl
    rw [heap] at valid
    cases t <;> simp only [Test.step] at prep seq checked <;>
      simp only [evaluate,raw,legalBefore,bound,live,Test.steps,Test.step,valid,ordinary,
        owned,prep,seq,checked,Bind.bind,Except.bind,pure,Except.pure,↓reduceIte,
        e,f,heap,leaf,p,q,tr,pa,Bool.false_eq_true] <;>
      cases keep <;> simp [same,← e]

theorem Completion.transfer (c : Completion s cmd n ord identKey preLog t)
    (raw : ConstraintActions.relation cmd = none) :
    evaluate s cmd = if t.unchanged then .ok s else .error (.rejected "55000") := by
  have found : findColumn c.relation n = .ok c.column := by
    simp [findColumn,c.resolvedColumn]; rfl
  have heap := c.heap
  have ordinary := c.ordinary
  have leaf := c.leaf
  have ident := c.identity
  have none := c.slots
  have exclusive := c.disjoint
  apply evaluate_one c raw
  · cases t <;> simp [Test.step,partitionError?]
  · cases t with
    | edit edits => exact (absent_slot (none ident) edits false).1
    | dropIdentity g => exact (absent_slot (none ident) [] g).2
    | dropExpression _ => simp [Test.step,identityTransition?]
  · cases t with
    | edit edits =>
      simp only [Test.identityBit,Bool.not_false] at ident
      simp [Test.step,Test.unchanged,alterStep,ordinary,leaf,heap,found,ident,Bind.bind,Except.bind,err]
    | dropIdentity g =>
      simp only [Test.identityBit,Bool.not_false] at ident
      cases g <;> simp [Test.step,Test.unchanged,alterStep,ordinary,leaf,heap,found,ident,
        Bind.bind,Except.bind,err] <;> rfl
    | dropExpression g =>
      have plain := exclusive ident
      cases g <;> simp [Test.step,Test.unchanged,alterStep,ordinary,leaf,heap,found,plain,
        Bind.bind,Except.bind,err] <;> rfl

theorem Completion.refutes (c : Completion s cmd n ord identKey preLog t)
    (raw : ConstraintActions.relation cmd = none) (bad : t.unchanged = false) :
    ¬ ∃ after, Transition s cmd after := by
  have err := c.transfer raw
  rw [bad] at err
  exact noSuccessor (code := "55000") err

theorem Completion.preserved (c : Completion s cmd n ord identKey preLog t)
    (raw : ConstraintActions.relation cmd = none) (good : t.unchanged = true)
    (admitted : Prerequisites.Admissible cmd) :
    Transition s cmd s := by
  have ok := c.transfer raw
  rw [good] at ok
  exact ⟨c.legalBefore,ok,c.legalBefore,admitted⟩

end IdentityGuard

end SQLean.RelationAlterContract
