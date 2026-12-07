import SQLean.DDLContract.Spec

namespace SQLean.IndexContract
open Advanced SelectContract

def profileName := "sqlean-pg16-column-index-v0.1"

structure ObjectName where
  schema : Name
  name : Name
  deriving BEq, DecidableEq, Repr, Inhabited

structure Key where
  column : Name
  opclass : Name
  collation : Option String
  descending : Bool
  nullsFirst : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Standalone, valid, ready, immediate B-tree indexes. Constraint-owned
indexes keep their own identities in the table metadata. INCLUDE attributes
do not belong to unique-key inference. -/
structure Entry where
  schema : Name
  name : Name
  table : Name
  unique : Bool
  nullsNotDistinct : Bool
  keys : List Key
  includes : List Name
  method : Name := "btree"
  immediate : Bool := true
  deriving BEq, DecidableEq, Repr, Inhabited

structure State where
  indexes : List Entry
  otherRelations : List ObjectName
  deriving BEq, DecidableEq, Repr, Inhabited

def object (t : CatalogTable) (n : Name) : ObjectName := ⟨t.schema.getD "public", n⟩

def objectNames (tables : Catalog) (state : State) : List ObjectName :=
  (tables.flatMap fun t => (t.name :: t.namedKeys.map Prod.fst).map (object t)) ++
    state.indexes.map (fun i => ⟨i.schema, i.name⟩) ++ state.otherRelations

def ordinaryName (n : ObjectName) : Bool :=
  DDLContract.exactName n.name && DDLContract.exactName n.schema && !n.schema.startsWith "pg_" && n.schema != "information_schema"

def defaultClass : ScalarType → Option String
  | .catalogAtom _ => none
  | .array t => if t.orderable then some "array_ops" else none
  | .json => none | .jsonb => some "jsonb_ops"
  | .smallInt => some "int2_ops" | .int32 => some "int4_ops" | .int64 => some "int8_ops"
  | .real => some "float4_ops" | .doublePrecision => some "float8_ops" | .numeric _ | .negativeScaleNumeric .. => some "numeric_ops"
  | .text | .varchar _ => some "text_ops" | .char _ => some "bpchar_ops" | .name => some "name_ops"
  | .bool => some "bool_ops" | .bit _ => some "bit_ops" | .varbit _ => some "varbit_ops"
  | .date => some "date_ops" | .time _ => some "time_ops" | .timeTZ _ => some "timetz_ops"
  | .timestamp _ => some "timestamp_ops" | .timestampTZ _ => some "timestamptz_ops"
  | .interval _ | .intervalRange .. => some "interval_ops" | .uuid => some "uuid_ops" | .bytea => some "bytea_ops"

/-- Static identities for built-in default B-tree classes and collations. A
specified class must resolve to the same pg_catalog class as the default. -/
def resolveKey (profile : Profile) (table : CatalogTable) (k : IndexColumn) : Option Key := do
  let c ← table.columns.find? (fun c => c.name == k.name)
  let t ← concreteType c.type
  let op ← defaultClass t
  guard (k.opclass.all fun path => path == [op] || path == ["pg_catalog", op])
  let coll ← match k.collation with
    | none => pure (tableColumnCollation table c t)
    | some path => do
      guard t.collatable
      pure (some (← profile.collations.lookup path).id)
  let desc := k.descending.getD false
  return ⟨c.name, op, coll.map CollationId.label, desc, k.nullsFirst.getD desc⟩

def keyColumns (entry : Entry) := (entry.keys.map Key.column).eraseDups

def entryValid (p : Profile) (tables : Catalog) (e : Entry) : Bool := Id.run do
  let [table] := tables.filter (fun t => object t t.name == ⟨e.schema, e.table⟩) | return false
  return e.method == "btree" && e.immediate && !e.keys.isEmpty && e.keys.length + e.includes.length ≤ 32 &&
    e.includes.all (fun n => table.columns.any (fun c => c.name == n)) &&
    e.keys.all (fun k => table.columns.any fun c => c.name == k.column &&
      (concreteType c.type).any fun t => defaultClass t == some k.opclass &&
        match k.collation with
        | none => !t.collatable
        | some id => t.collatable && p.collations.entries.any fun entry =>
          entry.id.label == id && entry.eligible p.collations.encoding) &&
    (!e.unique || table.keys.contains (keyColumns e))

def inventory (p : Profile) (tables : Catalog) (state : State) : Bool :=
  let objects := objectNames tables state
  objects.all ordinaryName && objects.Nodup && state.indexes.all (entryValid p tables) &&
  tables.all fun t =>
    let registered := t.namedKeys.map Prod.snd
    let standalone := (state.indexes.filter fun e => e.unique && object t t.name == ⟨e.schema,e.table⟩).map keyColumns
    (t.primaryKey.isEmpty || registered.contains t.primaryKey) &&
    t.uniqueKeys.all (fun key => registered.contains key || standalone.contains key) &&
    t.columns.all (fun c => !(c.primaryKey || c.unique) || registered.contains [c.name])

def clip (s : String) (limit : Nat) : String := Id.run do
  let mut bytes := 0
  let mut out := ""
  for c in s.toList do
    bytes := bytes + c.utf8Size
    if bytes > limit then break
    out := out.push c
  return out

private def indexColumnNames (cols : List Name) := cols.foldl (init := ([] : List Name)) fun seen name =>
  let n := ((List.range (seen.length + 1)).map fun i => if i == 0 then name else
    clip name (63 - (toString i).utf8ByteSize) ++ toString i).find? (fun candidate => !seen.contains candidate)
  seen ++ [n.getD name]

/-- PostgreSQL makeObjectName shortens the longer component one byte at a
time, breaking ties by shortening the column component before UTF-8 clipping. -/
private def generatedName (table addition label : String) : Name := Id.run do
  let mut a := table.utf8ByteSize
  let mut b := addition.utf8ByteSize
  for _ in [:a + b - (63 - label.utf8ByteSize - 2)] do
    if a > b then a := a - 1 else b := b - 1
  return clip table a ++ "_" ++ clip addition b ++ "_" ++ label

def indexName (tables : Catalog) (state : State) (table : CatalogTable) (cmd : CreateIndex) : Option Name := do
  if let some explicit := cmd.name then return explicit
  let mut addition := ""
  for n in indexColumnNames ((cmd.keys.map IndexColumn.name) ++ cmd.includes) do
    addition := if addition.isEmpty then n else addition ++ "_" ++ n
    if addition.utf8ByteSize ≥ 64 then break
  let known := objectNames tables state
  ((List.range (known.length + 1)).map (fun i => generatedName table.name addition
    (if i == 0 then "idx" else "idx" ++ toString i))).find? (fun n => !known.contains (object table n))

def updatedTables (tables : Catalog) (t : CatalogTable) (e : Entry) : Catalog :=
  if e.unique && !t.keys.contains (keyColumns e) then
    DDLContract.replaceTable tables t {t with uniqueKeys := t.uniqueKeys ++ [keyColumns e]}
  else tables

def matchesTarget (cmd : CreateIndex) (table : CatalogTable) : Bool :=
  table.name == cmd.table && match cmd.schema with
    | none => table.exposeUnqualified
    | some n => table.schema.getD "public" == n

structure DefinitionValid (profile : Profile) (tables : Catalog) (state : State) (cmd : CreateIndex)
    (t : CatalogTable) (e : Entry) : Prop where
  target : tables.filter (matchesTarget cmd) = [t]
  method : cmd.method.getD "btree" = "btree"
  offline : cmd.concurrently = false
  keyCount : cmd.keys ≠ [] ∧ cmd.keys.length + cmd.includes.length ≤ 32
  payload : cmd.includes.all (fun n => t.columns.any (fun c => c.name == n)) = true
  keys : cmd.keys.mapM (resolveKey profile t) = some e.keys
  name : indexName tables state t cmd = some e.name
  ordinary : ordinaryName (object t e.name) = true
  descriptor : e = ⟨t.schema.getD "public", e.name, t.name, cmd.unique, cmd.nullsNotDistinct.getD false, e.keys, cmd.includes, "btree", true⟩

inductive Transition (profile : Profile) (tables : Catalog) (before : State) (cmd : CreateIndex) :
    Bool → Entry → Catalog → State → List OutputColumn → Prop where
  | create (definition : DefinitionValid profile tables before cmd t e)
      (fresh : (objectNames tables before).contains (object t e.name) = false) :
      Transition profile tables before cmd true e (updatedTables tables t e) {before with indexes := before.indexes ++ [e]} []
  | skip (definition : DefinitionValid profile tables before cmd t e) (conditional : cmd.ifNotExists = true)
      (present : (objectNames tables before).contains (object t e.name) = true) :
      Transition profile tables before cmd false e tables before []

structure Certificate (profile : Profile) (tables : Catalog) (environment : Option State) (cmd : CreateIndex) where
  before : State
  supplied : environment = some before
  created : Bool
  requested : Entry
  afterTables : Catalog
  after : State
  beforeInventory : inventory profile tables before = true
  afterInventory : inventory profile afterTables after = true
  beforeEnvironment : WellFormedEnvironment tables [] ∧ CollationEnvironment profile tables ∧ SupportedEnvironment tables []
  afterEnvironment : WellFormedEnvironment afterTables [] ∧ CollationEnvironment profile afterTables ∧ SupportedEnvironment afterTables []
  valid : Transition profile tables before cmd created requested afterTables after []

end SQLean.IndexContract
