import SQLean.DDLContract.StorageProperties
import SQLean.DDLContract.HeapSettings
import SQLean.DDLContract.DeclarationShape

/-! Necessary properties of a newly registered declaration. A guarded
command may instead skip an existing relation before expansion. -/
namespace SQLean.DDLContract.CreationPrerequisites
open Advanced

def checkMarker : CreateTableElement → Bool
  | .rule ⟨_,.check .setToDefault,_⟩ => true
  | _ => false

def marker : PartitionDatum → Bool
  | .value .setToDefault => true
  | _ => false

def boundMarker : TableOrigin → Bool
  | .partition _ (.list es) => es.any (fun e => e matches .setToDefault)
  | .partition _ (.range lo hi) => lo.any marker || hi.any marker
  | _ => false

def overrides (c : CreateTable) : List Name :=
  match c.options.origin with
  | .typed _ => c.options.declarations.filterMap fun
    | .overrideColumn n _ _ => some n
    | _ => none
  | _ => []

/-- A temporary partition needs a temporary parent in this session.
A new child cannot occupy its parent's relation name there. ON COMMIT
also requires a temporary target, even if the keyword TEMP was omitted. -/
def sameTemporaryParent (c : CreateTable) : Bool :=
  match c.options.origin with
  | .partition ⟨none,n⟩ _ => c.schema.isNone && n == c.name &&
      (c.options.persistence == .temporary || c.options.onCommit.isSome)
  | _ => false

/-- Stock heap reloptions only. Namespaced and access-method-specific
options need the full storage inventory. -/
def unknownOption (o : CreateTableOptions) : Bool :=
  match o.storage with
  | [(n,none)] => o.accessMethod.isNone && o.partitionBy.isNone && o.writtenStorage.isEmpty &&
      !n.contains '.' && n == n.toLower && !TableStorage.heapOptions.contains n
  | _ => false

end SQLean.DDLContract.CreationPrerequisites

namespace SQLean.DDLContract.TableStorage
open Advanced SelectContract TableNamespace

structure CompositeShape where
  id : ObjectName
  /-- Live attributes in attnum order, with default collation and typmod -1. -/
  fields : List (Name × Name)
  usable : Bool
  deriving BEq, Repr, Inhabited
structure Stored where
  id : ObjectName
  persistence : Name
  onCommit : Option Name
  ofType : Option ObjectName
  parents : List ObjectName
  properties : Properties := {}
  deriving BEq, Repr, Inhabited
/-- A premise about the OIDs assigned to every primary and unique index
of the new table. Only their relative order affects the resulting catalog. The names are checked after key allocation. -/
structure IndexOidOrder where
  target : ObjectName
  entries : List (Name × Nat)
  deriving BEq, Repr, Inhabited

/-- Complete distinct key projection of an ordinary default partition.
The caller supplies the values under the same visibility and lock conditions
as the proposed bound check. NULL is a separate value. -/
structure DefaultPartitionKeys where
  parent : ObjectName
  partition : ObjectName
  column : Name
  values : List (Option Int)
  deriving BEq, Repr, Inhabited

/-- User-defined table methods backed by heap_tableam_handler, writable
nondefault tablespaces, and the observed method and optional explicit
tablespace of each covered relation. -/
structure Placement where
  heapMethods : List Name
  writableSpaces : List Name
  targets : List (ObjectName × Name × Option Name)
  deriving BEq, Repr, Inhabited

structure State where
  schemas : List Name
  tempSchema : Option Name
  tempPrivilege : Bool
  builtinNamespace : Bool
  accessMethods : List Name
  tablespaces : List Name
  /-- Permanent, nonpartitioned base tables owned by the actor, with no inheritance-specific defaults,
  checks, generated/identity fields, nondefault collation, storage/compression or dropped slots. -/
  simpleParents : List ObjectName
  /-- Closed direct partition children and native bounds of eligible permanent parents owned by the actor. -/
  partitionTrees : List ObjectName
  compositeTypes : List CompositeShape
  stored : List Stored
  /-- Complete non-table pg_am names and encoding-compatible pg_collation names in this database. -/
  indexAccessMethods : Option (List Name) := none
  collations : Option (List ObjectName) := none
  /-- Build feature and visibility of stock index classes are separate from pg_type. -/
  lz4 : Option Bool := none
  builtinOpclasses : Option Bool := none
  /-- True only for the stock pg_cast inventory, with no added binary,
  implicit, assignment or explicit coercions. -/
  builtinCasts : Option Bool := none
  /-- Complete additional unqualified routine names (beyond the stock PG16
  routines). Extra names are conservative. Absence of this field does not
  discharge a missing-function premise. -/
  additionalRoutines : Option (List Name) := none
  /-- With system modifications disabled, the pg_catalog heap names for which
  relation-level DDL and REFERENCES trigger creation are forbidden. -/
  protectedHeaps : Option (List Name) := none
  /-- Optional assumption for this CREATE only. OID allocation is external. -/
  indexOidOrder : Option IndexOidOrder := none
  defaultPartitionKeys : Option DefaultPartitionKeys := none
  /-- Readable sources with plain live attributes and no defaults, generated
  columns, identity, indexes, statistics, constraints, nondefault storage,
  compression or column comments to copy with LIKE INCLUDING options. -/
  copySources : Option (List ObjectName) := none
  placement : Option Placement := none
  deriving BEq, Repr, Inhabited

private def copyable (st : State) (tables : Catalog) (id : ObjectName) : Bool :=
  let table := tables.find? (fun t => t.schema == some id.1 && t.name == id.2)
  match table, st.stored.find? (·.id == id), st.compositeTypes.find? (·.id == id) with
  | none, none, some _ => true
  | some t, some row, none =>
    t.primaryKey.isEmpty && t.uniqueKeys.isEmpty && t.namedKeys.isEmpty && t.columnCollations.isEmpty &&
    t.columns.all (fun c => !c.primaryKey && !c.unique && c.defaultValue.isNone) &&
    row.properties == {partition := row.properties.partition}
  | _,_,_ => false

def State.coherent (st : State) (s : TableNamespace.State) (tables : Catalog) : Bool :=
  let supplied := fun (id : ObjectName) => tables.any (fun t => t.schema == some id.1 && t.name == id.2)
  st.placement.all (fun p => p.heapMethods.Nodup && p.writableSpaces.Nodup &&
    p.heapMethods.all (fun n => idOK n && st.accessMethods.contains n) &&
    p.writableSpaces.all (fun n => idOK n && st.tablespaces.contains n && !n.startsWith "pg_") &&
    (p.targets.map Prod.fst).Nodup && p.targets.all (fun (id,am,space) =>
      supplied id && (am == "heap" || p.heapMethods.contains am) && space.all p.writableSpaces.contains)) &&
  st.copySources.all (fun ids => ids.Nodup && ids.all (fun id =>
    s.relations.contains id && copyable st tables id)) &&
  st.schemas.Nodup && s.namespaces.all st.schemas.contains && st.tempSchema.all st.schemas.contains &&
  st.additionalRoutines.all (fun names => names.Nodup && names.all idOK) &&
  st.protectedHeaps.all (fun names => names.Nodup && names.all (fun n => s.relations.contains ("pg_catalog",n))) &&
  st.indexAccessMethods.all (fun names => names.Nodup && names.all (!st.accessMethods.contains ·)) &&
  st.collations.all (fun entries => entries.all (fun entry => st.schemas.contains entry.1)) &&
  st.simpleParents.Nodup && st.simpleParents.all supplied &&
  (st.compositeTypes.map (·.id)).Nodup && st.compositeTypes.all (fun t => s.types.contains t.id && (t.fields.map Prod.fst).Nodup) &&
  (st.stored.map (·.id)).Nodup && st.stored.all (fun r => supplied r.id && s.relations.contains r.id &&
    ["p","t","u"].contains r.persistence && r.parents.all s.relations.contains && r.ofType.all s.types.contains &&
    r.properties.sequences.all (fun q => s.relations.contains (r.id.1,q.name))) &&
  st.partitionTrees.Nodup && st.partitionTrees.all (fun id => st.stored.any (fun r => r.id == id && r.properties.partition.isSome))

inductive Error where
  | unsupported | namespace | missingType | permission | missingParent | badStrategy | badCommit | missingMethod | missingSpace
  | constraintAction (code : String)
  | defaultConflict | partitionDefault | partitionType | partitionOverlap | storageOption | partitionSubquery | generatedWindow | ordinary (reason : SchemaCreate.Error)
  deriving BEq, DecidableEq

def refId (inventory : List ObjectName) (path : List Name) (r : TableDefinitionRef) : Option ObjectName :=
  (r.schema.map List.singleton |>.getD path).findSome? fun s => if inventory.contains (s,r.name) then some (s,r.name) else none

def watched (s : TableNamespace.State) (r : TableDefinitionRef) := r.schema.all s.namespaces.contains

def typeColumn (f : Name × Name) : Option Column := do
  let ty ← match f.2 with
    | "int2" => some TypeName.smallInt | "int4" => some .int | "int8" => some .bigInt
    | "text" => some .text | "bool" => some .bool | "bytea" => some .bytea
    | "date" => some .date | "jsonb" => some .jsonb | _ => none
  return {name:=f.1,type:=⟨ty,[]⟩,nullable:=some true}

private def resolveParent (s : TableNamespace.State) (r : TableDefinitionRef) : Except Error ObjectName := do
  unless watched s r do throw .unsupported
  let some id := refId s.relations s.searchPath r | throw .missingParent
  return id

private def inheritedColumns (tables : Catalog) (id : ObjectName) : Except Error (List Column) := do
  let [t] := tables.filter (fun t => t.schema == some id.1 && t.name == id.2) | throw .unsupported
  unless t.columnCollations.isEmpty && t.columns.all (fun c => c.defaultValue.isNone) do throw .unsupported
  return t.columns.map (fun c => {c with primaryKey := false,unique := false,nullable := some (columnNullable t c)})

private def parentColumns (tables : Catalog) (st : State) (id : ObjectName) : Except Error (List Column) := do
  unless st.simpleParents.contains id do throw .unsupported
  inheritedColumns tables id

namespace DefaultPartitionKeys

private def int4 (n : Int) : Bool := -2147483648 ≤ n && n ≤ 2147483647

/-- The column type and comparison class are fixed by childBound.
A range never accepts NULL and its upper endpoint is exclusive. -/
def captures (b : Bound) (k : Option Int) : Bool :=
  if b.kind == "list" then b.values.contains k
  else b.kind == "range" && k.any (fun n => b.lowerLimit.all (· ≤ n) && b.upperLimit.all (n < ·))

private def consistentBound (strategy : Name) (b : Bound) : Bool :=
  if b.kind == "default" then b == {kind:="default"}
  else if b.kind != strategy then false
  else if strategy == "range" then
    b.values.isEmpty && b.lowerLimit.all int4 && b.upperLimit.all int4 && b.nonempty
  else strategy == "list" && b.lowerLimit.isNone && b.upperLimit.isNone && !b.values.isEmpty &&
    decide b.values.Nodup && b.values.all (·.all int4)

/-- Check all registered siblings before relying on the supplied projection.
Only a complete, direct partition tree of ordinary permanent leaves with
the same physical columns and no additional properties is supported. -/
def compatible (facts : DefaultPartitionKeys) (tables : Catalog) (st : State) (root : Stored)
    (strategy : Name) (columns : List Column) (key : PartitionKey)
    (children : List Stored) (bounds : List Bound) : Bool := Id.run do
  let some column := columns[key.attnum-1]? | return false
  let [leaf] := children.filter (fun c => c.properties.bound.any (·.kind == "default")) | return false
  unless root.onCommit.isNone && (strategy == "range" || strategy == "list") &&
      facts.parent == root.id && facts.partition == leaf.id && facts.column == column.name &&
      decide facts.values.Nodup && facts.values.all (fun v => v.all int4 &&
        (v.isSome || column.nullable == some true)) do return false
  -- A propagated index would require a separate creation transition.
  let tree := root.id :: children.map Stored.id
  unless tables.all (fun t =>
      !t.schema.any (fun ns => tree.contains (ns,t.name)) ||
      (t.primaryKey.isEmpty && t.uniqueKeys.isEmpty && t.namedKeys.isEmpty &&
        t.columns.all (fun c => !c.primaryKey && !c.unique))) do return false
  unless bounds.all (consistentBound strategy) &&
      bounds.zipIdx.all (fun (b,i) => !(bounds.drop (i+1)).any (b.overlaps ·)) &&
      facts.values.all (fun value => !bounds.any (fun b => captures b value)) do return false
  for child in children do
    unless child.persistence == "p" && child.onCommit.isNone && child.ofType.isNone &&
        child.parents == [root.id] && child.properties == {bound:=child.properties.bound} &&
        !st.stored.any (fun other => other.parents.contains child.id) do return false
    let .ok fields := inheritedColumns tables child.id | return false
    unless fields == columns do return false
  return true

inductive Assessment (facts : DefaultPartitionKeys) (b : Bound) where
  | clear (noMatch : ¬ ∃ k ∈ facts.values, captures b k = true)
  | conflict (hit : ∃ k ∈ facts.values, captures b k = true)

def assess (facts : DefaultPartitionKeys) (b : Bound) : Assessment facts b :=
  if h : ∃ k ∈ facts.values, captures b k = true then .conflict h else .clear h

end DefaultPartitionKeys

private def childBound (tables : Catalog) (st : State) (id : ObjectName) (clause : TablePartitionBound) :
    Except Error (List Column × Bound) := do
  unless st.partitionTrees.contains id do throw .unsupported
  let [root] := st.stored.filter (·.id == id) | throw .unsupported
  let some (strategy,[key]) := root.properties.partition | throw .unsupported
  unless root.persistence == "p" && root.properties == {partition:=some (strategy,[key])} &&
    root.ofType.isNone && root.parents.isEmpty && key.attnum > 0 && key.expression.isEmpty &&
    key.operatorClass == "int4_ops" && key.collation.isNone do throw .unsupported
  let columns ← inheritedColumns tables id
  unless columns[key.attnum-1]?.any (·.type == ⟨.int,[]⟩) do throw .unsupported
  -- PostgreSQL checks the partition strategy and the number of range
  -- datums before transforming individual DEFAULT markers.
  match clause with
  | .list es =>
    if !es.isEmpty && es.all (fun e => e matches .setToDefault) then
      if strategy == "list" then throw .partitionDefault
      throw (.constraintAction "42P16")
  | .range lo hi =>
    if !lo.isEmpty && !hi.isEmpty && (lo ++ hi).all CreationPrerequisites.marker then
      if strategy == "range" && lo.length == 1 && hi.length == 1 then throw .partitionDefault
      throw (.constraintAction "42P16")
  | _ => pure ()
  let some bound := toBound strategy clause | throw .unsupported
  let children := st.stored.filter (·.parents.contains id)
  let some old := children.mapM (·.properties.bound) | throw .unsupported
  if let some facts := st.defaultPartitionKeys then
    unless facts.compatible tables st root strategy columns key children old do throw .unsupported
  -- check_new_partition_bound runs before check_default_partition_contents.
  unless bound.nonempty && !old.any (·.overlaps bound) do throw .partitionOverlap
  if old.any (·.kind == "default") then
    let some facts := st.defaultPartitionKeys | throw .unsupported
    match facts.assess bound with
    | .conflict _ => throw .defaultConflict
    | .clear _ => pure ()
  return (columns,bound)

structure Result where
  tables : Catalog
  namespaceState : TableNamespace.State
  storage : State

/-- Exact decimal spelling for bounded heap option inputs. The integer parser
also accepts octal, hexadecimal, exponent notation, and rounded fractions;
those forms are left to separate rules when their result can affect a bound. -/
private def decimalRatio (s : String) : Option (Int × Nat) := do
  let neg := s.startsWith "-"
  let plain := if neg then (s.drop 1).toString else s
  let (integer,fraction) ← match plain.splitOn "." with
    | [i] => some (i,"")
    | [i,f] => some (i,f)
    | _ => none
  guard (plain.length ≤ 18 && !integer.isEmpty && (integer == "0" || !integer.startsWith "0") &&
    (integer ++ fraction).toList.all Char.isDigit)
  let value : Int := Int.ofNat (← (integer ++ fraction).toNat?)
  return (if neg then -value else value, 10^fraction.length)

private def heapValue (key value : Name) (toast : Bool) : Except Error Unit := do
  if !heapOptions.contains key then throw .storageOption
  if toast && ["fillfactor","user_catalog_table","autovacuum_analyze_scale_factor"].contains key then throw .storageOption
  if ["autovacuum_enabled","user_catalog_table","vacuum_truncate"].contains key then
    let v := value.trimAscii.toString.toLower
    if ["1","0","on","of","off"].contains v || ["true","false","yes","no"].any
        (fun x => !v.isEmpty && x.startsWith v) then return ()
    throw .storageOption
  if ["fillfactor","autovacuum_analyze_scale_factor","autovacuum_vacuum_cost_delay"].contains key then
    let some (n,base) := decimalRatio value | do
      -- PostgreSQL accepts numeric and selected unit/exponent spellings.
      -- An initial alphabetic word outside the special floats cannot be one.
      if !value.isEmpty && value.toList.all Char.isAlpha &&
          !["nan","inf","infinity"].contains value.toLower then throw .storageOption
      throw .unsupported
    if key == "fillfactor" then
      if base != 1 && n >= 0 then throw .unsupported
      unless n >= 10 * (base : Int) && n ≤ 100 * (base : Int) do throw .storageOption
    else unless n >= 0 && n ≤ 100 * (base : Int) do throw .storageOption
    return ()
  if key == "oids" && !toast && value == "false" then return ()
  throw .unsupported

end SQLean.DDLContract.TableStorage

namespace SQLean.DDLContract.CreationPrerequisites
open Advanced

/-- Heap options have a type and range in addition to a name. Use the same
value check as the storage transition. An unsupported conversion (including
numeric spellings PostgreSQL might round) is never evidence of an error. -/
private def impossibleValue (opt : RelationOption) : Bool := Id.run do
  unless opt.name.all (fun n => exactName n && n.toList.all (fun ch => ch.isAlphanum || ch == '_')) do
    return false
  let (toast,key) ← match opt.name with
    | [k] => pure (false,k)
    | ["toast",k] => pure (true,k)
    | _ => return true
  let value := match opt.value with
    | none => "true"
    | some (.text v) | some (.identifier v) | some (.number v) | some (.keyword v) => v
  -- Quoted identifiers can be clipped by the source scanner.
  if value.utf8ByteSize > 63 || value.contains '\u0000' then return false
  -- The scanner can normalize hex, octal, binary and separated integer
  -- tokens before the heap hook sees them. Only use plain decimal tokens.
  if let some (.number n) := opt.value then
    if n == "-0" then return false
    let digits := if n.startsWith "-" then (n.drop 1).toString else n
    unless digits.toList.all (fun ch => ch.isDigit || ch == '.') &&
        !(digits.length > 1 && digits.startsWith "0" && !digits.startsWith "0.") do return false
  if key == "oids" then return !toast && value == "true"
  -- A decimal just above 100 can round back to the upper double bound.
  -- Short decimal fractions here are farther apart than a double ULP.
  if ["autovacuum_analyze_scale_factor","autovacuum_vacuum_cost_delay"].contains key &&
      value.length > 10 && value.contains '.' then return false
  return TableStorage.heapValue key value toast matches .error .storageOption

def badHeapSettings (o : CreateTableOptions) : Bool := Id.run do
  unless o.accessMethod.isNone && o.partitionBy.isNone do return false
  let entries := if o.writtenStorage.isEmpty then o.storage.map (fun (k,v) =>
    RelationOption.mk [k] (v.map RelationOptionAtom.identifier)) else o.writtenStorage
  return entries.any impossibleValue ||
    decide ((entries.filter (·.name == ["fillfactor"])).length > 1)

/-- In a table default even the first variable or subquery makes the
expression impossible. No function or operator lookup is inferred. -/
private def forbiddenDefault (e : Advanced.Expr) : Bool :=
  let arg := match e with | .aggregate _ a _ => a | _ => e
  match firstInput (fun _ => pure ()) () 64 arg with
  | .ok (.column ..) | .ok .sublink | .ok .defaultMarker => true
  | _ => false

private def incompatible (col : Column) (rules : List TableRule) : Bool :=
  let ids := rules.filter (fun r => r.clause matches .identity ..)
  let computed := rules.filter (fun r => r.clause matches .generated ..)
  let defaults := rules.filter (fun r => r.clause matches .defaultValue ..)
  let serial := (TableStorage.serialType col.type).isSome
  let n := ids.length + computed.length + defaults.length +
    col.defaultValue.toList.length + (if serial then 1 else 0)
  n > 1 || (!ids.isEmpty && (col.nullable == some true ||
    rules.any (fun r => r.clause == .nullable true)))

def impossibleColumn (c : CreateTable) : Bool :=
  c.columns.any (fun col => col.defaultValue.any forbiddenDefault) ||
  c.options.declarations.any fun
    | .column col rules | .modifiedColumn col _ _ rules =>
      incompatible col rules || rules.any (fun r => match r.clause with
        | .defaultValue e => forbiddenDefault e
        | .generated e _ => TableStorage.forbiddenSubquery e || (e matches .rowNumber _)
        | _ => false)
    | .overrideColumn _ _ rules =>
      (c.options.origin matches .partition ..) && rules.any (fun r => r.clause matches .identity ..)
    | _ => false

private def prohibited (r : TableRule) : Bool :=
  match r.clause with
  | .exclude .. => true
  | .check _ => r.attributes.contains .noInherit
  | _ => false

/-- Compare only bare attributes. An expression can reduce to a plain
attribute, so its raw form alone is not evidence of missing coverage. -/
private def missingKey (c : CreateTable) (n : Name) : Bool :=
  exactName n && (c.columns.any (fun col => (col.primaryKey || col.unique) &&
      exactName col.name && col.name != n) ||
    c.constraints.any (fun
      | .primaryKey fields | .unique fields => fields.all exactName && !fields.contains n))

def impossiblePartition (c : CreateTable) : Bool :=
  match c.options.partitionBy with
  | none => false
  | some (strategy,keys) =>
    (strategy.toLower == "list" && keys.length > 1) ||
    (c.options.origin == .ordinary && !c.options.inherits.isEmpty) ||
    c.options.accessMethod.isSome ||
    c.options.declarations.any (fun
      | .rule r => prohibited r
      | .column _ rs | .modifiedColumn _ _ _ rs => rs.any prohibited
      | _ => false) ||
    keys.any (fun key => TableStorage.forbiddenSubquery key.expr ||
      match key.term with
      | .column n => missingKey c n
      | _ => false)

structure Fresh (c : CreateTable) : Prop where
  check : c.options.declarations.any checkMarker = false
  bound : boundMarker c.options.origin = false
  parents : c.options.inherits.Nodup
  attributes : (overrides c).Nodup
  placement : sameTemporaryParent c = false
  setting : unknownOption c.options = false
  values : badHeapSettings c.options = false
  columns : impossibleColumn c = false
  partition : impossiblePartition c = false
  bounds : DeclarationShape.compatibleBounds c.options.origin = true
  storage : DeclarationShape.badStorage c = false
  binding : DeclarationShape.badBinding c = false

inductive Admissible (c : CreateTable) : Prop where
  | skip (guarded : c.ifNotExists = true)
  | create (requirements : Fresh c)

end SQLean.DDLContract.CreationPrerequisites

namespace SQLean.DDLContract.TableStorage
open Advanced SelectContract TableNamespace

private def relationSettings (o : CreateTableOptions) (columns : List Column) : Except Error (List String × List String) := do
  if o.writtenStorage.isEmpty then
    if o.storage.any (fun (k,_) => !heapOptions.contains k) then throw .storageOption
    if let some opts := heapSettings o.storage then return (opts,[])
  if !o.writtenStorage.isEmpty then
    unless o.storage.isEmpty do throw .unsupported
    let legacy := o.writtenStorage.mapM fun opt => do
      let [k] := opt.name | none
      let value ← match opt.value with
        | none => some none
        | some (.number v) =>
          if v.toNat?.any (fun n => toString n != v) then none else some (some v)
        | some (.text v) | some (.keyword v) | some (.identifier v) => some (some v)
      return (k,value)
    if let some opts := legacy.bind heapSettings then return (opts,[])
  let entries := if o.writtenStorage.isEmpty then o.storage.map (fun (k,v) =>
    RelationOption.mk [k] (v.map RelationOptionAtom.identifier)) else o.writtenStorage
  unless o.writtenStorage.isEmpty || o.storage.isEmpty do throw .unsupported
  unless o.origin == .ordinary && o.inherits.isEmpty && o.declarations.isEmpty && o.partitionBy.isNone &&
    o.likeTable.isNone && (columns.map Column.name).Nodup && columns.length ≤ 32 &&
    columns.all (fun c => userColumn c.name && c.defaultValue.isNone && !c.primaryKey && !c.unique &&
      c.type.modifiers.isEmpty && [TypeName.int,.smallInt,.bigInt,.text,.varchar,.bool].contains c.type.name) do throw .unsupported
  unless (entries.map (·.name)).Nodup do throw .unsupported
  let mut heap := []
  let mut aux := []
  for opt in entries do
    let (toast,k) ← match opt.name with
      | [k] => pure (false,k) | ["toast",k] => pure (true,k) | _ => throw .storageOption
    let some raw := opt.value | throw .unsupported
    let v := match raw with | .text v | .number v | .keyword v | .identifier v => v
    heapValue k v toast
    if toast then aux := aux ++ [k ++ "=" ++ v]
    else if k != "oids" then heap := heap ++ [k ++ "=" ++ v]
  -- An unbounded varlena column requires a TOAST relation. The admitted
  -- fixed-width-only shapes cannot approach the TOAST tuple threshold.
  let hasToast := columns.any (fun c => c.type.name == .text || c.type.name == .varchar)
  return (heap,if hasToast then aux else [])

private def indexOptions (st : State) (index : ConstraintIndexOptions) : Except Error (List String) := do
  if let some ts := index.tablespace then
    unless st.tablespaces.contains ts do throw .missingSpace
    unless ts == "pg_default" do throw .unsupported
  let mut opts := []
  unless (index.options.map (·.name)).Nodup do throw .unsupported
  for opt in index.options do
    let [k] := opt.name | throw .unsupported
    let some raw := opt.value | throw .unsupported
    let v := match raw with | .number s | .text s | .keyword s | .identifier s => s
    match k with
    | "fillfactor" =>
      let some n := v.toInt? | throw .unsupported
      unless n ≥ 10 && n ≤ 100 do throw .storageOption
    | "deduplicate_items" => unless ["true","false","on","off"].contains v do throw .unsupported
    | _ => throw .unsupported
    opts := opts ++ [k ++ "=" ++ v]
  return opts

private def fkCode : ReferenceAction → String
  | .noAction => "a" | .restrict => "r" | .cascade => "c"
  | .setNull | .setNullColumns _ => "n" | .setDefault | .setDefaultColumns _ => "d"

private def inetType : DataType := ⟨.named (some "pg_catalog") "inet",[]⟩

/-- Position in REFERENCES determines which attribute is paired with each
local attribute. An index permutation does not reorder these pairs. Only
the disjoint integer and inet families here prove a type mismatch. -/
private def foreignKeyTypes (localType targetType : DataType) : Except Error Unit := do
  let integer := fun (t : DataType) => t.modifiers.isEmpty &&
    [TypeName.int,.smallInt,.bigInt].contains t.name
  if (integer localType && targetType == inetType) || (localType == inetType && integer targetType) then
    throw (.constraintAction "42804")
  unless localType == targetType && (integer localType || localType == inetType ||
    localType == ⟨.text,[]⟩) do throw .unsupported

namespace IndexOidOrder

/-- A total injective assignment to the allocated primary and unique
indexes, using normal PostgreSQL object identifiers. -/
def complete (w : IndexOidOrder) (target : ObjectName) (indexes : List Name) : Bool :=
  let names := w.entries.map Prod.fst
  w.target == target && names.length == indexes.length &&
    decide indexes.Nodup && decide names.Nodup && indexes.all names.contains &&
    decide (w.entries.map Prod.snd).Nodup &&
    w.entries.all (fun (_,oid) => 16384 ≤ oid && oid ≤ 4294967295)

/-- RelationGetIndexList sorts by increasing index OID. For a written
key list, transformFkeyCheckAttrs stops at the first matching immediate
index. Neither declaration order nor the order of this JSON array decides. -/
structure Selection (w : IndexOidOrder) (target : ObjectName) (indexes eligible : List Name) where
  complete : w.complete target indexes = true
  chosen : Name × Nat
  supplied : chosen ∈ w.entries
  usable : chosen.1 ∈ eligible
  first : ∀ other ∈ w.entries, other.1 ∈ eligible → other ≠ chosen → chosen.2 < other.2

theorem Selection.unique (a b : Selection w dest indexes eligible) : a.chosen = b.chosen := by
  by_cases h : a.chosen = b.chosen
  · exact h
  exact (Nat.lt_asymm (a.first _ b.supplied b.usable (Ne.symm h))
    (b.first _ a.supplied a.usable h)).elim

def select? (w : IndexOidOrder) (target : ObjectName) (indexes eligible : List Name) :
    Option (Selection w target indexes eligible) := do
  if allKeys : w.complete target indexes then
    w.entries.findSome? fun entry =>
      if h : entry ∈ w.entries ∧ entry.1 ∈ eligible ∧
          ∀ other ∈ w.entries, other.1 ∈ eligible → other ≠ entry → entry.2 < other.2 then
        some ⟨allKeys,entry,h.1,h.2.1,h.2.2⟩
      else none
  else none

end IndexOidOrder

/-- The target of a self-reference is the table created in the same command.
Its key and index metadata are available before PostgreSQL installs FK triggers. -/
private def selfReference (target : ObjectName) (table : CatalogTable) (props : Properties)
    (onColumn : Option Name) (r : TableRule) (order : Option IndexOidOrder) :
    Except Error StoredConstraint := do
  let .references locals ref keys actions matchType := r.clause | throw .unsupported
  unless ref.name == target.2 && ref.schema.all (· == target.1) &&
    (ref.schema.isSome || table.exposeUnqualified) do throw .unsupported
  let localKeys := onColumn.map List.singleton |>.getD locals
  unless !localKeys.isEmpty && localKeys.Nodup && keys.Nodup do throw .unsupported
  let refKeys := if keys.isEmpty then table.primaryKey else keys
  let some localFields := localKeys.mapM (columnIndex table.columns) | throw (.constraintAction "42703")
  let some targetFields := refKeys.mapM (columnIndex table.columns) | throw (.constraintAction "42703")
  let simple := actions.isEmpty && r.attributes.isEmpty && r.name.isNone && matchType.isNone &&
    localKeys.length ≤ 32 && refKeys.length ≤ 32
  if refKeys.isEmpty then
    unless simple do throw .unsupported
    throw (.constraintAction "42704")
  unless localKeys.length == refKeys.length do throw .unsupported
  -- No written list means the primary index only. For explicit
  -- references, PostgreSQL skips deferrable matches while looking for
  -- an immediate key. Only multiple eligible indexes require an order.
  let candidates := table.namedKeys.filter (fun (_,ns) =>
    if keys.isEmpty then ns == table.primaryKey
    else ns.length == refKeys.length && ns.all refKeys.contains)
  let eligible := candidates.filter (fun (idx,_) =>
    !props.constraints.any (fun c => c.name == idx && c.deferrable))
  if eligible.isEmpty then
    unless simple do throw .unsupported
    throw (.constraintAction (if candidates.isEmpty then "42830" else "55000"))
  let idx ← match eligible with
    | [(name,_)] => pure name
    | _ => do
      if keys.isEmpty then throw .unsupported
      let some witness := order | throw .unsupported
      let some choice := witness.select? target (table.namedKeys.map Prod.fst) (eligible.map Prod.fst)
        | throw .unsupported
      pure choice.chosen.1
  unless (actions.map Prod.fst).Nodup do throw .unsupported
  let update := (actions.lookup false).getD .noAction
  let deletion := (actions.lookup true).getD .noAction
  let subset := match deletion with | .setNullColumns ns | .setDefaultColumns ns => ns.eraseDups | _ => []
  let some setAttrs := subset.mapM (fun n => (columnIndex table.columns n).map Prod.fst) | throw (.constraintAction "42703")
  unless subset.all localKeys.contains do throw (.constraintAction "42P10")
  let some (df,de) := timing r.attributes | throw .unsupported
  let name := r.name.getD (String.intercalate "_" (target.2 :: localKeys ++ ["fkey"]))
  unless exactName name && !props.constraints.any (·.name == name) && !table.namedKeys.any (·.1 == name) do throw .unsupported
  for ((_,l),(_,t)) in localFields.zip targetFields do
    foreignKeyTypes l.type t.type
  let detail : ForeignKeyDetails := ⟨target,refKeys,idx,if matchType == some .full then "f" else "s",
    fkCode update,fkCode deletion,setAttrs⟩
  -- A partitioned root must propagate its FK to future children.
  return ⟨name,"f",df,de,props.partition.isNone,localKeys,none,some detail⟩

private def builtin (path : List Name) (name : Name) : Bool :=
  path == [name] || path == ["pg_catalog",name]

private def smallInteger : Advanced.Expr → Bool
  | .literal (.int n) => n ≤ 2147483647
  | .unary .neg (.literal (.int n)) => n ≤ 2147483648
  | _ => false

/-- Decimal defaults are stored as numeric constants with an assignment
cast. Check the input range of both the exact constant and the target,
without evaluating the cast or pre-rounding the value in the catalog. -/
private def floatDefault (ty : ScalarType) (s : String) : Bool :=
  decimalLexeme s && LiteralInput.classify (.numeric []) s == .accepted &&
    LiteralInput.classify ty s == .accepted

/-- JSONB reads numbers through numeric_in. For a top-level JSON number
with a nonzero whole part, shifting the point by the exponent determines
the exact integral weight and display scale before numeric packing.
Keep malformed input and nested values on the general JSON path. -/
def jsonbDefault (raw : String) : LiteralInput.Outcome := Id.run do
  let outcome := LiteralInput.classify .jsonb raw
  unless outcome == .outside do return outcome
  unless raw.length ≤ 64 && LiteralInput.classify .json raw == .accepted do
    return .outside
  let number := (raw.trimAscii.toString.dropPrefix "-").toString.toLower
  let [mantissa, power] := number.splitOn "e" | return .outside
  let some shift := (power.dropPrefix "+").toString.toInt? | return .outside
  unless shift.natAbs ≤ 9999999 do return .outside
  let (whole,frac) := match mantissa.splitOn "." with
    | [w] => (w,"")
    | [w,f] => (w,f)
    | _ => ("","")
  unless !whole.isEmpty && !whole.startsWith "0" && (whole ++ frac).toList.all Char.isDigit do
    return .outside
  if Int.ofNat whole.length + shift > 131072 || Int.ofNat frac.length - shift > 16383 then
    return .refused "22003"
  return .accepted

/-- A bare NULL default on a built-in base column is discarded by
PostgreSQL's cookDefault path. Keep it until duplicate defaults, identity
and generated attributes have been checked. Domains are not included. -/
private def bareNull (c : Column) : Bool :=
  c.type.modifiers.isEmpty && [TypeName.int,.smallInt,.bigInt,.text,.bool,.real,.doublePrecision].contains c.type.name

/-- The stored default is the original expression. Validate input conversion
and assignment during table creation. Length enforcement, expression evaluation
and NOT NULL checks on an inserted row are separate operations. -/
private def storedDefault (col : Column) (e : Advanced.Expr) : Bool :=
  match concreteType col.type, e with
  | some _, .null => bareNull col
  | some .bool, .literal (.bool _) => true
  | some ty, .literal (.text s) =>
    !s.toList.contains '\u0000' && match ty with
      | .date | .timestamp _ => isoDate s
      | .text | .varchar _ | .char _ | .bit _ | .varbit _
      | .smallInt | .int32 | .int64 | .bool => LiteralInput.classify ty s == .accepted
      | _ => false
  | some (.bit _), .pgScalar (.bitLiteral false s) []
  | some (.varbit _), .pgScalar (.bitLiteral false s) [] =>
    s.toList.all (fun c => c == '0' || c == '1')
  | some .real, .decimal s | some .real, .unary .neg (.decimal s) => floatDefault .real s
  | some .doublePrecision, .decimal s | some .doublePrecision, .unary .neg (.decimal s) =>
    floatDefault .doublePrecision s
  | some .date, .contextValue (.currentTimestamp none)
  | some (.timestampTZ []), .contextValue (.currentTimestamp none) => true
  | some .jsonb, .cast (.literal (.text s)) ⟨.jsonb,[]⟩ =>
    jsonbDefault s == .accepted
  | some .doublePrecision, .call ns [] => builtin ns "random"
  | some .text, .call ns [.literal (.text s),n] =>
    builtin ns "repeat" && !s.toList.contains '\u0000' && smallInteger n
  | some (.timestampTZ _), .call ns [] | some .text, .call ns [] => builtin ns "now"
  | some (.timestamp _), .cast (.call ns []) ⟨.timestamp,[]⟩ => builtin ns "timeofday"
  | some .date, .binary op (.cast (.call ns []) ⟨.date,[]⟩) n =>
    (op == .add || op == .sub) && builtin ns "now" && smallInteger n
  | some .bool, .inList n xs => smallInteger n && !xs.isEmpty && xs.all smallInteger
  | some .int32, .call ns [.literal (.text s)] =>
    builtin ns "length" && !s.toList.contains '\u0000'
  | some .int32, .unary .neg (.literal (.int n)) => n ≤ 2147483648
  | some .smallInt, .literal (.int n) => n ≤ 32767
  | some .int32, .literal (.int n) => n ≤ 2147483647
  | some .int64, .literal (.int n) => n ≤ 9223372036854775807
  | _, _ => false

/-- During cookDefault the new row type is already visible. For a
single int4 attribute, prove both the composite literal framing and
the field input. Do not resolve the cast against a same-named type
earlier in the search path, or an unrelated field projection. -/
private def ownRowDefault (s : TableNamespace.State) (target : ObjectName)
    (cols : List Column) (e : Advanced.Expr) : Bool := Id.run do
  let [col] := cols | return false
  let .fieldSelect (.cast (.literal (.text raw)) ⟨.named ns t,[]⟩) field := e | return false
  unless t == target.2 && field == col.name && col.type == ⟨.int,[]⟩ &&
    refId (s.types ++ [target]) s.searchPath ⟨ns,t⟩ == some target &&
    raw.startsWith "(" && raw.endsWith ")" do return false
  let text := ((raw.drop 1).dropEnd 1).toString
  return !text.isEmpty && text.length ≤ 10 && text.toList.all Char.isDigit &&
    LiteralInput.classify .int32 text == .accepted

/-- The partition classes here are the stock defaults. Their equality
operators and collations agree with the corresponding unique index keys.
An INCLUDE attribute is absent from `namedKeys` and cannot satisfy this
requirement. An expression partition key cannot be covered by a unique
constraint on the underlying columns. -/
private def checkPartitionIndexes (o : CreateTableOptions) (table : CatalogTable)
    (props : Properties) : Except Error Unit := do
  let some (_,written) := o.partitionBy | return ()
  let some (_,partition) := props.partition | throw .unsupported
  if table.namedKeys.isEmpty then return ()
  unless o.likeTable.isNone && o.onCommit.isNone && props.attributes.isEmpty &&
    props.sequences.isEmpty &&
    written.all (fun k => k.collation.isNone && k.opclass.isNone) do throw .unsupported
  for key in partition do
    if key.attnum == 0 then throw (.constraintAction "0A000")
    let some col := table.columns[key.attnum-1]? | throw .unsupported
    unless table.namedKeys.all (fun (_,members) => members.contains col.name) do
      throw (.constraintAction "0A000")

/-- Resolve partition collation after processing all column declarations.
A simple key inherits the attribute collation. So does substr on a text
attribute, unless the expression or the partition element overrides it. -/
private def inheritedCollation (attrs : List (Name × CollationId)) (written : WrittenPartitionKey)
    (key : PartitionKey) : PartitionKey := Id.run do
  if written.collation.isSome || key.collation.isNone then return key
  let name := match written.expr with
    | .column none n none | .call _ [.column none n none,_] => some n
    | _ => none
  let some id := name.bind (fun n => attrs.lookup n) | return key
  return {key with collation := some id.label}

/-- Resolve against the input search path. An earlier ordinary relation
named like a catalog heap must not inherit the catalog protection rule. -/
def protectedCreate (s : TableNamespace.State) (heaps : List Name) (c : CreateTable) : Bool := Id.run do
  unless exactName c.name && !c.ifNotExists && c.constraints.isEmpty &&
      c.columns.length ≤ 32 && (c.columns.map Column.name).Nodup &&
      c.columns.all (fun col => userColumn col.name &&
        (col.type == ⟨.int,[]⟩ || col.type == ⟨.named none "oid",[]⟩) &&
        !col.primaryKey && !col.unique && col.defaultValue.isNone) do return false
  let ns := c.schema.getD s.creationSchema
  if s.relations.contains (ns,c.name) || s.types.contains (ns,c.name) then return false
  if ns == "pg_catalog" then return c.options == {}
  unless ns == s.creationSchema && c.options == {declarations := c.options.declarations} &&
      (ConstraintActions.table c).isNone do return false
  let .rule ⟨none,.references keys ref [] [] none,[]⟩ :: rest := c.options.declarations.reverse
    | return false
  return rest.reverse == c.columns.map (fun col => .column col []) &&
    !keys.isEmpty && keys.Nodup && keys.all (c.columns.map Column.name).contains &&
    refId s.relations s.searchPath ref == some ("pg_catalog",ref.name) &&
    heaps.contains ref.name && c.name != ref.name

/-- Early expression errors need a valid prefix of the traversal, including
the left operand of a Boolean conjunction. Missing names are tested against
the post-creation type inventory with the row type and implicit array added. -/
private def expressionError (s : TableNamespace.State) (target : ObjectName)
    (cols : List Column) (clause : TableClause) : Option Error := do
  let restricted := fun (n : Name) => ["ctid","xmin","xmax","cmin","cmax"].contains n
  let typed := fun (n : Name) (ty : TypeName) => (columnIndex cols n).any (·.2.type == ⟨ty,[]⟩)
  let present := fun (n : Name) => (columnIndex cols n).isSome
  let absent := fun (n : Name) =>
    exactName n && !n.startsWith "_" && n != target.2 &&
    (refId s.types s.searchPath ⟨none,n⟩).isNone
  match clause with
  | .generated (.binary _ (.column none n none) _) true
  | .check (.isNull (.column none n none) _) =>
    guard (restricted n)
    return .constraintAction "42P10"
  | .check (.unary .not (.binary .and (.column none b none)
      (.binary .eq (.cast (.column none n none) _) _))) =>
    guard (restricted n && typed b .bool)
    return .constraintAction "42P10"
  | .check (.binary .eq (.cast (.row xs) ⟨.named none n,[]⟩) _) =>
    guard (absent n && xs.all (fun | .column none col none => present col | _ => false))
    return .missingType
  | .check (.binary .and (.binary .gt (.column none col none) v)
      (.isNull (.cast (.literal (.text _)) ⟨.named none n,[]⟩) _)) =>
    guard (typed col .int && smallInteger v && absent n)
    return .missingType
  | _ => none

/-- In a generation expression tableoid may be compared with a regclass
constant for the newly visible relation itself. Name resolution must include
earlier schemas and reject ambiguous or quoted input spellings. -/
private def selfTableOid (s : TableNamespace.State) (target : ObjectName) (ty : DataType)
    (e : Advanced.Expr) : Option (List String) := do
  let .binary .eq (.column none "tableoid" none)
      (.cast (.literal (.text name)) ⟨.named schema "regclass",[]⟩) := e | none
  guard (ty == ⟨.bool,[]⟩ && schema.all (· == "pg_catalog") &&
    refId (s.types ++ [target]) s.searchPath ⟨schema,"regclass"⟩ == some ("pg_catalog","regclass"))
  -- regclassin accepts a canonical unsigned OID before any relation
  -- lookup. Store the OID itself, even when no relation has this OID.
  if name.length ≤ 10 then
    if let some oid := name.toNat? then
      guard (name == toString oid && 0 < oid && oid ≤ 4294967295)
      return ["tableoid-oid",name]
  guard (name == target.2 && name != "regclass" && exactName name &&
    name.toList.head?.any (fun c => c.isLower || c == '_') &&
    name.toList.all (fun c => c.isLower || c.isDigit || c == '_'))
  guard (refId (s.relations ++ [target]) s.searchPath ⟨none,name⟩ == some target)
  return ["tableoid-self"]

/-- PostgreSQL checks conflicts in transformColumnDefinition before cooking
DEFAULT and CHECK expressions. A repeated clause must still be counted when
the first default is NULL. Check stock column types in declaration order:
an earlier unknown type can preempt a conflict, a later one cannot. -/
private def columnRepetitions (s : TableNamespace.State) (c : CreateTable) : Except Error CreateTable := do
  let o := c.options
  let declared := o.declarations.filterMap fun | .column col _ => some col | _ => none
  unless !o.declarations.isEmpty && o.origin == .ordinary && o.likeTable.isNone &&
    declared == c.columns do return c
  let mut repeatedPrimary := false
  let mut repeatedUnique := false
  let mut entries := []
  for el in o.declarations do
    let .column col rs := el | return c
    let some x := resolveColumn s col | return c
    unless userColumn x.name && decide (DataTypeWellFormed x.type) &&
        [TypeName.int,.smallInt,.bigInt,.bool,.real,.doublePrecision,.numeric,.text,.varchar,
          .char,.date,.timestamp,.timestampTZ,.jsonb].contains x.type.name do return c
    let mut nullability := col.nullable
    let mut defaultSeen := col.defaultValue.isSome
    let mut primary := col.primaryKey
    for r in rs do
      unless r.attributes.isEmpty do return c
      match r.clause with
      | .defaultValue _ =>
        if defaultSeen then throw (.constraintAction "42601")
        defaultSeen := true
      | .nullable flag =>
        if nullability.any (· != flag) then throw (.constraintAction "42601")
        nullability := some flag
      | .check _ => pure ()
      | .key pk none .column index =>
        unless index == {} do return c
        if pk then
          if primary then repeatedPrimary := true
          primary := true
      | .identity _ [] =>
        unless !defaultSeen && [TypeName.int,.smallInt,.bigInt].contains x.type.name do return c
        defaultSeen := true
      | _ => return c
    let redundant := fun (r : TableRule) => col.unique && r == ⟨none,.key false none .column {},[]⟩
    let merge := rs.any redundant
    repeatedUnique := repeatedUnique || merge
    let folded := if merge && col.primaryKey then {col with unique:=false} else col
    entries := (folded, rs.filter (!redundant ·)) :: entries
  -- Index constraints are processed after all column declarations.
  unless o == {persistence:=o.persistence,declarations:=o.declarations} &&
    c.constraints.isEmpty && (c.columns.map Column.name).Nodup do return c
  if repeatedPrimary then throw (.constraintAction "42P16")
  -- transformIndexConstraints coalesces identical unnamed UNIQUE indexes,
  -- preferring a primary key. Only plain single-column repetitions enter
  -- this case, without index options, names, or deferrability clauses.
  if repeatedUnique then
    entries := entries.reverse
    let declarations := entries.map fun (x,rs) => CreateTableElement.column x rs
    return {c with columns:=entries.map Prod.fst, options:={o with declarations}}
  return c

/-- Resolve the table method separately from the heap's reloptions. A name
outside the table-method inventory is missing only if it also fails lookup
among index methods. -/
private def accessMethod (st : State) (o : CreateTableOptions) : Except Error Unit := do
  if let some am := o.accessMethod then
    unless st.accessMethods.contains am do
      if ["btree","hash","gist","spgist","gin","brin"].contains am then throw (.constraintAction "55000")
      let some indexMethods := st.indexAccessMethods | throw .unsupported
      if indexMethods.contains am then throw (.constraintAction "55000")
      throw .missingMethod
    unless am == "heap" || st.placement.any (fun p => p.heapMethods.contains am) do throw .unsupported

/-- A simple LIKE source may be a table, a temporary relation, a
partition root or a composite type. copySources additionally certifies
that including optional attributes has no effect on the copy. -/
private def copyColumns (tables : Catalog) (st : State) (id : ObjectName)
    (including : Bool) : Except Error (List Column) := do
  if !including && st.simpleParents.contains id then return ← parentColumns tables st id
  unless st.copySources.any (·.contains id) do throw .unsupported
  if let some t := st.compositeTypes.find? (·.id == id) then
    unless t.usable do throw .permission
    let some cols := t.fields.mapM typeColumn | throw .unsupported
    return cols
  let some t := tables.find? (fun t => t.schema == some id.1 && t.name == id.2) | throw .unsupported
  unless t.namedKeys.isEmpty && t.primaryKey.isEmpty && t.uniqueKeys.isEmpty &&
      t.columns.all (fun c => !c.primaryKey && !c.unique && c.type == ⟨.int,[]⟩) do throw .unsupported
  inheritedColumns tables id

private def likeColumns (tables : Catalog) (s : TableNamespace.State) (st : State)
    (r : TableDefinitionRef) : Except Error (List Name) := do
  let id ← resolveParent s r
  let cols ← if st.copySources.any (·.contains id) then copyColumns tables st id true else do
    let cols ← parentColumns tables st id
    let some t := tables.find? (fun t => t.schema == some id.1 && t.name == id.2) | throw .unsupported
    unless t.namedKeys.isEmpty && t.primaryKey.isEmpty && t.uniqueKeys.isEmpty &&
        t.columns.all (fun c => !c.primaryKey && !c.unique && c.type == ⟨.int,[]⟩) do throw .unsupported
    pure cols
  return cols.map Column.name

private def checkDefault : CreateTableElement → Bool
  | .rule r => r.attributes.isEmpty && (r.clause matches .check .setToDefault)
  | _ => false

/-- Initial transformation, inheritance lookup, and DefineRelation do not
test the same preconditions. In particular IF NOT EXISTS can skip a command
before OF lookup. Without a skip, OF lookup precedes ON COMMIT and target
duplication. For a partition child, the parent's attributes participate in
the merge before relation creation, but its partition strategy and bound are
checked later. The opening step has already excluded skips. -/
private def creationPrefix (tables : Catalog) (s : TableNamespace.State) (st : State)
    (c : CreateTable) (target : Name) (temp : Bool) : Except Error Unit := do
  let o := c.options
  let occupied := s.relations.contains (target,c.name)
  unless c.constraints.isEmpty && o.partitionBy.isNone && exactName c.name do return ()
  if let .typed r := o.origin then
    unless c.columns.isEmpty && o.inherits.isEmpty && o.likeTable.isNone do return ()
    if r.schema.isNone then return ()
    if r.schema == some "pg_temp" && st.tempSchema != some "pg_temp" then throw .unsupported
    if r.schema.any (fun ns => !st.schemas.contains ns) then throw .namespace
    unless watched s r && exactName r.name do throw .unsupported
    if tables.any (fun t => t.name == r.name && t.schema.any (fun ns => !s.types.contains (ns,t.name))) then
      throw .unsupported
    let some id := refId s.types s.searchPath r | throw .missingType
    -- A table's pg_type row has typtype=c but its pg_class is not relkind=c.
    if st.simpleParents.contains id || st.stored.any (·.id == id) then throw (.constraintAction "42809")
    return ()
  -- PostgreSQL transforms LIKE before DefineRelation checks ON COMMIT.
  -- INHERITS and PARTITION OF instead open their parents after that check.
  -- The IF NOT EXISTS shortcut has already run in opening.
  if !temp && o.onCommit.isSome && o.origin == .ordinary && c.columns.isEmpty then
    let refs := o.likeTable.toList.map Prod.fst ++ o.declarations.filterMap fun
      | .like ref _ => some ref
      | _ => none
    for ref in refs do
      unless exactName ref.name && ref.schema.all exactName do throw .unsupported
      if let some ns := ref.schema then
        if ns == "pg_temp" && st.tempSchema != some ns then throw .unsupported
        unless st.schemas.contains ns do throw .namespace
      let _ ← resolveParent s ref
  let mixed := o.declarations.head?.any (fun d => d matches .like ..)
  unless c.columns.isEmpty || mixed do return ()
  let defaultCheck := o.declarations.length == 1 && o.declarations.all checkDefault
  let override := match o.declarations with
    | [.overrideColumn n _ []] => some n
    | _ => none
  unless o.declarations.isEmpty || defaultCheck || mixed ||
      ((o.origin matches .partition ..) && override.isSome) do return ()
  -- A simple failing CHECK is transformed only after the relation exists.
  if defaultCheck && o == {declarations := o.declarations} then
    if occupied then throw (.ordinary .duplicate)
    if !s.types.contains (target,c.name) then throw (.constraintAction "42601")
    return ()
  if mixed then
    unless o == {declarations := o.declarations} do return ()
    let mut names := []
    for d in o.declarations do
      match d with
      | .like r _ => names := names ++ (← likeColumns tables s st r)
      | .column col [] =>
        unless userColumn col.name && col.type == ⟨.int,[]⟩ && col.defaultValue.isNone do throw .unsupported
        names := names ++ [col.name]
      | _ => unless checkDefault d do throw .unsupported
    if names.length > 1600 then throw .unsupported
    unless names.Nodup do throw (.constraintAction "42701")
    if occupied then throw (.ordinary .duplicate)
    if o.declarations.any checkDefault && !s.types.contains (target,c.name) then
      throw (.constraintAction "42601")
    return ()
  unless o.declarations.isEmpty || override.isSome do return ()
  if !occupied && !(o.origin matches .partition ..) then return ()
  if let some (r,_) := o.likeTable then
    unless occupied && o == {likeTable := o.likeTable} do return ()
    let _ ← likeColumns tables s st r
    throw (.ordinary .duplicate)
  unless temp || o.onCommit.isNone do throw .badCommit
  let mut partitionColumns : Option (List Column) := none
  let mut partitionRoot := false
  let mut wrongParent := false
  if let .partition r _ := o.origin then
    let id ← resolveParent s r
    if st.simpleParents.contains id then
      if st.stored.any (fun x => x.id == id && (x.persistence != "p" || x.properties.partition.isSome)) then
        throw .unsupported
      wrongParent := temp
      partitionColumns := some (← parentColumns tables st id)
    else if st.partitionTrees.contains id then
      partitionRoot := true
      wrongParent := temp
      partitionColumns := some (← inheritedColumns tables id)
    else if st.compositeTypes.any (·.id == id) then
      wrongParent := true
    else if st.tempSchema == some id.1 && st.stored.any (fun t => t.id == id && t.persistence == "t") then
      wrongParent := !temp
      if temp && id != (target,c.name) then return ()
    else return ()
  else if let r :: _ := o.inherits then
    unless o == {inherits := o.inherits} do return ()
    let _ ← resolveParent s r
    unless o.inherits.all (fun ref => refId s.relations s.searchPath ref == some (target,c.name)) &&
        st.simpleParents.contains (target,c.name) do return ()
  if let some ts := o.tablespace then
    unless st.tablespaces.contains ts do throw .missingSpace
    unless st.placement.any (fun p => p.writableSpaces.contains ts) do throw .unsupported
  let _ ← relationSettings o []
  -- DefineRelation checks settings before merging the inherited columns.
  if wrongParent then throw (.constraintAction "42809")
  if let some cols := partitionColumns then
    if let some n := override then
      if !cols.any (·.name == n) then throw (.constraintAction "42703")
  accessMethod st o
  if occupied then throw (.ordinary .duplicate)
  if partitionColumns.isSome && !partitionRoot then
    unless !s.types.contains (target,c.name) do throw .unsupported
    throw (.constraintAction "42P17")
  return ()

/-- Expand mixed plain LIKE clauses in declaration order. PostgreSQL
checks the combined attribute names before creating the new relation. -/
private def expandCopies (tables : Catalog) (s : TableNamespace.State) (st : State)
    (c : CreateTable) : Except Error CreateTable := do
  let .like .. :: _ := c.options.declarations | return c
  unless c.options == {declarations := c.options.declarations} && c.constraints.isEmpty do
    let .like ref _ :: _ := c.options.declarations | throw .unsupported
    let _ ← resolveParent s ref
    throw .unsupported
  let mut cols := []
  for d in c.options.declarations do
    match d with
    | .like r flags =>
      let id ← resolveParent s r
      cols := cols ++ (← copyColumns tables st id (flags.any Prod.fst))
    | .column col [] =>
      unless userColumn col.name && col.type == ⟨.int,[]⟩ && col.defaultValue.isNone &&
          !col.primaryKey && !col.unique && col.nullable.isNone do throw .unsupported
      cols := cols ++ [col]
    | _ => throw .unsupported
  unless cols.length ≤ 1600 && (cols.map Column.name).Nodup do throw .unsupported
  return {c with columns := cols, options := {}}

/-- WITH OPTIONS and an explicit NULL do not change the supplied nullable
composite fields. Missing and repeated names fail during the merge. -/
private def overrideNames (fields : List Column) (decls : List CreateTableElement) :
    Except Error Unit := do
  let mut names := []
  for d in decls do
    match d with
    | .overrideColumn n _ rs =>
      unless rs.isEmpty || rs == [⟨none,.nullable true,[]⟩] do throw .unsupported
      unless fields.any (·.name == n) do throw (.constraintAction "42703")
      if names.contains n then throw (.constraintAction "42701")
      names := n :: names
    | _ => unless checkDefault d do throw .unsupported
  if decls.any checkDefault then throw (.constraintAction "42601")

/-- The session facts used by CREATE TABLE before inspecting the source
shape, heap options or allocation. In particular the temporary namespace
is an observed session identity, not a name guessed from the search path. -/
structure Site where
  builtin : Bool
  knownSchema : Bool
  inTemp : Bool
  temp : Bool
  permitted : Bool
  target : Option Name
  deriving Repr, BEq

def site (s : TableNamespace.State) (c : CreateTable) (builtin known : Bool)
    (temporary : Option Name) (privilege : Bool) : Site :=
  let schema := c.schema.getD s.creationSchema
  let inTemp := c.schema == some "pg_temp" || temporary == some schema
  let temp := c.options.persistence == .temporary || inTemp
  ⟨builtin,known,inTemp,temp,!temp || privilege,if temp then temporary else some schema⟩

def State.site (st : State) (s : TableNamespace.State) (c : CreateTable) : Site :=
  TableStorage.site s c st.builtinNamespace (c.schema.all st.schemas.contains) st.tempSchema st.tempPrivilege

/-- A successful NONE means an occupied IF NOT EXISTS target. A successful
SOME names the destination for subsequent storage checks. Unqualified OF
lookup precedes overrides, ON COMMIT, placement and the duplicate check. -/
def opening (tables : Catalog) (s : TableNamespace.State) (c : CreateTable)
    (x : Site) : Except Error (Option Name) := do
  if let some code := ConstraintActions.table c then throw (.constraintAction code)
  if badPartitionStrategy c then throw .badStrategy
  unless x.builtin && s.searchPath.contains "pg_catalog" do throw .unsupported
  if !x.inTemp && !x.knownSchema then throw .namespace
  unless x.permitted do throw .permission
  let some target := x.target | throw .unsupported
  if x.temp then
    unless target == "pg_temp" || (target.startsWith "pg_temp_" &&
        (target.drop 8).toString.toNat?.isSome) do throw .unsupported
    unless x.inTemp || c.schema.all (· == target) do throw .unsupported
    if x.inTemp && c.options.persistence == .unlogged then throw (.constraintAction "42P16")
  unless s.namespaces.contains target do throw .unsupported
  unless s.createSchemas.contains target do throw .permission
  let o := c.options
  if c.constraints.isEmpty && o.partitionBy.isNone && exactName c.name then
    if c.ifNotExists && s.relations.contains (target,c.name) then return none
    if let .typed r := o.origin then
      if r.schema.isNone && c.columns.isEmpty && o.inherits.isEmpty && o.likeTable.isNone then
        unless exactName r.name do throw .unsupported
        if tables.any (fun t => t.name == r.name && t.schema.any (fun ns => !s.types.contains (ns,t.name))) then
          throw .unsupported
        let some id := refId s.types s.searchPath r | throw .missingType
        -- A table's row type is not a standalone composite.
        if tables.any (fun t => t.schema == some id.1 && t.name == id.2) then throw (.constraintAction "42809")
    if let .partition r _ := o.origin then
      -- A temporary partition cannot belong to an ordinary persistent
      -- parent. Tablespaces and reloptions can fail before this check.
      if x.temp && r.schema.isNone && exactName r.name && c.columns.isEmpty &&
          o == {origin := o.origin, persistence := o.persistence} then
        let some id := refId s.relations s.searchPath r | throw .missingParent
        if id.1 != target && !id.1.startsWith "pg_" &&
            tables.any (fun t => t.schema == some id.1 && t.name == id.2) then
          throw (.constraintAction "42809")
  return some target

/-- LIKE contributes each live source column in place, including when
its optional attributes are excluded. Resolve only physical tables whose
identity and visible fields are supplied. INHERITS can merge names and
therefore uses a different rule. -/
def copiedNames? (tables : Catalog) (s : TableNamespace.State) (c : CreateTable) :
    Option (List Name) := do
  let o := c.options
  guard (o.origin == .ordinary && o.inherits.isEmpty && o.likeTable.isNone &&
    o.declarations.any (fun d => d matches .like ..))
  let groups ← o.declarations.mapM fun d => do
    match d with
    | .like r _ =>
      guard (r.schema.isNone && exactName r.name)
      let id ← refId s.relations s.searchPath r
      let [t] := tables.filter (fun t => t.schema == some id.1 && t.name == id.2) | none
      return t.columns.map Column.name
    | .column col _ =>
      guard (exactName col.name)
      return [col.name]
    | _ => none
  return groups.flatten

/-- After namespace selection, a skip needs an actual occupied name.
Otherwise a new relation must occupy a free slot. LIKE expands before
the check for overlapping live attributes. -/
inductive Registration (tables : Catalog) (s : TableNamespace.State)
    (c : CreateTable) (x : Site) (target : Name) : Prop where
  | skip (guarded : c.ifNotExists = true) (occupied : s.relations.contains (target,c.name) = true)
  | fresh (free : s.relations.contains (target,c.name) = false)
      (declaration : CreationPrerequisites.Fresh {c with ifNotExists := false})
      (commit : c.options.onCommit.isSome = true → x.temp = true)
      (distinct : ∀ names, copiedNames? tables s c = some names → names.Nodup)

/-- A successful ordinary registration still needs these facts when IF
NOT EXISTS occurs, because a vacant name rules out the skip. -/
def RegistrationRequired (tables : Catalog) (s : TableNamespace.State)
    (c : CreateTable) (x : Site) : Prop :=
  ∀ target, opening tables s c x = .ok (some target) → Registration tables s c x target

/-- Isolate the parameter check for a single fresh identity. Explicit
sequence names and owners need their own name and privilege checks.
Do not predict which error wins with competing malformed clauses. -/
private def identityFailure (c : CreateTable) (kind : SequenceType)
    (written : List IdentityOption) : Option String := do
  guard (c.columns.length == 1 && c.constraints.isEmpty &&
    c.options == {declarations := c.options.declarations})
  let [.column _ [⟨none,.identity ..,[]⟩]] := c.options.declarations | none
  match written with
  | [.asType _] => return "42601"
  | [.numericLiteral _ text] =>
    guard (text.contains '.' || text.contains 'e' || text.contains 'E')
    return "22P02"
  | _ => pure ()
  let opts ← written.mapM identityParameter?
  guard (opts.all fun
    | .sequenceName _ | .owned _ | .logged _ => false
    | _ => true)
  unless opts.all SequenceContract.numberInRange do
    guard (opts.length == 1)
    return "22003"
  unless (opts.map SequenceContract.optionKey).Nodup do return "42601"
  guard (!(identityParameters kind opts).legal)
  return "22023"

private def registerAt (tables : Catalog) (s : TableNamespace.State) (st : State) (c : CreateTable)
    (collationEnv : CollationEnv) (target : Name) (x : Site) : Except Error Result := do
  let temp := x.temp
  let o := if x.inTemp then {c.options with persistence := .temporary} else c.options
  if st.protectedHeaps.any (fun names => protectedCreate s names c) then throw .permission
  creationPrefix tables s st c target temp
  let explicit := o.tablespace.isSome || o.accessMethod.any (· != "heap")
  if explicit && st.placement.isSome then
    unless o == {origin:=o.origin, accessMethod:=o.accessMethod, tablespace:=o.tablespace} &&
        c.columns.isEmpty && c.constraints.isEmpty do throw .unsupported
  if s.relations.contains (target,c.name) then
    -- An occupied target with IF NOT EXISTS is skipped before PostgreSQL
    -- inspects the written defaults. Without the skip, conflicts still
    -- precede the duplicate relation check in DefineRelation.
    if !o.declarations.isEmpty && o == {declarations:=o.declarations} && c.constraints.isEmpty &&
        o.declarations.all (fun
          | .column _ rs => rs.all (fun r => r.attributes.isEmpty &&
              (r.clause matches .defaultValue _ | .nullable _))
          | _ => false) then
      if c.ifNotExists then return ⟨tables,s,st⟩
      let _ ← columnRepetitions s c
      pure ()
    unless o == {} && c.constraints.isEmpty && (c.columns.map Column.name).Nodup &&
      c.columns.all (fun col => userColumn col.name && (concreteType col.type).isSome &&
        !col.primaryKey && !col.unique && col.defaultValue.isNone) do throw .unsupported
    if c.ifNotExists then return ⟨tables,s,st⟩ else throw (.ordinary .duplicate)
  -- transformCreateStmt checks this before transformColumnDefinition or parent lookup.
  if o.origin == .ordinary && o.partitionBy.isSome && !o.inherits.isEmpty then
    throw (.constraintAction "42P17")
  let c ← columnRepetitions s c
  let o := {c.options with persistence := o.persistence}
  if let .partition .. := o.origin then
    if o.declarations.any (fun
        | .overrideColumn _ _ rules => rules.any (fun r => r.clause matches .identity ..)
        | _ => false) then
      throw (.constraintAction "0A000")
  unless o.onCommit.isNone || temp do throw .badCommit
  let c ← expandCopies tables s st c
  let o := {c.options with persistence := o.persistence}
  if o.partitionBy.isSome && o.origin == .ordinary && o.inherits.isEmpty &&
      o.likeTable.isNone && o.declarations.all (fun
        | .column col [] => col.type == ⟨.int,[]⟩ && userColumn col.name && col.defaultValue.isNone
        | .rule r => (r.clause matches .exclude ..)
        | _ => false) &&
      o.declarations.any (fun | .rule ⟨_,.exclude ..,_⟩ => true | _ => false) then
    throw (.constraintAction "0A000")
  let mut props : Properties := {}
  let mut cols := c.columns
  let mut ofType := none
  let mut partitionParent := none
  match o.origin with
  | .ordinary => pure ()
  | .partition parent clause =>
    let id ← resolveParent s parent
    unless o == {
        origin:=o.origin, persistence:=o.persistence, declarations:=o.declarations
        withoutOids:=o.withoutOids, accessMethod:=o.accessMethod, tablespace:=o.tablespace} &&
        cols.isEmpty && c.constraints.isEmpty &&
        o.persistence != .temporary && o.declarations.all (fun d => d matches .overrideColumn _ _ []) do
      throw .unsupported
    let (fields,bound) ← childBound tables st id clause
    overrideNames fields o.declarations
    cols := fields
    props := {props with bound:=some bound}
    partitionParent := some id
  | .typed r =>
    unless watched s r do throw .unsupported
    let some id := refId s.types s.searchPath r | throw .missingType
    let [shape] := st.compositeTypes.filter (·.id == id) | throw .unsupported
    unless shape.usable do throw .permission
    unless cols.isEmpty && c.constraints.isEmpty && o.inherits.isEmpty && o.likeTable.isNone do throw .unsupported
    unless o.declarations.isEmpty || (o == {origin:=o.origin,declarations:=o.declarations,persistence:=o.persistence} &&
        !s.types.contains (target,c.name)) do throw .unsupported
    let some fs := shape.fields.mapM typeColumn | throw .unsupported
    overrideNames fs o.declarations
    cols := fs
    ofType := some id
  let o := if o.origin == .ordinary then o else {o with declarations:=[]}
  let mut parents := []
  for r in o.inherits do
    let id ← resolveParent s r
    parents := parents ++ [id]
  if !parents.isEmpty && o == {inherits:=o.inherits,persistence:=o.persistence} && c.columns.isEmpty && c.constraints.isEmpty then
    if !decide parents.Nodup then throw (.constraintAction "42P07")
    if parents.length == 1 && parents.any (fun id => st.partitionTrees.contains id ||
        st.compositeTypes.any (·.id == id) ||
        (o.persistence != .temporary && st.stored.any (fun r => r.id == id && r.persistence == "t"))) then
      throw (.constraintAction "42809")
  unless parents.Nodup && (parents.isEmpty || o.persistence == .permanent) do throw .unsupported
  let inherited ← parents.mapM (parentColumns tables st)
  cols := inherited.flatten ++ cols
  if let some (r,flags) := o.likeTable then
    let id ← resolveParent s r
    unless c.columns.isEmpty do throw .unsupported
    cols := cols ++ (← copyColumns tables st id (flags.any Prod.fst))
  if let some (rawMethod,written) := o.partitionBy then
    let method := rawMethod.toLower
    let exprs := written.map WrittenPartitionKey.expr
    if exprs == [.setToDefault] then throw .partitionDefault
    if exprs.any forbiddenSubquery then throw .partitionSubquery
    -- A temporary partition root stores its ON COMMIT action just like
    -- a heap. The action runs after this statement's output snapshot.
    let plain := o.declarations.isEmpty && o.likeTable.isNone
    unless o.origin == .ordinary && parents.isEmpty && o.accessMethod.isNone &&
      (o.persistence == .permanent || plain) do throw .unsupported
    for e in exprs do
      if let .cast (.row _) ⟨.named none n,[]⟩ := e then
        let resolved := refId (s.types ++ [(target,c.name)]) s.searchPath ⟨none,n⟩
        unless resolved == some (target,c.name) do throw .unsupported
    let keyColumns := cols.map (fun col => (resolveColumn s col).getD col)
    if let [k] := written then
      if let .column none n none := k.expr then
        if let some (_,col) := columnIndex keyColumns n then
          if k.collation.any (fun ns => ns == ["C"] || ns == ["pg_catalog","C"]) && col.type == ⟨.int,[]⟩ then
            throw .partitionType
          if k.collation.isNone && ((k.opclass == some ["pg_catalog","text_ops"] && col.type == ⟨.int,[]⟩) ||
              (k.opclass == some ["pg_catalog","int4_ops"] && col.type == ⟨.text,[]⟩)) then throw .partitionType
    let stockFirst := s.searchPath.head? == some "pg_catalog" || st.builtinOpclasses == some true
    let some keys := partitionKeys (target,c.name) keyColumns method stockFirst written plain
      | throw .unsupported
    props := {props with partition := some (method,keys)}
  if let some ts := o.tablespace then
    unless st.tablespaces.contains ts do throw .missingSpace
    unless st.placement.any (fun p => p.writableSpaces.contains ts) do throw .unsupported
  let (opts,toast) ← relationSettings o cols
  unless opts.isEmpty || o.partitionBy.isNone do throw .unsupported
  props := {props with options:=opts,toastOptions:=if toast.isEmpty then none else some toast}
  for col in cols do
    if let .named schema name := col.type.name.scalarBase then
      let r : TableDefinitionRef := ⟨schema,name⟩
      let pseudo := schema.isNone && ["serial", "smallserial", "bigserial", "serial2", "serial4", "serial8"].contains name
      if !pseudo && watched s r && (refId s.types s.searchPath r).isNone then throw .missingType
  let targetId := (target,c.name)
  for col in cols do
    if let some seq := col.defaultValue.bind sequenceRef then
      unless refId s.relations s.searchPath ⟨none,seq⟩ |>.isSome do throw .missingParent
  let rules := o.declarations.flatMap fun
    | .column col rs => rs.map fun r => (some col.name,r)
    | .rule r => [(none,r)] | _ => []
  for el in o.declarations do
    if let .like r _ := el then
      let _ ← resolveParent s r
      throw .unsupported
  -- BuildDescForRelation resolves the column collation before DefineRelation
  -- chooses a table access method or the deferred FK statements run.
  for (key,r) in rules do
    if let .collate path := r.clause then
      let ref : TableDefinitionRef ← match path with
        | [n] => pure ⟨none,n⟩
        | [ns,n] => pure ⟨some ns,n⟩
        | _ => throw .unsupported
      if !(ref.schema.all (· == "pg_catalog") && ["C","POSIX","default"].contains ref.name) then
        let entry := collationEnv.lookup path
        if let some entries := st.collations then
          if ref.schema.any (fun ns => !st.schemas.contains ns) then throw .namespace
          let resolved := refId entries s.searchPath ref
          if resolved.isNone && entry.isNone then throw (.constraintAction "42704")
          unless resolved == entry.map (fun x => (x.schema,x.name)) do throw .unsupported
        unless entry.any (fun x => x.schema == "pg_catalog" && x.deterministic) do throw .unsupported
      if let some col := key.bind (fun n => (columnIndex cols n).map Prod.snd) then
        if let some ty := concreteType col.type then
          unless ty.collatable do throw .partitionType
  accessMethod st o
  -- Index creation on a partitioned relation precedes the deferred ALTER
  -- commands that install its foreign keys. An uncovered partition key
  -- therefore wins over a missing referenced table.
  let indexedPartition := o.partitionBy.isSome && (!c.constraints.isEmpty ||
    c.columns.any (fun col => col.primaryKey || col.unique) ||
    rules.any (fun (_,r) => r.clause matches .key ..))
  let mut deferredParents := []
  for (_,r) in rules do
    if let .references _ ref _ _ _ := r.clause then
      unless ref.name == c.name && ref.schema.all (· == target) do
        if indexedPartition then deferredParents := ref :: deferredParents
        else
          let _ ← resolveParent s ref
          pure ()
    if let .generated (.rowNumber _) true := r.clause then throw .generatedWindow
  unless o.declarations.isEmpty || (o.origin == .ordinary &&
    o.declarations.all (fun | .column .. | .key _ | .rule _ => true | _ => false) &&
    o.declarations.filterMap (fun | .column col _ => some col | _ => none) == c.columns &&
    o.declarations.filterMap (fun | .key k => some k | _ => none) == c.constraints) do throw .unsupported
  let mut normalized := []
  for col in cols do
    if let some (ty,seqType) := serialType col.type then
      unless col.defaultValue.isNone && col.nullable != some true do throw .unsupported
      let some seq := sequenceFor s targetId col seqType "a" [] | throw .unsupported
      props := {props with sequences := props.sequences ++ [seq]}
      normalized := normalized ++ [{col with type := ⟨ty,[]⟩,nullable := some false}]
    else
      let some result := resolveColumn s col | throw .unsupported
      normalized := normalized ++ [result]
  cols := normalized
  if let [(_,r)] := rules then
    if parents.isEmpty && o.partitionBy.isNone && c.constraints.isEmpty && props.sequences.isEmpty &&
        o.origin == .ordinary && (cols.map Column.name).Nodup &&
        cols.all (fun col => userColumn col.name && decide (DataTypeWellFormed col.type) &&
          col.defaultValue.all (storedDefault col)) then
      if let some err := expressionError s targetId cols r.clause then throw err
  let mut indexes := []
  let mut keys := c.constraints
  let mut keyNames : List SchemaCreate.KeyNaming := []
  let mut foreign : List (Option Name × TableRule) := []
  let mut detailedKeys : List (List Name × StoredConstraint) := []
  let mut collations : List (Name × CollationId) := []
  let defaultCollation := !rules.any (fun (_,r) => r.clause matches .collate ..)
  for (n,r) in rules do
    if r.clause matches .references .. then
      foreign := foreign ++ [(n,r)]
      continue
    if let .key primary distinct dest index := r.clause then
      unless (cols.map Column.name).Nodup do throw .unsupported
      if o.partitionBy.isSome then
        unless index.options.isEmpty && index.tablespace.isNone && index.includes.Nodup do throw .unsupported
      let members ← match dest with
        | .usingIndex _ => throw (.constraintAction "0A000")
        | .columns xs => pure xs
        | .column => match n with | some col => pure [col] | none => throw .unsupported
      unless !members.isEmpty && members.Nodup && (members ++ index.includes).length ≤ 32 do throw .unsupported
      if o.partitionBy.isSome && index.includes.any members.contains then throw .unsupported
      unless members.all (fun k => (columnIndex cols k).isSome) do throw (.constraintAction "42703")
      let opts ← indexOptions st index
      let some attrs := (members ++ index.includes).mapM (fun k => (columnIndex cols k).map Prod.fst)
        | throw (.constraintAction "42703")
      let some (df,de) := timing r.attributes | throw .unsupported
      let info : ConstraintIndex := ⟨attrs,members.length,distinct == some false,opts⟩
      keys := keys ++ [if primary then .primaryKey members else .unique members]
      keyNames := keyNames ++ [⟨members,r.name,index.includes⟩]
      detailedKeys := detailedKeys ++ [(members,⟨"",if primary then "p" else "u",df,de,true,members,some info,none⟩)]
      continue
    if let .defaultValue value := r.clause then
      let some name := n | throw .unsupported
      let some (_,col) := columnIndex cols name | throw .unsupported
      unless r.name.isNone && r.attributes.isEmpty && col.defaultValue.isNone &&
        storedDefault col value do throw .unsupported
      cols := cols.map fun c => if c.name == name then {c with defaultValue := some value} else c
      continue
    if let .nullable value := r.clause then
      let some name := n | throw .unsupported
      let some (_,col) := columnIndex cols name | throw .unsupported
      unless r.attributes.isEmpty && col.nullable.all (· == value) do throw .unsupported
      cols := cols.map (fun c => if c.name == name then {c with nullable := some value} else c)
      continue
    if let .collate ns := r.clause then
      let some col := n.bind (fun x => (columnIndex cols x).map Prod.snd) | throw .unsupported
      unless r.attributes.isEmpty && !collations.any (·.1 == col.name) do throw .unsupported
      let id ← match ns with
        | ["C"] | ["pg_catalog","C"] => pure CollationId.c
        | ["POSIX"] | ["pg_catalog","POSIX"] => pure .posix
        | ["default"] | ["pg_catalog","default"] => pure .databaseDefault
        | _ => do
          let some entry := collationEnv.lookup ns | throw .unsupported
          unless entry.schema == "pg_catalog" && entry.deterministic &&
            o.partitionBy.isNone &&
            rules.all (fun (_,rule) => rule.clause matches .collate .. | .nullable ..) &&
            c.constraints.isEmpty && cols.all (fun x => x.defaultValue.isNone && !x.unique && !x.primaryKey) do
            throw .unsupported
          pure entry.id
      let some ty := concreteType col.type | throw .unsupported
      unless ty.collatable do throw .partitionType
      collations := collations ++ [(col.name,id)]
      continue
    let checks := (props.constraints.filter (·.kind == "c")).map (·.name)
    if let some (k,idx) := structuralConstraint s targetId cols n r checks defaultCollation then
      unless !props.constraints.any (·.name == k.name) &&
        (o.partitionBy.isNone || r.clause == .keyAttributes || k.kind == "c") do throw .unsupported
      if k.kind == "c" && o.partitionBy.isSome && k.noInherit then
        unless rules.length == 1 && !indexedPartition && o.likeTable.isNone &&
          cols.all (fun c => userColumn c.name && c.defaultValue.isNone) &&
          (cols.map Column.name).Nodup do throw .unsupported
        throw (.constraintAction "42P16")
      props := {props with constraints:=props.constraints ++ [k]}
      if idx then indexes := indexes ++ [(target,k.name)]
      continue
    let some col := n.bind (fun f => cols.find? (·.name == f)) | throw .unsupported
    unless r.name.isNone && r.attributes.isEmpty && !props.attributes.any (·.column == col.name) do throw .unsupported
    if r.clause == .compression "default" || r.clause == .defaultCompression then
      -- COMPRESSION DEFAULT and its quoted method spelling both
      -- leave attcompression at the empty bootstrap value.
      -- Several independent text columns can all request the default.
      -- Duplicate settings on a single column remain outside this rule.
      unless col.type == ⟨.text,[]⟩ && (rules.map Prod.fst).Nodup &&
        rules.all (fun (_,rule) => rule.clause == .compression "default" ||
          rule.clause == .defaultCompression) &&
        o.partitionBy.isNone && parents.isEmpty do throw .unsupported
      continue
    let attr : AttributeSetting ← match r.clause with
      | .storage m => do
        unless col.type == ⟨.text,[]⟩ do throw .unsupported
        let some (_,code) := [("plain","p"),("external","e"),("main","m"),("extended","x")].find? (·.1 == m) | throw .unsupported
        pure {column:=col.name,storage:=some code}
      | .compression method => do
        unless col.type == ⟨.text,[]⟩ do throw .unsupported
        let code ← match method with
          | "pglz" => pure "p"
          | "lz4" => do
            unless st.lz4 == some true do throw .unsupported
            pure "l"
          | _ => throw .unsupported
        pure {column:=col.name,compression:=some code}
      | .generated (.concat (.column none src none) (.literal (.text text))) true => do
        let some (i,input) := columnIndex cols src | throw .unsupported
        unless col.type == ⟨.text,[]⟩ && input.type == ⟨.int,[]⟩ && src != col.name &&
          !rules.any (fun (n,other) => n == some src && (other.clause matches .generated ..)) do throw .unsupported
        pure {column:=col.name,generated:=["int4-text-concat",toString i,text]}
      | .generated expr true => do
        unless o.inherits.isEmpty &&
          !rules.any (fun (_,other) => other.clause matches .references ..) &&
          !props.sequences.any (·.column == col.name) do throw .unsupported
        let generated := rules.filterMap fun (name,other) =>
          if other.clause matches .generated .. then name else none
        -- Partition keys may be inputs to generation. Generated columns
        -- themselves cannot be keys, including inside an expression.
        if let some (_,partitionFields) := o.partitionBy then
          for k in partitionFields do
            let .column none key none := k.expr | throw .unsupported
            if generated.contains key then throw .unsupported
        let some stored := generatedExpression cols generated col.type expr defaultCollation <|>
          selfTableOid s targetId col.type expr | throw .unsupported
        pure {column:=col.name,generated:=stored}
      | .identity always opts => do
        let some ty := (match col.type.name with | .int => some SequenceType.integer | .smallInt => some .smallint | .bigInt => some .bigint | _ => none) | throw .unsupported
        unless col.defaultValue.isNone && col.nullable != some true && !props.sequences.any (·.column == col.name) do throw .unsupported
        let some seq := identitySequence s targetId col ty o.persistence opts | do
          if let some code := identityFailure c ty opts then throw (.constraintAction code)
          throw .unsupported
        props := {props with sequences := props.sequences ++ [seq]}
        cols := cols.map fun other => if other.name == col.name then {other with nullable:=some false} else other
        pure {column:=col.name,identity:=some (if always then "a" else "d")}
      | _ => throw .unsupported
    props := {props with attributes:=props.attributes ++ [attr]}
  unless (props.sequences.map (·.name)).Nodup && (cols.map Column.name).Nodup do throw .unsupported
  -- Keep defaults on the exact catalog result. Namespace/key allocation is
  -- independent of these expressions. None can reference a table column.
  unless cols.all (fun col => col.defaultValue.all (fun e => storedDefault col e ||
      (o == {} && c.constraints.isEmpty && ownRowDefault s targetId cols e))) do throw .unsupported
  for (name,r) in rules do
    if r.clause matches .generated .. | .identity .. then
      unless (name.bind (fun n => cols.find? (·.name == n))).all (·.defaultValue.isNone) do throw .unsupported
  if let some (_,written) := o.partitionBy then
    if let some (method,parts) := props.partition then
      let updated := List.zipWith (inheritedCollation collations) written parts
      props := {props with partition := some (method,updated)}
  let definitions := cols.map fun col => {col with defaultValue := none}
  let ordinary := {c with options:={}, schema:=some target, columns:=definitions, constraints:=keys}
  let newNames := indexes ++ props.sequences.map (fun x => (target,x.name))
  unless newNames.Nodup && !newNames.contains targetId do throw .unsupported
  let ns := {s with relations := s.relations ++ newNames}
  let (ts,next) ← (SchemaCreate.applyCreate tables ns ordinary (if temp then some target else none) keyNames).mapError Error.ordinary
  let some newTable := ts.find? (fun t => t.schema == some target && t.name == c.name) | throw .unsupported
  if o.partitionBy.isSome && !newTable.namedKeys.isEmpty then
    unless collations.isEmpty &&
      cols.all (fun col => !(col.nullable == some true && newTable.primaryKey.contains col.name)) do throw .unsupported
    -- In this profile only a literal int4 widened to bigint is also
    -- checked as a stored default on a partitioned primary key.
    for col in cols do
      if let some expr := col.defaultValue then
        let .literal (.int n) := expr | throw .unsupported
        unless newTable.primaryKey.contains col.name && col.type == ⟨.bigInt,[]⟩ &&
          n ≤ 2147483647 do throw .unsupported
    checkPartitionIndexes o newTable props
  for ref in deferredParents.reverse do
    let _ ← resolveParent s ref
    pure ()
  for (members,detail) in detailedKeys do
    let some (label,_) := newTable.namedKeys.find? (·.2 == members) | throw .unsupported
    unless !props.constraints.any (·.name == label) do throw .unsupported
    props := {props with constraints := props.constraints ++ [{detail with name := label}]}
  for (n,r) in foreign do
    unless collations.isEmpty do throw .unsupported
    if props.partition.isSome then
      unless o.persistence == .permanent && !newTable.namedKeys.isEmpty &&
        foreign.length == 1 && deferredParents.isEmpty do throw .unsupported
    let fk ← selfReference targetId newTable props n r st.indexOidOrder
    props := {props with constraints := props.constraints ++ [fk]}
  let persist := match o.persistence with | .permanent => "p" | .temporary => "t" | .unlogged => "u"
  let action := o.onCommit.bind (fun a => match a with | .deleteRows => some "delete" | .drop => some "drop" | .preserveRows => none)
  cols := cols.map fun col =>
    if bareNull col && col.defaultValue == some .null then {col with defaultValue := none} else col
  let withDefaults := ts.map fun t =>
    if t.schema == some target && t.name == c.name then
      {t with columnCollations := collations, columns := t.columns.map fun col =>
        match props.sequences.find? (fun seq => seq.column == col.name && seq.dependency == "a") with
        | none => {col with defaultValue := (cols.find? (·.name == col.name)).bind (·.defaultValue)}
        | some seq =>
          let quote := fun (n : String) => "\"" ++ n.replace "\"" "\"\"" ++ "\""
          let ref := quote target ++ "." ++ quote seq.name
          let arg := Advanced.Expr.cast (.literal (.text ref)) ⟨.named (some "pg_catalog") "regclass",[]⟩
          {col with defaultValue:=some (.call ["pg_catalog","nextval"] [arg])}}
    else t
  let builtinNamespace := st.builtinNamespace && !(s.searchPath.contains target &&
    [c.name,"_" ++ c.name].any (fun n => s.types.contains ("pg_catalog",n)))
  let admitted := o.persistence == .permanent && o.origin == .ordinary && parents.isEmpty && props == {} && collations.isEmpty &&
    cols.all (fun col => col.defaultValue.isNone)
  let simpleParents := if admitted then st.simpleParents ++ [targetId] else st.simpleParents
  let partitionTrees := if o.persistence == .permanent && newTable.namedKeys.isEmpty &&
    props.partition.any (fun (_,keys) => keys.length == 1 &&
    keys.all (fun k => k.attnum > 0 && k.operatorClass == "int4_ops")) && props.attributes.isEmpty &&
    props.constraints.isEmpty && props.sequences.isEmpty && props.options.isEmpty then st.partitionTrees ++ [targetId] else st.partitionTrees
  let entry : Stored := ⟨targetId,persist,action,ofType,partitionParent.toList ++ parents,props⟩
  -- Allocation and row observations apply only to this CREATE.
  let stored := st.stored ++ [entry]
  let placement := st.placement.map fun p =>
    if explicit then
      {p with targets := p.targets ++ [(targetId,o.accessMethod.getD "heap",o.tablespace)]}
    else p
  let successor := {st with builtinNamespace,simpleParents,partitionTrees,stored,placement}
  return ⟨withDefaults,next,{successor with indexOidOrder := none,defaultPartitionKeys := none}⟩


private def register (tables : Catalog) (s : TableNamespace.State) (st : State) (c : CreateTable)
    (collationEnv : CollationEnv := .builtin) : Except Error Result :=
  match opening tables s c (st.site s c) with
  | .error e => .error e
  | .ok none => .ok ⟨tables,s,st⟩
  | .ok (some target) => registerAt tables s st c collationEnv target (st.site s c)

/-- An out-of-range integer reloption is an independent failure only
when the same definition can be registered with an allowed value.
Exclude skipped creation, partition and inheritance cases and other
options. The successful control transition is never returned to callers. -/
private def excessiveWorkers? (c : CreateTable) : Option CreateTable := do
  let opts := c.options
  guard (!c.ifNotExists && opts.origin == .ordinary && opts.inherits.isEmpty &&
    opts.likeTable.isNone && opts.partitionBy.isNone && opts.accessMethod.isNone &&
    opts.storage.isEmpty)
  let [⟨["parallel_workers"], some (.number raw)⟩] := opts.writtenStorage | none
  guard (raw.length ≤ 11)
  let n ← raw.toInt?
  guard (toString n == raw && -2147483648 ≤ n && n ≤ 2147483647 && (n < 0 || n > 1024))
  return {c with options := {opts with writtenStorage := [⟨["parallel_workers"],some (.number "0")⟩]}}

def apply (tables : Catalog) (s : TableNamespace.State) (st : State) (c : CreateTable)
    (collationEnv : CollationEnv := .builtin) : Except Error Result :=
  match register tables s st c collationEnv with
  | .error .defaultConflict =>
    -- Establish every remaining target and column check independently
    -- on the otherwise identical definition with an empty default leaf.
    let control := {st with defaultPartitionKeys := st.defaultPartitionKeys.map (fun f => {f with values:=[]})}
    match register tables s control c collationEnv with
    | .ok _ => .error .defaultConflict
    | .error _ => .error .unsupported
  | .error .unsupported =>
    match excessiveWorkers? c with
    | some control =>
      match register tables s st control collationEnv with
      | .ok _ => .error .storageOption
      | .error _ => .error .unsupported
    | none => .error .unsupported
  | prior => prior

/-- A recognized semantic failure is indexed by the source AST and both input
inventories. Missing support never discharges this judgment. -/
def rejectionState : Error → Option String
  | .namespace => some "3F000" | .permission | .ordinary .privilege => some "42501"
  | .missingType | .missingMethod | .missingSpace => some "42704"
  | .constraintAction code => some code
  | .missingParent => some "42P01" | .badStrategy | .storageOption => some "22023"
  | .partitionDefault => some "42601" | .partitionType => some "42804"
  | .partitionOverlap => some "42P17"
  | .defaultConflict => some "23514"
  | .partitionSubquery => some "0A000" | .generatedWindow => some "42P20"
  | .badCommit => some "42P16" | .ordinary .duplicate => some "42P07"
  | _ => none

structure Refuted (p : Profile) (tables : Catalog) (ps : SelectContract.ParameterEnv)
    (s : TableNamespace.State) (st : State) (c : CreateTable) (sqlstate : String) : Prop where
  input : ps = [] ∧ st.coherent s tables ∧ TableNamespace.wellFormed s ∧ TableNamespace.compatible s tables
  environment : WellFormedEnvironment tables ps ∧ CollationEnvironment p tables
  reason : ∃ e, apply tables s st c p.collations = .error e ∧ rejectionState e = some sqlstate

/-- Necessary parent lookups in a successful CREATE. A guarded command
may skip before inspection. LIKE can also name non-tables, and OF names
a type, so neither is an inheritance parent. -/
inductive Parent where
  | partition (ref : TableDefinitionRef)
  | inherited (ref : TableDefinitionRef)

def Parent.ref : Parent → TableDefinitionRef
  | .partition r | .inherited r => r

def parents (c : CreateTable) : List Parent :=
  if c.ifNotExists then []
  else match c.options.origin with
    | .partition r _ => [.partition r]
    | .ordinary => c.options.inherits.map Parent.inherited
    | .typed _ => []

/-- The candidate identities consulted by childBound and parentColumns.
We deliberately forget schema and search path. -/
def Parent.candidates (st : State) : Parent → List ObjectName
  | .partition _ => st.partitionTrees
  | .inherited _ => st.simpleParents

def parentsRegistered (st : State) (c : CreateTable) : Bool :=
  (parents c).all fun r => (r.candidates st).any fun id => id.2 == r.ref.name

/-- LIKE resolves a relation name, possibly a view or a standalone
composite. The physical table list alone cannot rule out a source.
A guarded statement may skip the entire declaration. -/
def copyRequests (c : CreateTable) : List TableDefinitionRef :=
  if c.ifNotExists then []
  else c.options.likeTable.toList.map Prod.fst ++
    c.options.declarations.filterMap (fun | .like ref _ => some ref | _ => none)

def copiesResolved (s : TableNamespace.State) (c : CreateTable) : Bool :=
  (copyRequests c).all fun ref => (refId s.relations s.searchPath ref).isSome

/-- For a column REFERENCES clause PostgreSQL supplies the column on
which it was written. A table constraint spells out the local tuple. -/
structure ForeignKeyRequest where
  localNames : List Name
  target : TableDefinitionRef
  keyNames : List Name
  deriving Repr, BEq

def foreignKeys (c : CreateTable) : List ForeignKeyRequest :=
  let collect := fun (column : Option Name) (r : TableRule) =>
    match r.clause with
    | .references ns target keys _ _ =>
      some (ForeignKeyRequest.mk (column.map List.singleton |>.getD ns) target keys)
    | _ => none
  c.options.declarations.flatMap fun
    | .column col rules | .modifiedColumn col _ _ rules => rules.filterMap (collect (some col.name))
    | .overrideColumn n _ rules => rules.filterMap (collect (some n))
    | .rule r => (collect none r).toList
    | .like .. | .key .. => []

def ForeignKeyRequest.hasColumns (t : CatalogTable) (ns : List Name) : Bool :=
  ns.all fun n => t.columns.any (·.name == n)

/-- The stored referenced object and ordered column list must identify a
key on the new relation itself or columns of an input table. An omitted
key list is filled in when the declaration is registered. -/
def ForeignKeyRequest.linked (r : ForeignKeyRequest) (tables : Catalog)
    (owner : ObjectName) (fk : ForeignKeyDetails) : Bool :=
  fk.target.2 == r.target.name &&
  (r.keyNames.isEmpty || fk.referencedColumns == r.keyNames) &&
  (fk.target == owner || tables.any fun t =>
    t.schema == some fk.target.1 && t.name == fk.target.2 && hasColumns t fk.referencedColumns)

/-- The successor records each written foreign key on the created table,
unless the guarded command skipped an existing relation at opening. -/
def foreignKeysInstalled (tables : Catalog) (s : TableNamespace.State) (st : State)
    (c : CreateTable) (result : Result) : Bool :=
  (c.ifNotExists && (opening tables s c (st.site s c)).toOption == some none) ||
    (foreignKeys c).all fun r => result.storage.stored.any fun row =>
      row.id.2 == c.name && row.properties.constraints.any fun ct =>
        ct.kind == "f" && ct.definition == r.localNames &&
          ct.foreignKey.any (r.linked tables row.id)

structure Certificate (p : Profile) (tables : Catalog) (ps : SelectContract.ParameterEnv)
    (s : TableNamespace.State) (st : State) (c : CreateTable) where
  result : Result
  input : ps = [] ∧ st.coherent s tables ∧ TableNamespace.wellFormed s ∧ TableNamespace.compatible s tables
  environment : WellFormedEnvironment tables ps ∧ CollationEnvironment p tables
  admissible : CreationPrerequisites.Admissible c
  registered : parentsRegistered st c = true
  copied : copiesResolved s c = true
  dependencies : foreignKeysInstalled tables s st c result = true
  registration : RegistrationRequired tables s c (st.site s c)
  transition : apply tables s st c p.collations = .ok result
  coherentOutput : result.storage.coherent result.namespaceState result.tables = true
  output : TableNamespace.wellFormed result.namespaceState ∧ TableNamespace.compatible result.namespaceState result.tables ∧
    WellFormedEnvironment result.tables ps ∧ CollationEnvironment p result.tables

/-- No storage completion consistent with the observed placement can alter
a successful skip or repair a terminal lookup or privilege failure. -/
theorem skip_on_every_completion {st : State} (agree : st.site s c = x)
    (skipped : opening tables s c x = .ok none) :
    apply tables s st c cs = .ok ⟨tables,s,st⟩ := by
  simp [apply,register,agree,skipped]

theorem error_on_every_completion {st : State} (agree : st.site s c = x)
    (failed : opening tables s c x = .error e) (known : rejectionState e = some code)
    (early : e ≠ .defaultConflict) :
    apply tables s st c cs = .error e := by
  have supported : e ≠ .unsupported := by
    rintro rfl
    contradiction
  simp [apply,register,agree,failed]
  split <;> simp_all

theorem excludes_on_every_completion {st : State} (agree : st.site s c = x)
    (failed : opening tables s c x = .error e) (known : rejectionState e = some code)
    (early : e ≠ .defaultConflict) : ¬ Nonempty (Certificate p tables ps s st c) := by
  rintro ⟨cert⟩
  have step := cert.transition
  rw [error_on_every_completion agree failed known early] at step
  contradiction

namespace Identity

/-- A closed projection of one heap with identity-owned sequences. Sequence
contents, including last_value, are deliberately outside the declaration. -/
structure Heap where
  tab : CatalogTable
  row : Stored
  ns : Name

private def width (c : Column) : Option SequenceType :=
  match c.type with
  | ⟨.smallInt,[]⟩ => some .smallint
  | ⟨.int,[]⟩ => some .integer
  | ⟨.bigInt,[]⟩ => some .bigint
  | _ => none

private def ordinary (c : Column) : Bool :=
  userColumn c.name && c.defaultValue.isNone && !c.unique && !c.primaryKey &&
  ((width c).isSome || c.type == ⟨.text,[]⟩ || c.type == ⟨.bool,[]⟩)

/-- Check every internal dependency against the identity column, width and
sequence parameters. Its current physical name comes from the inventory,
as renaming a column leaves this name unchanged. The target schema contains
no other tables, indexes or types. -/
def resolve (tables : Catalog) (s : TableNamespace.State) (st : State) : Option Heap := do
  let [t] := tables | none
  let [r] := st.stored | none
  let some ns := t.schema | none
  guard (ns != "information_schema" && !ns.startsWith "pg_" && r.id == (ns,t.name) &&
    st.builtinNamespace && st.simpleParents.isEmpty && st.compositeTypes.isEmpty &&
    st.partitionTrees.isEmpty && st.indexOidOrder.isNone && st.defaultPartitionKeys.isNone &&
    t.primaryKey.isEmpty && t.uniqueKeys.isEmpty && t.namedKeys.isEmpty &&
    t.columnCollations.isEmpty && t.columns.length ≤ 1600 && t.columns.all ordinary)
  let attrs := r.properties.attributes
  let seqs := r.properties.sequences
  guard (r == {
    id:=r.id,persistence:="p",onCommit:=none,ofType:=none,parents:=[],
    properties:={attributes:=attrs,sequences:=seqs}})
  guard (attrs.length == seqs.length &&
    decide (attrs.map AttributeSetting.column).Nodup && decide (seqs.map OwnedSequence.column).Nodup &&
    decide (seqs.map OwnedSequence.name).Nodup)
  let owned := seqs.map (fun seq => (ns,seq.name))
  let relations := r.id :: owned
  let types := [r.id,(ns,"_" ++ t.name)]
  guard (decide relations.Nodup && relations.all s.relations.contains && types.all s.types.contains &&
    s.relations.all (fun id => id.1 != ns || relations.contains id) &&
    s.types.all (fun id => id.1 != ns || types.contains id))
  let before := {s with relations := s.relations.filter (!owned.contains ·)}
  for attr in attrs do
    let mode ← attr.identity
    guard ((mode == "a" || mode == "d") && attr == {column:=attr.column,identity:=some mode})
    let col ← t.columns.find? (·.name == attr.column)
    guard (col.nullable == some false)
    let kind ← width col
    let seq ← seqs.find? (·.column == col.name)
    let actual ← sequenceFor before r.id col kind "i" [.start seq.start,.increment seq.increment]
    guard (seq == {actual with name:=seq.name})
  return ⟨t,r,ns⟩

private def Heap.target (h : Heap) (name : Name) (ns : Option Name := none) : Bool :=
  h.tab.name == name && (ns.map (· == h.ns)).getD h.tab.exposeUnqualified

/-- Only statically well-typed constants and DEFAULT are considered. Unknown
coercions may fail before the rewrite check, so they cannot prove 428C9. -/
private def assignable (c : Column) (v : Option Advanced.Expr) : Bool := Id.run do
  match v with
  | none | some .null => return true
  | some (.literal (.bool _)) => return c.type == ⟨.bool,[]⟩
  | some (.literal (.text value)) => return c.type == ⟨.text,[]⟩ && !value.toList.contains '\u0000'
  | some e =>
    let some kind := width c | return false
    let some n := (match e with
      | .literal (.int n) => some (Int.ofNat n)
      | .unary .neg (.literal (.int n)) => some (-(Int.ofNat n))
      | _ => none) | return false
    return SequenceContract.lower kind ≤ n && n ≤ SequenceContract.upper kind

inductive Rejection where
  | always | missingColumn | missingRelation | sequence | identityAttribute
  | notIdentity | duplicateColumn | systemColumn | identityPrerequisite | sequenceType

def Rejection.code : Rejection → String
  | .always => "428C9"
  | .missingColumn => "42703"
  | .missingRelation => "42P01"
  | .sequence => "42809"
  | .identityAttribute => "42601"
  | .notIdentity => "55000"
  | .duplicateColumn => "42701"
  | .systemColumn => "0A000"
  | .identityPrerequisite => "55000"
  | .sequenceType => "22023"

inductive Effect where
  /-- Identity columns rewritten to sequence defaults in each input row.
  UPDATE gives a single assignment template and DELETE gives no rows. -/
  | write (defaults : List (List Name))
  | ddl (out : Result) (changed : Bool)
  | reject (reason : Rejection)

/-- After all target positions have been typed, apply the identity rewrite
column by column. UPDATE has neither implicit assignments nor an override.
An INSERT may omit trailing positions or contain several VALUES rows. -/
private def assignments (h : Heap) (insert : Bool) (override : Option IdentityOverride)
    (names : List Name) (rows : List (List (Option Advanced.Expr))) : Option Effect := do
  guard (!rows.isEmpty && decide names.Nodup)
  let cols ← names.mapM fun n => h.tab.columns.find? (·.name == n)
  guard (rows.all (fun row => row.length == cols.length &&
    (cols.zip row).all (fun (c,v) => assignable c v)))
  let supplied := fun (row : List (Option Advanced.Expr)) (name : Name) =>
    ((names.zip row).lookup name).join.isSome
  let attrs := h.row.properties.attributes
  if override.isNone && attrs.any (fun a => a.identity == some "a" &&
      rows.any (fun row => supplied row a.column)) then
    return .reject .always
  -- attnum order is independent of the metadata array order.
  let identities := h.tab.columns.filter (fun col => attrs.any (·.column == col.name))
  return .write (rows.map (fun row => identities.filterMap (fun c =>
    if (insert || names.contains c.name) &&
        (override == some .user || !supplied row c.name) then some c.name
    else none)))

private def insert (h : Heap) (i : Insert) : Option Effect := do
  guard (h.target i.table i.schema && i.headerAllowed && i.alias.isNone &&
    i.onConflict.isNone && i.returning.isEmpty)
  let rows ← match i.source with
    | .defaultValues => pure [[]]
    | .values vs => pure (vs.map (List.map some))
    | .valuesWithDefaults vs => pure vs
    | .query _ => none
  let first ← rows.head?
  guard (i.source == .defaultValues || !first.isEmpty)
  let names := if i.columns.isEmpty then (h.tab.columns.take first.length).map Column.name else i.columns
  assignments h true i.overriding names rows

private def update (h : Heap) (u : Update) : Option Effect := do
  guard (h.target u.table u.schema && u.alias.isNone && !u.assignments.isEmpty &&
    u.whereClause.isNone && u.returning.isEmpty && u.fromSource.isNone)
  assignments h false none (u.assignments.map (·.column))
    [u.assignments.map (fun a => if a.value matches .setToDefault then none else some a.value)]

/-- Only live columns are projected. A dropped physical slot remains outside
this snapshot. An internal sequence follows its owning attribute, while a
whole-table drop also removes the relation and both associated type names. -/
private def drop (h : Heap) (s : TableNamespace.State) (st : State)
    (column : Option Name) : Result := Id.run do
  let seqs := h.row.properties.sequences
  let owned := (seqs.filter (fun seq => column.all (· == seq.column))).map (fun seq => (h.ns,seq.name))
  let s := {s with relations := s.relations.filter (!owned.contains ·)}
  if let some name := column then
    let attrs := h.row.properties.attributes.filter (·.column != name)
    let survivors := seqs.filter (·.column != name)
    let row := {h.row with properties := {attributes:=attrs,sequences:=survivors}}
    let table := {h.tab with columns := h.tab.columns.filter (·.name != name)}
    return ⟨[table],s,{st with stored := [row]}⟩
  let remaining := {s with
    relations := s.relations.erase h.row.id,
    types := (s.types.erase h.row.id).erase (h.ns,"_" ++ h.tab.name)}
  return ⟨[],remaining,{st with stored:=[]}⟩

/-- A missing unqualified name is conclusive only in the closed search
path. The wrong-object rejection here is restricted to an owned sequence. -/
private def other (h : Heap) (s : TableNamespace.State) (st : State) (name : Name)
    (skip : Bool) : Option Effect := do
  guard (exactName name)
  match refId s.relations s.searchPath ⟨none,name⟩ with
  | none =>
    if skip then return .ddl ⟨[h.tab],s,st⟩ false
    return .reject .missingRelation
  | some (ns,n) =>
    guard (ns == h.ns && h.row.properties.sequences.any (·.name == n))
    return .reject .sequence

private def alter (h : Heap) (s : TableNamespace.State) (st : State)
    (action : AlterAction) : Option Effect := do
  let unchanged := Effect.ddl ⟨[h.tab],s,st⟩ false
  let cols := h.tab.columns
  let attrs := h.row.properties.attributes
  let seqs := h.row.properties.sequences
  let name ← match action with
    | .dropColumn n _ false | .renameColumn n _ | .dropNotNull n | .setNotNull n
    | .dropDefault n | .setDefault n _ => some n
    | _ => none
  guard (exactName name)
  unless userColumn name do
    guard (action matches .dropColumn ..)
    return .reject .systemColumn
  let some col := cols.find? (·.name == name) | do
    guard (!(action matches .setDefault ..))
    if action matches .dropColumn _ true _ then return unchanged
    return .reject .missingColumn
  let identity := attrs.any (·.column == name)
  match action with
  | .dropColumn .. => return .ddl (drop h s st (some name)) true
  | .renameColumn _ fresh =>
    guard (userColumn fresh)
    if cols.any (·.name == fresh) then return .reject .duplicateColumn
    -- The dependency follows the attribute, while the sequence name survives.
    let rename := fun n => if n == name then fresh else n
    let changed := {h.tab with columns := cols.map (fun c => {c with name := rename c.name})}
    let row := {h.row with properties := {
      attributes := attrs.map (fun a => {a with column := rename a.column})
      sequences := seqs.map (fun q => {q with column := rename q.column})}}
    return .ddl ⟨[changed],s,{st with stored := [row]}⟩ true
  | .dropNotNull _ =>
    if identity then return .reject .identityAttribute
    if col.nullable == some true then return unchanged
    let live := cols.map (fun c => if c.name == name then {c with nullable:=some true} else c)
    return .ddl ⟨[{h.tab with columns:=live}],s,st⟩ true
  | .setNotNull _ =>
    guard (col.nullable == some false)
    return unchanged
  | .dropDefault _ =>
    if identity then return .reject .identityAttribute
    return unchanged
  | .setDefault _ e =>
    guard (identity && assignable col (some e))
    return .reject .identityAttribute
  | _ => none

/-- The richer RelationAlteration AST represents changes of identity mode
and DROP IDENTITY separately from ALTER COLUMN DROP DEFAULT. Removing
identity preserves both the live column and its NOT NULL flag. -/
private def change (h : Heap) (s : TableNamespace.State) (st : State)
    (cmd : RelationAlteration) : Option Effect := do
  let ⟨.table,.relation false _ target [step]⟩ := cmd | none
  guard (target.indirection.isEmpty)
  match target.path with
  | [n] => guard (h.target n)
  | [ns,n] => guard (h.target n (some ns))
  | _ => none
  let name ← match step with
    | .dropIdentity n _ | .changeIdentity n [.generated _] | .addIdentity n _ [] => some n
    | _ => none
  guard (userColumn name)
  let some col := h.tab.columns.find? (·.name == name) | return .reject .missingColumn
  let attrs := h.row.properties.attributes
  if let .addIdentity _ always [] := step then
    guard (s.createSchemas.contains h.ns)
    -- PostgreSQL creates a sequence of the column's type before ATExecAddIdentity.
    let some kind := width col | return .reject .sequenceType
    if col.nullable != some false || attrs.any (·.column == name) then
      return .reject .identityPrerequisite
    let seq ← sequenceFor s h.row.id col kind "i" []
    let updated := {s with relations:=s.relations ++ [(h.ns,seq.name)]}
    let attr : AttributeSetting := {column:=name,identity:=some (if always then "a" else "d")}
    let row := {h.row with properties := {
      attributes:=attrs ++ [attr],sequences:=h.row.properties.sequences ++ [seq]}}
    return .ddl ⟨[h.tab],updated,{st with stored:=[row]}⟩ true
  let unchanged := Effect.ddl ⟨[h.tab],s,st⟩ false
  let some prior := attrs.find? (·.column == name) | do
    if step matches .dropIdentity _ true then return unchanged
    return .reject .notIdentity
  match step with
  | .dropIdentity .. =>
    let after := drop h s st (some name)
    return .ddl {after with tables:=[h.tab]} true
  | .changeIdentity _ [.generated always] =>
    let mode := some (if always then "a" else "d")
    if prior.identity == mode then return unchanged
    let next := attrs.map (fun a => if a.column == name then {a with identity:=mode} else a)
    let row := {h.row with properties := {h.row.properties with attributes:=next}}
    return .ddl ⟨[h.tab],s,{st with stored := [row]}⟩ true
  | _ => none

def transition (tables : Catalog) (s : TableNamespace.State) (st : State)
    (cmd : Advanced.Statement) : Option Effect := do
  let h ← resolve tables s st
  guard (!h.row.properties.attributes.isEmpty || (cmd matches .relationAlteration ..))
  match cmd with
  | .insert i => insert h i
  | .update u => update h u
  | .delete d =>
    guard (h.target d.table d.schema && d.alias.isNone && d.usingSource.isNone &&
      d.whereClause.isNone && d.returning.isEmpty)
    return .write []
  | .dropTable name skip false =>
    unless h.target name do return ← other h s st name skip
    return .ddl (drop h s st none) true
  | .alterTable name [a] =>
    unless h.target name do
      guard (a matches .dropColumn _ _ false)
      return ← other h s st name false
    alter h s st a
  | .relationAlteration cmd => change h s st cmd
  | _ => none

def consistent (p : Profile) (tables : Catalog) (s : TableNamespace.State) (st : State) : Prop :=
  st.coherent s tables ∧ TableNamespace.wellFormed s ∧ TableNamespace.compatible s tables ∧
    WellFormedEnvironment tables [] ∧ CollationEnvironment p tables

def validOutput (p : Profile) : Effect → Prop
  | .ddl out _ => consistent p out.tables out.namespaceState out.storage
  | _ => True

structure Derivation (p : Profile) (tables : Catalog) (s : TableNamespace.State) (st : State)
    (cmd : Advanced.Statement) where
  effect : Effect
  input : consistent p tables s st
  rule : transition tables s st cmd = some effect
  output : validOutput p effect

theorem Derivation.unique (a b : Derivation p tables s st cmd) : a.effect = b.effect :=
  Option.some.inj (a.rule.symm.trans b.rule)

end Identity

end SQLean.DDLContract.TableStorage
