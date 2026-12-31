import SQLean.SelectContract.Spec
import SQLean.ConstraintActions

/-! Catalog transitions in a closed snapshot of standalone, independently
droppable base tables. Privileges, concurrent DDL, inheritance, external
dependencies, and unregistered namespace objects are outside this profile. -/
namespace SQLean.DDLContract
open Advanced SelectContract

def profileName := "sqlean-pg16-table-ddl-v0.1"

namespace TableStorage

def intDatum : Advanced.Expr → Option Int
  | .literal (.int n) => if n ≤ 2147483647 then some (Int.ofNat n) else none
  | .unary .neg (.literal (.int n)) => if n ≤ 2147483648 then some (-(Int.ofNat n)) else none
  | _ => none

/-- A PostgreSQL int4 comparison before binding the physical attribute.
CREATE TABLE numbers new columns in order. ALTER TABLE must instead
look up attnum, which may have gaps after a DROP COLUMN. -/
structure Int4Comparison where
  column : Name
  op : ComparisonOp
  columnFirst : Bool
  constant : Int
  deriving Repr, BEq, DecidableEq

def Int4Comparison.parse? (expr : Advanced.Expr) : Option Int4Comparison := do
  let (operator,left,right) ← match expr with
    | .binary op left right => some (op,left,right)
    | .inList arg [value] => some (.eq,arg,value)
    | _ => none
  let op : ComparisonOp ← match operator with
    | .eq => some .eq | .ne => some .ne | .lt => some .lt | .le => some .le
    | .gt => some .gt | .ge => some .ge | _ => none
  let (name,value,columnFirst) ← match left,right with
    | .column none name none, value => some (name,value,true)
    | value, .column none name none => some (name,value,false)
    | _,_ => none
  return ⟨name,op,columnFirst,← intDatum value⟩

def Int4Comparison.operatorOid (p : Int4Comparison) : Nat :=
  match p.op with
  | .eq => 96 | .ne => 518 | .lt => 97 | .le => 523 | .gt => 521 | .ge => 525

def Int4Comparison.eval (p : Int4Comparison) (v : Option Int) : Option Bool :=
  v.map fun n =>
    let (a,b) := if p.columnFirst then (n,p.constant) else (p.constant,n)
    match p.op with
    | .eq => a == b | .ne => a != b | .lt => decide (a < b)
    | .le => decide (a ≤ b) | .gt => decide (a > b) | .ge => decide (a ≥ b)

/-- A CHECK accepts SQL UNKNOWN. Only a concrete false entry violates it. -/
def Int4Comparison.passes (p : Int4Comparison) (rows : List (Option Int)) : Bool :=
  rows.all fun v => p.eval v != some false

theorem Int4Comparison.passes_iff (p : Int4Comparison) (rows : List (Option Int)) :
    p.passes rows = true ↔ ∀ v ∈ rows, p.eval v ≠ some false := by
  simp [passes,List.all_eq_true]

theorem Int4Comparison.violated_iff (p : Int4Comparison) (rows : List (Option Int)) :
    p.passes rows = false ↔ ∃ v ∈ rows, p.eval v = some false := by
  simp [← Bool.not_eq_true,passes_iff]

/-- PostgreSQL 16 heap reloptions from src/backend/access/common/reloptions.c.
Other heap access methods require separate option inventories. -/
def heapOptions : List Name := ["oids", "autovacuum_enabled", "user_catalog_table", "vacuum_truncate", "fillfactor",
  "autovacuum_vacuum_threshold", "autovacuum_vacuum_insert_threshold", "autovacuum_analyze_threshold",
  "autovacuum_vacuum_cost_limit", "autovacuum_freeze_min_age", "autovacuum_freeze_max_age", "autovacuum_freeze_table_age",
  "autovacuum_multixact_freeze_min_age", "autovacuum_multixact_freeze_max_age", "autovacuum_multixact_freeze_table_age",
  "log_autovacuum_min_duration", "toast_tuple_target", "parallel_workers", "autovacuum_vacuum_cost_delay",
  "autovacuum_vacuum_scale_factor", "autovacuum_vacuum_insert_scale_factor", "autovacuum_analyze_scale_factor",
  "vacuum_index_cleanup"]

end TableStorage

/-- Initial expression transformation shared by ALTER TYPE USING and domain
definitions. A sublink must be admitted before its test expression, while
ANY(array) transforms the left operand first. Cast targets are resolved
before their arguments. AT TIME ZONE lowers to timezone(zone, timestamp).
An ordinary input leaves all subsequent typing obligations to the caller. -/
inductive FirstInput where
  | ordinary
  | defaultMarker
  | sublink
  | column (qualifier : Option Name) (name : Name) (schema : Option Name)

def firstInput {ε : Type} (castTarget : DataType → Except ε Unit) (exhausted : ε) :
    Nat → Advanced.Expr → Except ε FirstInput
  | 0,_ => .error exhausted
  | _+1,.setToDefault => pure .defaultMarker
  | _+1,.column q n ns => pure (.column q n ns)
  | _+1,.pgScalar (.quantifiedOperator _ _ true) _
  | _+1,.quantifiedQuery .. | _+1,.inQuery .. | _+1,.exists ..
  | _+1,.scalarQuery .. | _+1,.arrayQuery .. => pure .sublink
  | n+1,.cast a t => do
    castTarget t
    firstInput castTarget exhausted n a
  | n+1,.binary _ a _ | n+1,.regex a _ _ _ | n+1,.unary _ a | n+1,.collate a _
  | n+1,.pattern a _ _ | n+1,.isNull a _ | n+1,.distinctFrom a _ _
  | n+1,.between a _ _ _ | n+1,.inList a _ | n+1,.concat a _
  | n+1,.array (a :: _) | n+1,.quantifiedComparison _ _ a _
  | n+1,.call _ (a :: _) | n+1,.coalesce (a :: _) | n+1,.nullIf a _
  | n+1,.pgScalar (.booleanTest ..) [a] | n+1,.pgScalar (.document _) [a]
  | n+1,.pgScalar (.normalized ..) [a] | n+1,.pgScalar (.jsonTest ..) [a]
  | n+1,.pgScalar (.escapedLike ..) [a,_,_] | n+1,.pgScalar (.similar ..) (a :: _)
  | n+1,.pgScalar (.symmetricBetween _) [a,_,_] | n+1,.pgScalar .complement [a]
  | n+1,.pgScalar .exponent [a,_] | n+1,.pgScalar (.quantifiedOperator _ _ false) [a,_]
  | n+1,.pgScalar .atTimeZone [_,a] => firstInput castTarget exhausted n a
  | _+1,_ => pure .ordinary

/-- gram.y parsePartitionStrategy compares identifier bytes case-insensitively. -/
def badPartitionStrategy (c : CreateTable) : Bool :=
  c.options.partitionBy.any (fun (name,_) => !(name.toList.all (·.toNat < 128) && ["hash","list","range"].contains name.toLower))

def actionError : Advanced.Statement → Option String
  | .createTable c => ConstraintActions.table c <|> if badPartitionStrategy c then some "22023" else none
  | _ => none

def exactName (name : Name) : Bool :=
  !name.isEmpty && !name.toList.contains '\u0000' && name.utf8ByteSize ≤ 63

def userColumn (name : Name) : Bool :=
  exactName name && !["ctid", "tableoid", "xmin", "xmax", "cmin", "cmax"].contains name

def literalDefault : Option Advanced.Expr → Bool
  | none | some (.literal _) | some .null => true
  | _ => false

/-- Embedded defaults cannot name other relations or acquire references on a
rename. Existing physical names are retained exactly by PostgreSQL's name type. -/
def isolatedTables (catalog : Catalog) : Bool := catalog.all fun table =>
  exactName table.name && table.schema.all exactName &&
    table.columns.all (fun column => userColumn column.name && literalDefault column.defaultValue)

def exposed (catalog : Catalog) (name : Name) : List CatalogTable :=
  catalog.filter fun table => table.matchesReference name

def eraseTable (catalog : Catalog) (table : CatalogTable) : Catalog :=
  catalog.filter fun other => other.identity != table.identity

def replaceTable (catalog : Catalog) (old changed : CatalogTable) : Catalog :=
  catalog.map fun other => if other.identity == old.identity then changed else other

def renameColumns (table : CatalogTable) (old fresh : Name) : CatalogTable :=
  let rename := fun name => if name == old then fresh else name
  { table with
    columns := table.columns.map fun col => {col with name := rename col.name}
    primaryKey := table.primaryKey.map rename
    uniqueKeys := table.uniqueKeys.map (List.map rename)
    namedKeys := table.namedKeys.map fun (key, cols) => (key, cols.map rename)
    columnCollations := table.columnCollations.map fun (col, id) => (rename col, id) }

/-- Removing the visible name could reveal a previously shadowed table. The
snapshot has resolved visibility bits and cannot recompute a search path. -/
def unshadowed (catalog : Catalog) (table : CatalogTable) : Bool :=
  (catalog.filter (fun other => other.name == table.name)).length == 1

/-- The snapshot records names of key-backed indexes in namedKeys. Require
all keys to be named before certifying a newly allocated relation name. -/
def indexesKnown (table : CatalogTable) : Bool :=
  let registered := table.namedKeys.map Prod.snd
  (table.primaryKey.isEmpty || registered.contains table.primaryKey) &&
    table.uniqueKeys.all registered.contains &&
    table.columns.all (fun col => !(col.primaryKey || col.unique) || registered.contains [col.name])

def indexNameFree (catalog : Catalog) (name : Name) : Bool :=
  catalog.all (fun table => indexesKnown table && !(table.namedKeys.map Prod.fst).contains name)

def namespaceAvailable (catalog : Catalog) (name : Name) : Bool :=
  !catalog.any (fun table => table.name == name) && indexNameFree catalog name

/-- A bare key name denotes an index in the *same* namespace as
the owning table. Without a search path, restrict positive lookups to
the closed single-namespace profile and verify all relation names jointly.
Lack of proof that a name is free is insufficient evidence of occupancy. -/
def knownIndex (catalog : Catalog) (name : Name) : Bool :=
  let names := catalog.flatMap fun t => t.name :: t.namedKeys.map Prod.fst
  exactName name && names.all exactName && decide names.Nodup &&
  catalog.all (fun t => t.schema.isNone && t.exposeUnqualified && indexesKnown t &&
    t.namedKeys.all (fun k => k.2 == t.primaryKey || t.uniqueKeys.contains k.2 ||
      t.columns.any (fun col => (col.primaryKey || col.unique) && k.2 == [col.name]))) &&
  catalog.any (fun t => (t.namedKeys.map Prod.fst).contains name)

theorem knownIndex_not_free (known : knownIndex catalog name = true) :
    indexNameFree catalog name ≠ true := by
  intro free
  have hit := (Bool.and_eq_true_iff.mp known).2
  obtain ⟨table,member,present⟩ := List.any_eq_true.mp hit
  have absent := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp free table member)).2
  rw [present] at absent
  contradiction

/-- Removing a constraint index could expose a table with that same name.
An incomplete index inventory suffices only when every table is visible. -/
def removedIndexesStable (catalog : Catalog) (table : CatalogTable) (names : List Name) : Bool :=
  catalog.all (fun other => other.exposeUnqualified ||
    (indexesKnown table && !names.contains other.name))

/-- Adding a column to populated tables is data-independent for nullable
columns with no default, or for these representable constant defaults. -/
def addableColumn (column : Column) : Bool :=
  userColumn column.name && !column.primaryKey && !column.unique &&
    match column.defaultValue with
    | none | some .null => column.nullable != some false
    | some (.literal (.bool _)) => column.type.name == .bool
    | some (.literal (.text value)) => column.type.name == .text && !value.toList.contains '\u0000'
    | some (.literal (.int value)) => match column.type.name with
      | .smallInt => value ≤ 32767
      | .int => value ≤ 2147483647
      | .bigInt => value ≤ 9223372036854775807
      | _ => false
    | _ => false

def droppingColumn (table : CatalogTable) (name : Name) : CatalogTable :=
  {table with
    columns := (table.columns.filter (·.name != name)).map fun column =>
      if table.primaryKey.contains name && table.primaryKey.contains column.name then
        {column with nullable := some false} else column
    primaryKey := if table.primaryKey.contains name then [] else table.primaryKey
    uniqueKeys := table.uniqueKeys.filter (fun key => !key.contains name)
    namedKeys := table.namedKeys.filter (fun key => !key.2.contains name)
    columnCollations := table.columnCollations.filter (fun pair => pair.1 != name)}

def plainDefinition (query : CreateTable) : Bool :=
  query.options == {} && query.schema.isNone && exactName query.name && query.columns.length ≤ 1600 &&
    query.constraints.isEmpty && query.columns.all (fun col =>
      userColumn col.name && col.defaultValue.isNone && !col.primaryKey && !col.unique)

/-- Occupancy alone cannot establish absence of an earlier parser or
type lookup error. Consider only plain, distinct built-in columns. -/
def indexDestination (query : CreateTable) : Bool :=
  plainDefinition query && decide (query.columns.map Column.name).Nodup &&
  query.columns.all (fun c => c.type.modifiers.isEmpty && [TypeName.int,.smallInt,.bigInt,
    .bool,.real,.doublePrecision,.text,.date].contains c.type.name)

def createdTable (query : CreateTable) : CatalogTable :=
  {name := query.name, columns := query.columns}

/-- Rules describe the exact entire successor list, preserving the order and
all metadata of unrelated tables. New tables use the legacy single namespace. -/
inductive Transition (catalog : Catalog) : Advanced.Statement → Catalog → Prop where
  | drop (resolved : exposed catalog name = [table]) (stable : unshadowed catalog table = true)
      (indexes : removedIndexesStable catalog table (table.namedKeys.map Prod.fst) = true) :
      Transition catalog (.dropTable name ifExists cascade) (eraseTable catalog table)
  | dropMissing (nameValid : exactName name = true) (missing : exposed catalog name = [])
      (noIndex : indexNameFree catalog name = true) :
      Transition catalog (.dropTable name true cascade) catalog
  | renameTable (resolved : exposed catalog name = [table]) (stable : unshadowed catalog table = true)
      (newName : exactName fresh = true) (free : namespaceAvailable catalog fresh = true) :
      Transition catalog (.alterTable name [.renameTable fresh])
        (replaceTable catalog table {table with name := fresh})
  | renameColumn (resolved : exposed catalog name = [table])
      (present : old ∈ table.columns.map Column.name) (newName : userColumn fresh = true)
      (free : fresh ∉ table.columns.map Column.name) :
      Transition catalog (.alterTable name [.renameColumn old fresh])
        (replaceTable catalog table (renameColumns table old fresh))
  | addColumn (resolved : exposed catalog name = [table]) (plain : addableColumn column = true)
      (free : column.name ∉ table.columns.map Column.name) (room : table.columns.length < 1600) :
      Transition catalog (.alterTable name [.addColumn column ifNotExists order])
        (replaceTable catalog table {table with columns := table.columns ++ [column]})
  | addExisting (resolved : exposed catalog name = [table]) (plain : addableColumn column = true)
      (present : column.name ∈ table.columns.map Column.name) :
      Transition catalog (.alterTable name [.addColumn column true order]) catalog
  | dropColumn (resolved : exposed catalog name = [table]) (present : column ∈ table.columns.map Column.name)
      (nonempty : (droppingColumn table column).columns ≠ [])
      (indexes : removedIndexesStable catalog table
        ((table.namedKeys.filter (fun key => key.2.contains column)).map Prod.fst) = true) :
      Transition catalog (.alterTable name [.dropColumn column ifExists false])
        (replaceTable catalog table (droppingColumn table column))
  | dropColumnMissing (resolved : exposed catalog name = [table]) (user : userColumn column = true)
      (missing : column ∉ table.columns.map Column.name) :
      Transition catalog (.alterTable name [.dropColumn column true false]) catalog
  | create (singleNamespace : catalog.all (fun table => table.schema.isNone && table.exposeUnqualified) = true)
      (plain : plainDefinition query = true) (free : namespaceAvailable catalog query.name = true)
      (shape : TableWellFormed (createdTable query)) :
      Transition catalog (.createTable query) (catalog ++ [createdTable query])
  | createExisting (singleNamespace : catalog.all (fun table => table.schema.isNone && table.exposeUnqualified) = true)
      (plain : plainDefinition query = true) (conditional : query.ifNotExists = true)
      (resolved : exposed catalog query.name = [table]) :
      Transition catalog (.createTable query) catalog
  | createExistingIndex (plain : indexDestination query = true)
      (conditional : query.ifNotExists = true) (missing : exposed catalog query.name = [])
      (occupied : knownIndex catalog query.name = true) :
      Transition catalog (.createTable query) catalog

/-- DROP checks the requested object kind even under IF EXISTS. RENAME
and unconditional CREATE instead require the destination name to be free. -/
inductive IndexConflict (catalog : Catalog) : Advanced.Statement → String → Prop where
  | drop (missing : exposed catalog name = []) (occupied : knownIndex catalog name = true) :
      IndexConflict catalog (.dropTable name ifExists cascade) "42809"
  | rename (resolved : exposed catalog name = [table]) (occupied : knownIndex catalog fresh = true) :
      IndexConflict catalog (.alterTable name [.renameTable fresh]) "42P07"
  | create (plain : indexDestination query = true) (required : query.ifNotExists = false)
      (missing : exposed catalog query.name = []) (occupied : knownIndex catalog query.name = true) :
      IndexConflict catalog (.createTable query) "42P07"

theorem IndexConflict.noTransition (failure : IndexConflict catalog stmt code) :
    ¬ Transition catalog stmt result := by
  intro ok
  cases failure with
  | drop missing occupied =>
    cases ok with
    | drop resolved _ _ => simp [missing] at resolved
    | dropMissing _ _ free => exact knownIndex_not_free occupied free
  | rename _ occupied =>
    cases ok with
    | renameTable _ _ _ free => exact knownIndex_not_free occupied (Bool.and_eq_true_iff.mp free).2
  | create _ required _ occupied =>
    cases ok with
    | create _ _ free _ => exact knownIndex_not_free occupied (Bool.and_eq_true_iff.mp free).2
    | createExisting _ _ h _ | createExistingIndex _ h _ _ => simp [required] at h

/-- Relation lookup precedes planning the individual column actions. A
visible base table or a key index can occupy the name. Even when the
schedule is outside the transition language, this is a separate necessary
condition for opening the target in the closed standalone profile. -/
inductive Occupant (catalog : Catalog) (name : Name) : Prop where
  | table (member : t ∈ catalog) (visible : t.matchesReference name = true)
  | index (member : t ∈ catalog) (named : name ∈ t.namedKeys.map Prod.fst)

theorem noOccupant (absent : exposed catalog name = []) (free : indexNameFree catalog name = true) :
    ¬ Occupant catalog name := by
  intro h
  cases h with
  | @table t member visible =>
    have hit : t ∈ exposed catalog name := List.mem_filter.mpr ⟨member,visible⟩
    rw [absent] at hit
    contradiction
  | @index t member named =>
    have clean := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp free t member)).2
    simp [named] at clean

/-- Evidence for early errors on the standalone, closed table profile.
ALTER without IF EXISTS must bind its relation before these column actions.
ON COMMIT on a permanent heap fails before ordinary name duplication, except
when IF NOT EXISTS can skip the operation. No lookup of a requested OF type
or LIKE relation can intervene on the empty declarations admitted here. -/
inductive EarlyFailure (catalog : Catalog) : Advanced.Statement → String → Prop where
  | missing (nameValid : exactName name = true) (missing : exposed catalog name = [])
      (free : indexNameFree catalog name = true) :
      EarlyFailure catalog (.alterTable name (action :: rest)) "42P01"
  | drop (nameValid : exactName name = true) (missing : exposed catalog name = [])
      (free : indexNameFree catalog name = true) :
      EarlyFailure catalog (.dropTable name false true) "42P01"
  | onCommit (plain : plainDefinition c = false)
      (shape : c.schema.isNone && c.columns.isEmpty && c.constraints.isEmpty &&
        c.options.onCommit.isSome && c.options == {onCommit := c.options.onCommit} && exactName c.name &&
        (!c.ifNotExists || namespaceAvailable catalog c.name)) :
      EarlyFailure catalog (.createTable c) "42P16"

theorem EarlyFailure.excludesOccupant (failure : EarlyFailure catalog (.alterTable name actions) code) :
    ¬ Occupant catalog name := by
  cases failure with
  | missing _ absent free => exact noOccupant absent free

theorem EarlyFailure.noTransition (failure : EarlyFailure catalog stmt code) :
    ¬ Transition catalog stmt result := by
  intro ok
  cases failure with
  | missing _ absent _ | drop _ absent _ =>
    cases ok <;> simp_all
  | onCommit plain _ =>
    cases ok <;> simp_all [indexDestination]

def earlyFailure? (catalog : Catalog) (stmt : Advanced.Statement) :
    Option {code // EarlyFailure catalog stmt code} :=
  match stmt with
  | .dropTable name false true => do
    if h : exactName name && indexNameFree catalog name then
      if m : exposed catalog name = [] then
        let parts := Bool.and_eq_true_iff.mp h
        return ⟨"42P01",.drop parts.1 m parts.2⟩
    none
  | .alterTable name (a :: more) => do
    if more.isEmpty then
      guard (a matches .setType .. | .setNotNull _ | .dropNotNull _ | .setDefault .. |
        .dropDefault _ | .dropColumn _ _ true)
    else
      guard ((a :: more).all (fun cmd => !(cmd matches .renameColumn .. | .renameTable _)) &&
        catalog.all (fun t => t.namedKeys.all (fun key => exactName key.1)))
    if h : exactName name && indexNameFree catalog name then
      if m : exposed catalog name = [] then
        let parts := Bool.and_eq_true_iff.mp h
        return ⟨"42P01",.missing parts.1 m parts.2⟩
    none
  | .createTable c => do
    if h : c.schema.isNone && c.columns.isEmpty && c.constraints.isEmpty &&
        c.options.onCommit.isSome && c.options == {onCommit := c.options.onCommit} && exactName c.name &&
        (!c.ifNotExists || namespaceAvailable catalog c.name) then
      if plain : plainDefinition c = false then return ⟨"42P16",.onCommit plain h⟩
    none
  | _ => none

structure Certificate (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (statement : Advanced.Statement) where
  parserRules : actionError statement = none
  outputCatalog : Catalog
  beforeWellFormed : WellFormedEnvironment catalog params
  beforeCollations : CollationEnvironment profile catalog
  beforeSupported : SupportedEnvironment catalog params
  isolated : isolatedTables catalog = true
  transition : Transition catalog statement outputCatalog
  afterWellFormed : WellFormedEnvironment outputCatalog params
  afterCollations : CollationEnvironment profile outputCatalog
  afterSupported : SupportedEnvironment outputCatalog params

theorem not_certified_of_badPartitionStrategy (h : badPartitionStrategy c = true) :
    ¬ Nonempty (Certificate p tables ps (.createTable c)) := by
  rintro ⟨cert⟩
  have := cert.parserRules
  cases e : ConstraintActions.table c <;> simp [actionError,e,h] at this

end SQLean.DDLContract
