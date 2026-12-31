import SQLean.IndexContract.Spec
import SQLean.BaseTypeContract.Spec

namespace SQLean.IndexDefinitionContract
open Advanced SelectContract
abbrev Issue := BaseTypeContract.Issue
abbrev Result := BaseTypeContract.Result
abbrev need := BaseTypeContract.need
abbrev covered := BaseTypeContract.covered

def profileName := "sqlean-pg16-expression-index-v0.1"

/-- pg_tablespace rows and effective CREATE privilege for this role. The
default setting is already resolved (including the database default). -/
structure Space where
  name : Name
  canCreate : Bool
  deriving Repr, BEq, Inhabited

structure Layout where
  database : Name
  databaseSpace : Name
  effectiveSpace : Name
  spaces : List Space
  deriving Repr, BEq, Inhabited

def legalLayout (s : Layout) :=
  (s.spaces.map Space.name).Nodup && (s.spaces.map Space.name).contains s.databaseSpace &&
    (s.spaces.map Space.name).contains s.effectiveSpace && s.databaseSpace != "pg_global" && !s.database.isEmpty

def physicalSpace (s : Layout) (c : CreateIndexDefinition) : Result (Option Name) := do
  let name := c.tablespace.getD s.effectiveSpace
  let some space := s.spaces.find? (·.name == name) | throw (.sql "42704")
  need (name == s.databaseSpace || space.canCreate) "42501"
  need (name != "pg_global") "22023"
  return if name == s.databaseSpace then none else some name

def keyExpr (k : WrittenIndexKey) : Advanced.Expr :=
  match k.term with | .column n => .column none n | .expression e => e

def source (c : CreateIndexDefinition) : From := .table c.target.name none [] c.target.schema

def items (c : CreateIndexDefinition) :=
  ((c.keys ++ c.includes).map keyExpr ++ c.predicate.toList).map (Advanced.SelectItem.expression · none)

def ordinaryScalar (s : ScalarType) := s.numericRank.isSome || s.isString || s == .bool

/-- Only built-in scalar signatures whose operator and coercion procedures
are immutable. A date/time/extension overload needs its own volatility rule. -/
def immutable (table : CatalogTable) : Nat → Advanced.Expr → Result Unit
  | 0, _ => throw (.outside "volatility recursion bound")
  | f+1, e => do
    match e with
    | .literal _ | .decimal _ | .null => pure ()
    | .column _ n _ =>
      covered (table.columns.any fun c => c.name == n && (concreteType c.type).any ordinaryScalar)
        "expression operand type and built-in operator volatility"
    | .contextValue _ => throw (.sql "42P17")
    | .setToDefault => throw (.sql "42601")
    | .countAll | .aggregate .. | .filteredAggregate .. => throw (.sql "42803")
    | .rowNumber .. | .pgScalar (.windowed _) _ => throw (.sql "42P20")
    | .scalarQuery .. | .arrayQuery .. | .inQuery .. | .quantifiedQuery .. | .exists .. => throw (.sql "0A000")
    | .binary _ a b | .distinctFrom a b _ | .regex a b .. | .pattern a b _ | .nullIf a b =>
      immutable table f a; immutable table f b
    | .concat a b =>
      -- textanycat/anytextcat use output functions and are STABLE.
      let stringOperand : Advanced.Expr → Bool
        | .literal (.text _) => true
        | .column _ n _ => table.columns.any fun c => c.name == n && (concreteType c.type).any ScalarType.isString
        | _ => false
      covered (stringOperand a && stringOperand b) "textcat operand signatures"
    | .unary _ a | .isNull a _ | .collate a _ => immutable table f a
    | .cast a t =>
      covered ((concreteType t).any ordinaryScalar) "cast volatility"
      immutable table f a
    | .coalesce xs | .greatest xs | .least xs => xs.forM (immutable table f)
    | .call ns xs =>
      covered (ns == ["left"] || ns == ["pg_catalog","left"] || ns == ["lower"] || ns == ["pg_catalog","lower"] ||
        ns == ["upper"] || ns == ["pg_catalog","upper"]) "routine signature and volatility"
      xs.forM (immutable table f)
    | _ => throw (.outside "expression volatility or planner transformation")

def variableName : Advanced.Expr → Option Name
  | .column _ n _ => some n | .collate a _ => variableName a | _ => none

def termName (k : WrittenIndexKey) : Name :=
  match k.term with
  | .column n => n
  | .expression e => let (strength,n) := outputLabel e; if strength == 0 then "expr" else n

def intent (c : CreateIndexDefinition) : CreateIndex :=
  ⟨c.unique,c.concurrently,c.ifNotExists,c.name,c.target.schema,c.target.name,c.target.inheritance == .only,c.method,
    c.keys.map (fun k => {name := termName k}), c.includes.map termName,c.nullsNotDistinct⟩

/-- Stock scalar hash classes have the same default names as B-tree in
this subset. Bit strings lack those hash classes. The polymorphic array
class needs a separate check of the element type's hash support. -/
private def hashClass (t : ScalarType) (op : Option (List Name)) : Result Name := do
  let some base := IndexContract.defaultClass t | throw (.outside "hash key type")
  let defaults := ["int2_ops","int4_ops","int8_ops","float4_ops","float8_ops","numeric_ops",
    "text_ops","bpchar_ops","name_ops","bool_ops","bytea_ops","jsonb_ops","uuid_ops",
    "date_ops","time_ops","timetz_ops","timestamp_ops","timestamptz_ops","interval_ops"]
  covered (defaults.contains base) "hash support function inventory"
  let some names := op | return base
  let n ← match names with | [n] | ["pg_catalog",n] => pure n | _ => throw (.outside "hash opclass namespace")
  if n == base then return n
  -- VARCHAR resolves to text_ops by default. Both text and varchar are
  -- implicitly binary coercible to bpchar. The converse does not hold.
  if base == "text_ops" && ["varchar_ops","varchar_pattern_ops","text_pattern_ops","bpchar_ops",
      "bpchar_pattern_ops"].contains n then return n
  if base == "bpchar_ops" && n == "bpchar_pattern_ops" then return n
  -- int4 is binary coercible to oid, including for a hash key.
  if base == "int4_ops" && n == "oid_ops" then return n
  -- Every other stock hash class takes a different input type. Keep
  -- unrecognized spellings open for user-defined classes.
  let others := ["aclitem_ops","array_ops","bpchar_pattern_ops","char_ops","cid_ops","cidr_ops","enum_ops",
    "inet_ops","macaddr8_ops","macaddr_ops","multirange_ops","oid_ops","oidvector_ops","pg_lsn_ops",
    "range_ops","record_ops","text_pattern_ops","tid_ops","varchar_ops","varchar_pattern_ops","xid8_ops","xid_ops"]
  if defaults.contains n || others.contains n then throw (.sql "42804")
  throw (.outside "hash operator class and binary coercibility")

/-- Keep the column-only syntax tree but reuse the complete physical
definition checker when a hash index layout has been supplied. -/
def columnDefinition (c : CreateIndex) : CreateIndexDefinition :=
  ⟨c.unique, c.concurrently, c.ifNotExists, c.name,
    ⟨c.table,c.schema,none,if c.only then .only else .descendants⟩, c.method,
    c.keys.map (fun k => ⟨.column k.name,k.collation,k.opclass,[],k.descending,k.nullsFirst⟩),
    c.includes.map (fun n => ⟨.column n,none,none,[],none,none⟩),
    c.nullsNotDistinct,[],none,none⟩

def keyClass (method : Name) (t : ScalarType) (op : Option (List Name)) : Result Name := do
  if method == "hash" then return ← hashClass t op
  let base ← match method with
    | "btree" => match IndexContract.defaultClass t with
      | some cls => pure cls | none => throw (.outside "B-tree operator class inventory")
    | "gin" => match t with
      | .jsonb => pure "jsonb_ops" | .array _ => pure "array_ops" | _ => throw (.outside "GIN operator class")
    | "brin" => match t with
      | .int32 => pure "int4_minmax_ops" | .bytea => pure "bytea_minmax_ops" | _ => throw (.outside "BRIN operator class")
    | _ => throw (.outside "access method catalog")
  let some names := op | return base
  let n ← match names with | [n] | ["pg_catalog",n] => pure n | _ => throw (.outside "opclass namespace")
  if n == base then return base
  if method == "brin" && t == .bytea && n == "bytea_bloom_ops" then return n
  if method == "btree" && t.isString && n == "text_pattern_ops" && (t == .text || t matches .varchar _) then return n
  throw (.outside "operator class and binary coercibility")

def optionValue (o : IndexParameter) : Result String :=
  match o.value with | none => pure "true" | some v => BaseTypeContract.valueText v

def numericRange (v : String) (lo hi : Nat) : Result Unit := do
  let some i := v.toInt? | throw (.outside "GUC integer syntax")
  covered (!(v.startsWith "0") || v == "0") "GUC nondecimal integer syntax"
  need (i >= lo && i <= hi) "22023"

def storage (method : Name) (opts : List IndexParameter) : Result (List String) := do
  -- transformRelOptions rejects unknown namespaces ahead of AM option validation.
  need (opts.all (·.qualifier.isNone)) "22023"
  let mut out := []
  let mut seen := []
  for o in opts do
    let v ← optionValue o
    if (method == "btree" && o.name == "deduplicate_items") || (method == "gin" && o.name == "fastupdate") ||
       (method == "brin" && o.name == "autosummarize") then
      covered (["on","off","true","false","1","0","yes","no"].contains v.toLower) "boolean storage input"
    else if (method == "btree" || method == "hash") && o.name == "fillfactor" then
      need o.value.isSome "22023"
      numericRange v 10 100
    else if method == "brin" && o.name == "pages_per_range" then numericRange v 1 131072
    else if method == "gin" && o.name == "gin_pending_list_limit" then numericRange v 64 2147483647
    else if method == "hash" then throw (.sql "22023")
    else if method == "btree" && o.name != "vacuum_cleanup_index_scale_factor" then throw (.sql "22023")
    else throw (.outside "access-method option inventory")
    need (!seen.contains o.name) "22023"
    seen := seen ++ [o.name]
    out := out ++ [o.name ++ "=" ++ v]
  return out

structure Key where
  attnum : Nat
  className : Name
  collation : Option Name
  flags : Nat
  parameters : List String
  deriving Repr, BEq, Inhabited

structure Entry where
  schema : Name
  name : Name
  table : Name
  method : Name
  unique : Bool
  nullsNotDistinct : Bool
  keys : List Key
  includes : List Nat
  storage : List String
  tablespace : Option Name
  hasPredicate : Bool
  deriving Repr, BEq, Inhabited

def brinParameters (cls : Name) (os : List IndexParameter) : Result (List String) := do
  if os.isEmpty then return []
  if cls != "bytea_bloom_ops" then throw (.sql "22023")
  covered (os.length == 1 && os.all (fun o => o.qualifier.isNone && o.name == "n_distinct_per_range"))
    "bloom option inventory"
  let o := os.head!
  let v ← optionValue o
  -- Compare the decimal exactly over a bounded precision interval on which
  -- binary64 rounding cannot move a value across either accepted boundary.
  let negative := v.startsWith "-"
  let raw := if negative then (v.drop 1).toString else v
  let parts := raw.splitOn "."
  let digits := String.join parts
  covered (parts.length <= 2 && !digits.isEmpty && digits.length <= 9 && digits.toList.all Char.isDigit)
    "BRIN bloom float precision and exponent"
  let scale := 10 ^ ((parts[1]?).getD "").length
  let some magnitude := digits.toNat? | throw (.outside "decimal input")
  need (!negative || magnitude <= scale) "22023"
  return [o.name ++ "=" ++ v]

/-- PostgreSQL checks the relation name before the access method parses
operator-class parameters. On a name collision retain the written options
for the requested key. No such options will be installed in the catalog. -/
private def keyParameters (occupied : Bool) (cls : Name) (opts : List IndexParameter) : Result (List String) := do
  if !occupied then return ← brinParameters cls opts
  covered (opts.all (·.qualifier.isNone) && (opts.map (·.name)).Nodup) "operator class option names"
  opts.mapM fun o => do return o.name ++ "=" ++ (← optionValue o)

def compileKey (p : Profile) (t : CatalogTable) (method : Name) (occupied : Bool)
    (pair : WrittenIndexKey × OutputColumn) : Result Key := do
  let (k,o) := pair
  let attr := (variableName (keyExpr k)).map (fun n => (t.columns.map Column.name).idxOf n + 1)
  let cls ← keyClass method o.type.base k.opclass
  let coll ← match k.collation with
    | none => pure o.collation
    | some ns => do
      let some info := p.collations.lookup ns | throw (.sql "42704")
      need o.type.base.collatable "42804"
      pure (some info.id)
  covered (!o.type.base.collatable || coll.isSome) "indeterminate index collation"
  need (method == "btree" || (k.nullsFirst.isNone && k.descending.isNone)) "0A000"
  let desc := k.descending.getD false
  let flags := (if desc then 1 else 0) + (if k.nullsFirst.getD desc then 2 else 0)
  return ⟨attr.getD 0,cls,coll.map CollationId.label,flags,← keyParameters occupied cls k.parameters⟩

def prep (s : Layout) (c : CreateIndexDefinition) : Result Unit := do
  covered (!c.concurrently) "multi-transaction concurrent index build"
  need (c.target.database.all (· == s.database)) "0A000"
  need (!c.keys.isEmpty) "42P17"
  need (c.keys.length + c.includes.length <= 32) "54011"
  let _ ← physicalSpace s c
  let method := c.method.getD "btree"
  covered (["btree","gin","brin","hash"].contains method) "access method inventory"
  need (method == "btree" || (!c.unique && c.includes.isEmpty)) "0A000"
  need (method != "hash" || c.keys.length == 1) "0A000"

def includeAttr (t : CatalogTable) (k : WrittenIndexKey) : Result Nat := do
  let .column field := k.term | throw (.sql "0A000")
  need (k.collation.isNone && k.opclass.isNone && k.nullsFirst.isNone && k.descending.isNone) "42P17"
  return (t.columns.map Column.name).idxOf field + 1

def compile (p : Profile) (tables : Catalog) (st : IndexContract.State) (s : Layout) (t : CatalogTable)
    (c : CreateIndexDefinition) (output : List OutputColumn) : Result Entry := do
  let n ← match IndexContract.indexName tables st t (intent c) with
    | some name => pure name | _ => throw (.outside "index name allocation")
  covered (IndexContract.ordinaryName (IndexContract.object t n)) "index name length or special namespace"
  let method := c.method.getD "btree"
  if let some pred := c.predicate then
    if pred matches .null | .literal (.text _) then throw (.outside "contextual predicate coercion")
    need (output.getLast?.any (·.type.base == .bool)) "42804"
  let opts ← storage method c.storage
  let occupied := (IndexContract.objectNames tables st).contains (IndexContract.object t n)
  let keys ← (c.keys.zip output).mapM (compileKey p t method occupied)
  let includes ← c.includes.mapM (includeAttr t)
  return ⟨t.schema.getD "public",n,t.name,method,c.unique,c.nullsNotDistinct.getD false,
    keys,includes,opts,← physicalSpace s c,c.predicate.isSome⟩

/-- A partial or expression index carries no unconditional column-only unique
arbiter. A full unique index on simple columns uses the existing table contract. -/
def simpleEntry (e : Entry) (c : CreateIndexDefinition) : Option IndexContract.Entry := do
  guard (e.unique && !e.hasPredicate && e.method == "btree" && e.keys.all (·.attnum != 0))
  let ks ← (c.keys.zip e.keys).mapM fun (w,k) => do
    let n ← variableName (keyExpr w)
    pure (IndexContract.Key.mk n k.className k.collation (k.flags % 2 == 1) (k.flags >= 2))
  return ⟨e.schema,e.name,e.table,true,e.nullsNotDistinct,ks,c.includes.map termName,"btree",true⟩

def after (tabs : Catalog) (st : IndexContract.State) (t : CatalogTable) (e : Entry) (c : CreateIndexDefinition) : Catalog × IndexContract.State :=
  match simpleEntry e c with
  | some entry => (IndexContract.updatedTables tabs t entry, {st with indexes := st.indexes ++ [entry]})
  | none => (tabs, {st with otherRelations := st.otherRelations ++ [⟨e.schema,e.name⟩]})

def immutableKey (t : CatalogTable) (fuel : Nat) (k : WrittenIndexKey) : Result Unit := do
  if let .expression e := k.term then
    covered (!(e matches .null | .literal (.text _))) "untyped index expression result"
    if (variableName e).isNone then immutable t fuel e

def immutableAll (t : CatalogTable) (c : CreateIndexDefinition) (fuel : Nat) : Result Unit := do
  if let some e := c.predicate then immutable t fuel e
  let _ ← c.keys.mapM (immutableKey t fuel)
  pure ()

structure Certificate (p : Profile) (tables : Catalog) (state : Option IndexContract.State) (layout : Option Layout)
    (c : CreateIndexDefinition) where
  before : IndexContract.State
  config : Layout
  supplied : state = some before ∧ layout = some config
  inventory : IndexContract.inventory p tables before = true
  configuration : legalLayout config = true
  environment : WellFormedEnvironment tables [] ∧ SupportedEnvironment tables [] ∧ CollationEnvironment p tables
  table : CatalogTable
  target : tables.filter (IndexContract.matchesTarget (intent c)) = [table]
  prepared : prep config c = .ok ()
  fuel : Nat
  volatility : immutableAll table c fuel = .ok ()
  scope : Scope
  sourceValid : SourceValid p tables [] [] (some (source c)) scope []
  output : List OutputColumn
  types : ItemsValidCore NoSubqueries p [] [] scope (items c) output []
  entry : Entry
  descriptor : compile p tables before config table c output = .ok entry
  created : Bool
  occupied : (IndexContract.objectNames tables before).contains (IndexContract.object table entry.name) = !created
  conditional : created = true ∨ c.ifNotExists = true
  afterTables : Catalog
  afterState : IndexContract.State
  successor : (afterTables,afterState) = if created then after tables before table entry c else (tables,before)
  successorInventory : IndexContract.inventory p afterTables afterState = true

theorem prep_excludes_certificate (l : Layout) (c : CreateIndexDefinition) (code : String)
    (failure : prep l c = .error (.sql code)) (cert : Certificate p tables state (some l) c) : False := by
  have equal := Option.some.inj cert.supplied.2
  have change := congrArg (prep · c) equal
  have impossible := failure.symm.trans (change.trans cert.prepared)
  contradiction

end SQLean.IndexDefinitionContract
