import SQLean.DDLContract.StorageProperties
import SQLean.DDLContract.HeapSettings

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
  deriving BEq, Repr, Inhabited

def State.coherent (st : State) (s : TableNamespace.State) (tables : Catalog) : Bool :=
  let supplied := fun (id : ObjectName) => tables.any (fun t => t.schema == some id.1 && t.name == id.2)
  st.schemas.Nodup && s.namespaces.all st.schemas.contains && st.tempSchema.all st.schemas.contains &&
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
  | partitionDefault | partitionType | partitionOverlap | storageOption | partitionSubquery | generatedWindow | ordinary (reason : SchemaCreate.Error)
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
  let some bound := toBound strategy clause | throw .unsupported
  let children := st.stored.filter (·.parents.contains id)
  let some old := children.mapM (·.properties.bound) | throw .unsupported
  unless bound.nonempty && !old.any (·.overlaps bound) do throw .partitionOverlap
  if old.any (·.kind == "default") then throw .unsupported
  return (columns,bound)

/-- PostgreSQL 16 heap reloptions from src/backend/access/common/reloptions.c.
Other heap access methods require separate option inventories. -/
def heapOptions : List Name := ["oids", "autovacuum_enabled", "user_catalog_table", "vacuum_truncate", "fillfactor",
  "autovacuum_vacuum_threshold", "autovacuum_vacuum_insert_threshold", "autovacuum_analyze_threshold",
  "autovacuum_vacuum_cost_limit", "autovacuum_freeze_min_age", "autovacuum_freeze_max_age", "autovacuum_freeze_table_age",
  "autovacuum_multixact_freeze_min_age", "autovacuum_multixact_freeze_max_age", "autovacuum_multixact_freeze_table_age",
  "log_autovacuum_min_duration", "toast_tuple_target", "parallel_workers", "autovacuum_vacuum_cost_delay",
  "autovacuum_vacuum_scale_factor", "autovacuum_vacuum_insert_scale_factor", "autovacuum_analyze_scale_factor",
  "vacuum_index_cleanup"]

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

/-- The target of a self-reference is the table created in the same command.
Its key and index metadata are available before PostgreSQL installs FK triggers. -/
private def selfReference (target : ObjectName) (table : CatalogTable) (props : Properties)
    (onColumn : Option Name) (r : TableRule) : Except Error StoredConstraint := do
  let .references locals ref keys actions matchType := r.clause | throw .unsupported
  unless ref.name == target.2 && ref.schema.all (· == target.1) do throw .unsupported
  let localKeys := onColumn.map List.singleton |>.getD locals
  unless !localKeys.isEmpty && localKeys.Nodup && keys.Nodup do throw .unsupported
  let refKeys := if keys.isEmpty then table.primaryKey else keys
  let some localFields := localKeys.mapM (columnIndex table.columns) | throw (.constraintAction "42703")
  let some targetFields := refKeys.mapM (columnIndex table.columns) | throw (.constraintAction "42703")
  unless !refKeys.isEmpty && localKeys.length == refKeys.length do throw .unsupported
  let some (idx,_) := table.namedKeys.find? (fun (_,ns) => ns == refKeys) | throw .unsupported
  unless !props.constraints.any (fun c => c.name == idx && c.deferrable) do throw .unsupported
  unless (localFields.zip targetFields).all (fun ((_,l),(_,t)) =>
    [TypeName.int,.smallInt,.bigInt,.text].contains l.type.name && l.type == t.type) do throw .unsupported
  unless (actions.map Prod.fst).Nodup do throw .unsupported
  let update := (actions.lookup false).getD .noAction
  let deletion := (actions.lookup true).getD .noAction
  let subset := match deletion with | .setNullColumns ns | .setDefaultColumns ns => ns.eraseDups | _ => []
  let some setAttrs := subset.mapM (fun n => (columnIndex table.columns n).map Prod.fst) | throw (.constraintAction "42703")
  unless subset.all localKeys.contains do throw (.constraintAction "42P10")
  let some (df,de) := timing r.attributes | throw .unsupported
  let name := r.name.getD (String.intercalate "_" (target.2 :: localKeys ++ ["fkey"]))
  unless exactName name && !props.constraints.any (·.name == name) && !table.namedKeys.any (·.1 == name) do throw .unsupported
  let detail : ForeignKeyDetails := ⟨target,refKeys,idx,if matchType == some .full then "f" else "s",
    fkCode update,fkCode deletion,setAttrs⟩
  return ⟨name,"f",df,de,true,localKeys,none,some detail⟩

private def literalColumnDefault (col : Column) (e : Advanced.Expr) : Bool :=
  match concreteType col.type, e with
  | some .bool, .literal (.bool _) => true
  | some .text, .literal (.text s) => !s.toList.contains '\u0000'
  | some .smallInt, .literal (.int n) => n ≤ 32767
  | some .int32, .literal (.int n) => n ≤ 2147483647
  | some .int64, .literal (.int n) => n ≤ 9223372036854775807
  | _, _ => false

def apply (tables : Catalog) (s : TableNamespace.State) (st : State) (c : CreateTable) : Except Error Result := do
  let o := c.options
  let temp := o.persistence == .temporary
  if let some code := ConstraintActions.table c then throw (.constraintAction code)
  if badPartitionStrategy c then throw .badStrategy
  unless st.builtinNamespace && s.searchPath.contains "pg_catalog" do throw .unsupported
  if c.schema == some "pg_temp" then throw .unsupported
  if c.schema.any (fun n => !st.schemas.contains n) then throw .namespace
  let target ← if temp then do
    unless st.tempPrivilege do throw .permission
    let some n := st.tempSchema | throw .unsupported
    unless n.startsWith "pg_temp_" && (n.drop 8).toString.toNat?.isSome do throw .unsupported
    unless c.schema.all (· == n) do throw .unsupported
    pure n
    else pure (c.schema.getD s.creationSchema)
  unless s.namespaces.contains target do throw .unsupported
  unless s.createSchemas.contains target do throw .permission
  if s.relations.contains (target,c.name) then
    unless o == {} && c.constraints.isEmpty && (c.columns.map Column.name).Nodup &&
      c.columns.all (fun col => userColumn col.name && (concreteType col.type).isSome &&
        !col.primaryKey && !col.unique && col.defaultValue.isNone) do throw .unsupported
    if c.ifNotExists then return ⟨tables,s,st⟩ else throw (.ordinary .duplicate)
  -- transformCreateStmt checks this before transformColumnDefinition or parent lookup.
  if o.origin == .ordinary && o.partitionBy.isSome && !o.inherits.isEmpty then
    throw (.constraintAction "42P17")
  if o.origin matches .partition .. then
    if o.declarations.any (fun
        | .overrideColumn _ _ rules => rules.any (fun r => r.clause matches .identity ..)
        | _ => false) then
      throw (.constraintAction "0A000")
  unless o.onCommit.isNone || temp do throw .badCommit
  let mut props : Properties := {}
  let mut cols := c.columns
  let mut ofType := none
  let mut partitionParent := none
  match o.origin with
  | .ordinary => pure ()
  | .partition parent clause =>
    let id ← resolveParent s parent
    unless o == {origin:=o.origin} && cols.isEmpty && c.constraints.isEmpty do throw .unsupported
    let (fields,bound) ← childBound tables st id clause
    cols := fields
    props := {props with bound:=some bound}
    partitionParent := some id
  | .typed r =>
    unless watched s r do throw .unsupported
    let some id := refId s.types s.searchPath r | throw .missingType
    let [shape] := st.compositeTypes.filter (·.id == id) | throw .unsupported
    unless shape.usable do throw .permission
    unless o.declarations.isEmpty && cols.isEmpty && c.constraints.isEmpty && o.inherits.isEmpty && o.likeTable.isNone do throw .unsupported
    let some fs := shape.fields.mapM typeColumn | throw .unsupported
    cols := fs
    ofType := some id
  let mut parents := []
  for r in o.inherits do
    let id ← resolveParent s r
    parents := parents ++ [id]
  unless parents.Nodup && (parents.isEmpty || o.persistence == .permanent) do throw .unsupported
  let inherited ← parents.mapM (parentColumns tables st)
  cols := inherited.flatten ++ cols
  if let some (r,flags) := o.likeTable then
    let id ← resolveParent s r
    unless flags.all (fun f => !f.1) && c.columns.isEmpty do throw .unsupported
    cols := cols ++ (← parentColumns tables st id)
  if let some (rawMethod,written) := o.partitionBy then
    let method := rawMethod.toLower
    let exprs := written.map WrittenPartitionKey.expr
    if exprs == [.setToDefault] then throw .partitionDefault
    if exprs.any forbiddenSubquery then throw .partitionSubquery
    unless o.origin == .ordinary && parents.isEmpty && o.accessMethod.isNone && o.persistence == .permanent &&
      c.constraints.isEmpty && c.columns.all (fun c => !c.primaryKey && !c.unique) do throw .unsupported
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
    let some keys := partitionKeys (target,c.name) keyColumns method (s.searchPath.head? == some "pg_catalog") written
      | throw .unsupported
    props := {props with partition := some (method,keys)}
  if let some ts := o.tablespace then
    unless st.tablespaces.contains ts do throw .missingSpace
    throw .unsupported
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
  for (_,r) in rules do
    if let .collate path := r.clause then
      let ref : TableDefinitionRef ← match path with
        | [n] => pure ⟨none,n⟩
        | [ns,n] => pure ⟨some ns,n⟩
        | _ => throw .unsupported
      if !(ref.schema.all (· == "pg_catalog") && ["C","POSIX","default"].contains ref.name) then
        let some entries := st.collations | throw .unsupported
        if ref.schema.any (fun ns => !st.schemas.contains ns) then throw .namespace
        unless (refId entries s.searchPath ref).isSome do throw (.constraintAction "42704")
        throw .unsupported
  if let some am := o.accessMethod then
    unless st.accessMethods.contains am do
      if ["btree","hash","gist","spgist","gin","brin"].contains am then throw (.constraintAction "55000")
      let some indexMethods := st.indexAccessMethods | throw .unsupported
      if indexMethods.contains am then throw (.constraintAction "55000")
      throw .missingMethod
    unless am == "heap" do throw .unsupported
  for (_,r) in rules do
    if let .references _ ref _ _ _ := r.clause then
      unless ref.name == c.name && ref.schema.all (· == target) do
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
  let mut indexes := []
  let mut keys := c.constraints
  let mut keyNames : List SchemaCreate.KeyNaming := []
  let mut foreign : List (Option Name × TableRule) := []
  let mut detailedKeys : List (List Name × StoredConstraint) := []
  let mut collations : List (Name × CollationId) := []
  for (n,r) in rules do
    if r.clause matches .references .. then
      foreign := foreign ++ [(n,r)]
      continue
    if let .key primary distinct dest index := r.clause then
      unless o.partitionBy.isNone && (cols.map Column.name).Nodup do throw .unsupported
      let members ← match dest with
        | .usingIndex _ => throw (.constraintAction "0A000")
        | .columns xs => pure xs
        | .column => match n with | some col => pure [col] | none => throw .unsupported
      unless !members.isEmpty && members.Nodup && (members ++ index.includes).length ≤ 32 do throw .unsupported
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
        literalColumnDefault col value do throw .unsupported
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
        | _ => throw .unsupported
      let some ty := concreteType col.type | throw .unsupported
      unless ty.collatable do throw .partitionType
      collations := collations ++ [(col.name,id)]
      continue
    if let some (k,idx) := structuralConstraint s targetId cols n r then
      unless !props.constraints.any (·.name == k.name) && o.partitionBy.isNone do throw .unsupported
      props := {props with constraints:=props.constraints ++ [k]}
      if idx then indexes := indexes ++ [(target,k.name)]
      continue
    let some col := n.bind (fun f => cols.find? (·.name == f)) | throw .unsupported
    unless r.name.isNone && r.attributes.isEmpty && !props.attributes.any (·.column == col.name) do throw .unsupported
    let attr : AttributeSetting ← match r.clause with
      | .storage m => do
        unless col.type == ⟨.text,[]⟩ do throw .unsupported
        let some (_,code) := [("plain","p"),("external","e"),("main","m"),("extended","x")].find? (·.1 == m) | throw .unsupported
        pure {column:=col.name,storage:=some code}
      | .compression "pglz" => do
        unless col.type == ⟨.text,[]⟩ do throw .unsupported
        pure {column:=col.name,compression:=some "p"}
      | .generated (.concat (.column none src none) (.literal (.text text))) true => do
        let some (i,input) := columnIndex cols src | throw .unsupported
        unless col.type == ⟨.text,[]⟩ && input.type == ⟨.int,[]⟩ && src != col.name &&
          !rules.any (fun (n,other) => n == some src && (other.clause matches .generated ..)) do throw .unsupported
        pure {column:=col.name,generated:=["int4-text-concat",toString i,text]}
      | .generated expr true => do
        unless col.type == ⟨.int,[]⟩ && o.partitionBy.isNone && o.inherits.isEmpty &&
          !rules.any (fun (_,other) => other.clause matches .references ..) &&
          !props.sequences.any (·.column == col.name) do throw .unsupported
        let generated := rules.filterMap fun (name,other) =>
          if other.clause matches .generated .. then name else none
        let some stored := generatedInt4 cols generated expr | throw .unsupported
        pure {column:=col.name,generated:=stored}
      | .identity always opts => do
        let some ty := (match col.type.name with | .int => some SequenceType.integer | .smallInt => some .smallint | .bigInt => some .bigint | _ => none) | throw .unsupported
        unless col.defaultValue.isNone && col.nullable != some true && !props.sequences.any (·.column == col.name) do throw .unsupported
        let some seq := sequenceFor s targetId col ty "i" (opts.map fun | .start v => .start v | .increment v => .increment v | .cycle b => .cycle b) | throw .unsupported
        props := {props with sequences := props.sequences ++ [seq]}
        cols := cols.map fun other => if other.name == col.name then {other with nullable:=some false} else other
        pure {column:=col.name,identity:=some (if always then "a" else "d")}
      | _ => throw .unsupported
    props := {props with attributes:=props.attributes ++ [attr]}
  unless (props.sequences.map (·.name)).Nodup && (cols.map Column.name).Nodup do throw .unsupported
  -- Keep literal defaults on the exact catalog result. Namespace/key allocation
  -- uses their column declarations and is independent of these constant values.
  unless cols.all (fun col => col.defaultValue.all (literalColumnDefault col)) do throw .unsupported
  for (name,r) in rules do
    if r.clause matches .generated .. | .identity .. then
      unless (name.bind (fun n => cols.find? (·.name == n))).all (·.defaultValue.isNone) do throw .unsupported
  let definitions := cols.map fun col => {col with defaultValue := none}
  let ordinary := {c with options:={}, schema:=some target, columns:=definitions, constraints:=keys}
  let newNames := indexes ++ props.sequences.map (fun x => (target,x.name))
  unless newNames.Nodup && !newNames.contains targetId do throw .unsupported
  let ns := {s with relations := s.relations ++ newNames}
  let (ts,next) ← (SchemaCreate.applyCreate tables ns ordinary (if temp then some target else none) keyNames).mapError Error.ordinary
  let some newTable := ts.find? (fun t => t.schema == some target && t.name == c.name) | throw .unsupported
  for (members,detail) in detailedKeys do
    let some (label,_) := newTable.namedKeys.find? (·.2 == members) | throw .unsupported
    unless !props.constraints.any (·.name == label) do throw .unsupported
    props := {props with constraints := props.constraints ++ [{detail with name := label}]}
  for (n,r) in foreign do
    unless o.partitionBy.isNone && collations.isEmpty && props.partition.isNone do throw .unsupported
    let fk ← selfReference targetId newTable props n r
    props := {props with constraints := props.constraints ++ [fk]}
  let persist := match o.persistence with | .permanent => "p" | .temporary => "t" | .unlogged => "u"
  let action := o.onCommit.bind (fun a => match a with | .deleteRows => some "delete" | .drop => some "drop" | .preserveRows => none)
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
  let partitionTrees := if props.partition.any (fun (_,keys) => keys.length == 1 &&
    keys.all (fun k => k.attnum > 0 && k.operatorClass == "int4_ops")) && props.attributes.isEmpty &&
    props.constraints.isEmpty && props.sequences.isEmpty && props.options.isEmpty then st.partitionTrees ++ [targetId] else st.partitionTrees
  let entry : Stored := ⟨targetId,persist,action,ofType,partitionParent.toList ++ parents,props⟩
  return ⟨withDefaults,next,{st with builtinNamespace,simpleParents,partitionTrees,stored := st.stored ++ [entry]}⟩


/-- A recognized semantic failure is indexed by the source AST and both input
inventories. Missing support never discharges this judgment. -/
def rejectionState : Error → Option String
  | .namespace => some "3F000" | .permission | .ordinary .privilege => some "42501"
  | .missingType | .missingMethod | .missingSpace => some "42704"
  | .constraintAction code => some code
  | .missingParent => some "42P01" | .badStrategy | .storageOption => some "22023"
  | .partitionDefault => some "42601" | .partitionType => some "42804"
  | .partitionOverlap => some "42P17"
  | .partitionSubquery => some "0A000" | .generatedWindow => some "42P20"
  | .badCommit => some "42P16" | .ordinary .duplicate => some "42P07"
  | _ => none

structure Refuted (p : Profile) (tables : Catalog) (ps : SelectContract.ParameterEnv)
    (s : TableNamespace.State) (st : State) (c : CreateTable) (sqlstate : String) : Prop where
  input : ps = [] ∧ st.coherent s tables ∧ TableNamespace.wellFormed s ∧ TableNamespace.compatible s tables
  environment : WellFormedEnvironment tables ps ∧ CollationEnvironment p tables
  reason : ∃ e, apply tables s st c = .error e ∧ rejectionState e = some sqlstate

structure Certificate (p : Profile) (tables : Catalog) (ps : SelectContract.ParameterEnv)
    (s : TableNamespace.State) (st : State) (c : CreateTable) where
  result : Result
  input : ps = [] ∧ st.coherent s tables ∧ TableNamespace.wellFormed s ∧ TableNamespace.compatible s tables
  environment : WellFormedEnvironment tables ps ∧ CollationEnvironment p tables
  transition : apply tables s st c = .ok result
  coherentOutput : result.storage.coherent result.namespaceState result.tables = true
  output : TableNamespace.wellFormed result.namespaceState ∧ TableNamespace.compatible result.namespaceState result.tables ∧
    WellFormedEnvironment result.tables ps ∧ CollationEnvironment p result.tables
end SQLean.DDLContract.TableStorage
