import SQLean.InitialCatalog.Collations
import SQLean.InitialCatalog.Operators
import SQLean.DDLContract.TableStorageSpec

/-! First declaration errors for ordinary tables. The bootstrap and supplied
catalog judgments share structural checks. Their lookup evidence is separate.
In particular, a locale missing from the bootstrap host says nothing about
an explicit user catalog. -/
namespace SQLean.InitialCatalog.CreateTable
open Advanced

/-- Project only the stock deterministic UTF8 collations referenced by this
declaration. Their schema and SQL spelling identify a unique eligible object
in the pinned installation. Missing names remain absent from this snapshot. -/
def declaredCollations (c : Advanced.CreateTable) : CollationEnv :=
  let names := c.options.declarations.flatMap fun
    | .column _ rs => rs.filterMap fun r => match r.clause with
      | .collate [n] | .collate ["pg_catalog",n] => some n
      | _ => none
    | _ => []
  let extra := names.eraseDups.filter fun n =>
    !["C","POSIX","default"].contains n && collationNames.contains n
  { CollationEnv.builtin with entries := CollationEnv.builtin.entries ++ extra.map fun n =>
      ⟨.custom ("pg_catalog." ++ n), "pg_catalog", n, some "UTF8", true, true⟩ }

/-- With allow_system_table_mods disabled, PostgreSQL protects the system
namespace, catalog heaps and the triggers installed by REFERENCES. Keep
creation guardrails narrow to exclude errors earlier in parse analysis. -/
private def protectedCatalog (ns : TableNamespace.State) (heaps : List Name) : Advanced.Statement → Bool
  | .alterTable n [.setNotNull _] | .alterTable n [.dropNotNull _] =>
    heaps.contains n
  | .relationSettings ⟨.table,_,target,[.statistics (.named _) _]⟩ =>
    target.database.isNone && target.schema.all (· == "pg_catalog") && heaps.contains target.name
  | .relationAlteration ⟨.table,.relation _ _ ⟨path,[]⟩
      [.constraint (.key _ _ none (.usingIndex _) [] [] [] none)]⟩ =>
    match path with
    | [n] | ["pg_catalog",n] => heaps.contains n
    | _ => false
  | .createIndex c =>
    c.schema.all (· == "pg_catalog") && heaps.contains c.table && !c.concurrently && !c.ifNotExists &&
    c.method.isNone && c.includes.isEmpty && c.nullsNotDistinct.isNone &&
    c.keys.length == 1 && c.keys.all (fun k => k.collation.isNone && k.opclass.isNone)
  | .createTrigger t =>
    t.relation.database.isNone && t.relation.schema.all (· == "pg_catalog") && heaps.contains t.relation.name &&
    !t.replace && !t.constraint && t.timing == .before && t.events == [.insert] && !t.rowLevel &&
    t.transitions.isEmpty && t.attributes.isEmpty && t.fromRelation.isNone && t.condition.isNone &&
    t.function.database.isNone && t.arguments.isEmpty
  | .rule r =>
    r.relation.database.isNone && r.relation.schema.all (· == "pg_catalog") && heaps.contains r.relation.name &&
    !r.replace && r.event == .insert && r.predicate.isNone && r.instead && r.actions.isEmpty
  | .createTable c => DDLContract.TableStorage.protectedCreate ns heaps c
  | _ => false

def protectedCatalog? (ns : TableNamespace.State) (heaps : List Name) (stmt : Advanced.Statement) :
    Option (PLift (protectedCatalog ns heaps stmt = true)) :=
  if h : protectedCatalog ns heaps stmt = true then some ⟨h⟩ else none

inductive Error where
  | lookup (problem : QueryLookup.Error)
  | collation (name : Name) (existsInCatalog : Bool)
  | pseudoType | partitionType | partitionKey | partitionClass | undefinedColumn
  | generationArithmetic (code : String)
  | generationSyntax | identityType | generatedReference | volatileGeneration
  | feature | aggregate | compression | placement | storageOption | partitionOption | partitionWindow
  | literalInput (code : String) | assignment | coercion | booleanContext | checkBoolean
  | duplicateKey | multiplePrimary | exclusionClass | noDefaultClass
  deriving Repr, BEq

def Error.code : Error → String
  | .lookup e => e.code
  | .collation _ false | .partitionClass => "42704"
  | .collation _ true => "42804"
  | .pseudoType | .partitionType | .placement => "42P16"
  | .partitionKey | .generatedReference | .volatileGeneration => "42P17"
  | .undefinedColumn => "42703"
  | .generationSyntax => "42601"
  | .identityType | .compression | .storageOption => "22023"
  | .partitionOption => "42809"
  | .partitionWindow => "42P20"
  | .feature => "0A000"
  | .aggregate => "42803"
  | .generationArithmetic code | .literalInput code => code
  | .assignment | .booleanContext | .checkBoolean => "42804"
  | .coercion => "42846"
  | .duplicateKey => "42701"
  | .multiplePrimary => "42P16"
  | .exclusionClass | .noDefaultClass => "42704"

def Error.detail : Error → String
  | .lookup e => e.detail
  | .collation n false => s!"No visible collation '{n}' for the database encoding"
  | .collation _ true => "The column type does not support collations"
  | .pseudoType => "A stored table column cannot have this pseudo-type"
  | .partitionType => "A partition key has an invalid type"
  | .partitionKey => "Invalid partition key for this definition"
  | .partitionClass => "No matching partition operator class"
  | .undefinedColumn => "Column does not exist in the table being defined"
  | .generationSyntax => "Conflicting column generation clauses"
  | .identityType => "Identity columns require an integer type"
  | .generationArithmetic _ => "Constant integer arithmetic in a generation expression fails during planning"
  | .generatedReference => "A generation expression references a generated column"
  | .volatileGeneration => "Generation expression is not immutable"
  | .feature => "Unsupported PostgreSQL column or table feature"
  | .aggregate => "Aggregate functions are forbidden in this expression"
  | .compression => "Unknown compression method"
  | .storageOption => "Invalid or repeated heap storage parameter"
  | .partitionOption => "A partition root cannot have heap storage parameters"
  | .partitionWindow => "Window functions are forbidden in partition keys"
  | .literalInput _ => "Invalid literal input for the requested column type"
  | .assignment => "The default expression cannot be assigned to the column"
  | .booleanContext => "The argument of NOT must have Boolean type"
  | .checkBoolean => "The CHECK expression requires a Boolean argument"
  | .coercion => "There is no explicit cast between the requested types"
  | .duplicateKey => "Column appears twice in the primary key"
  | .multiplePrimary => "A table cannot have multiple primary keys"
  | .noDefaultClass => "No default operator class for this partition key type and method"
  | .exclusionClass => "No default operator class for this exclusion key"
  | .placement => "Temporary table and destination schema disagree"

def collationConditions :=
  ["UTF8 database with the same encoding-compatible pg_catalog collation names as the pinned PostgreSQL 16.15 ICU and libc inventory for the referenced collations."]

def Error.conditions : Error → List String
  | .collation .. => collationConditions
  | _ => []

private def ordinaryType (c : Column) : Bool :=
  decide (SelectContract.DataTypeWellFormed c.type) &&
  match c.type.name with
  | .int | .smallInt | .bigInt | .text | .char | .varchar | .bool | .real
  | .doublePrecision | .date | .array .text => true
  | _ => false

private def plainKey (cols : List Column) (k : WrittenPartitionKey) : Bool :=
  k.collation.all (fun path => path == ["C"] || path == ["default"]) && k.opclass.isNone && match k.term with
    | .column n => cols.any (·.name == n)
    | _ => false

private def noExpressionKey (c : Advanced.CreateTable) : Bool :=
  c.options.partitionBy.all fun (method,ks) =>
    (method.toLower != "list" || ks.length == 1) && ks.length ≤ 32 &&
    ks.all (plainKey c.columns)

/-- PostgreSQL resolves column collations while constructing the tuple descriptor,
before deferred foreign keys and index creation. Only plain keys and column-level
references without earlier expression lookups may be crossed here. -/
private def collationFailure (c : Advanced.CreateTable) (rules : List (Column × List TableRule))
    (known : List Name → Name → Option Bool) :
    Option Error := do
  guard (noExpressionKey c && c.columns.all fun col => ordinaryType col && col.defaultValue.isNone)
  let mut keys := 0
  for (_,rs) in rules do
    guard ((rs.filter (fun r => r.clause matches .collate _)).length ≤ 1)
    for r in rs do
      guard (r.name.isNone && r.attributes.isEmpty)
      match r.clause with
      | .collate _ | .nullable _ => pure ()
      | .key _ none .column idx => guard (idx == {}); keys := keys + 1
      | .references [] _ [_] _ none => pure ()
      | _ => return ← none
  guard (keys ≤ 1)
  for (col,rs) in rules do
    for r in rs do
      if let .collate path := r.clause then
        let name ← match path with
          | [n] | ["pg_catalog",n] => some n
          | _ => none
        guard (TableNamespace.idOK name)
        if !(← known path name) then return .collation name false
        let t ← SelectContract.concreteType col.type
        unless t.collatable do return .collation name true
  none

private def numericAtom (cols : List Column) : Advanced.Expr → Bool
  | .literal (.int n) => n ≤ 2147483647
  | .column none n none =>
    cols.any (fun c => c.name == n && [.int,.smallInt,.bigInt].contains c.type.name)
  | _ => false

private def expressionFailure (cols : List Column) (e : Advanced.Expr) : Option Error := do
  match e with
  | .aggregate _ arg false =>
    guard (numericAtom cols arg)
    return .aggregate
  | .call names args =>
    guard (args.all (numericAtom cols))
    if (names == ["generate_series"] || names == ["pg_catalog","generate_series"]) &&
        (args.length == 2 || args.length == 3) then return .feature
    return .lookup (← QueryLookup.callFailure names args false)
  | .scalarQuery _ => return .feature
  | _ => none

/-- Defaults and partition expressions are cooked after the table's row
type and its implicit array type exist. Exclude the entire generated array
namespace, including repeated underscores and truncated identifiers. -/
private def absentAfterCreation (table n : Name) : Bool :=
  TableNamespace.idOK n && n != table && !n.startsWith "_" && !catalogNames.contains n

private def defaultFailure (table : Name) (e : Advanced.Expr) : Option Error := do
  -- transformColumnRef rejects the context before attempting name lookup.
  match e with
  | .column .. | .aggregate _ (.column ..) _ => return .feature
  | .call _ [inner@(.call _ args)] =>
    guard (args.all (numericAtom []))
    expressionFailure [] inner
  | .fieldSelect (.cast (.literal (.text _)) ⟨.named none n,[]⟩) _ =>
    guard (absentAfterCreation table n)
    return .lookup (.noType n)
  | _ => expressionFailure [] e

/-- Ordinary partition keys use hash or btree, never a class registered for
another access method. The transform phase for *every* expression precedes
operator class selection, so only pass later keys that are simple columns. -/
private def partitionFailure (c : Advanced.CreateTable) : Option Error := do
  let (method,keys) ← c.options.partitionBy
  let first :: rest := keys | none
  guard (keys.length ≤ 32)
  let byList := method.toLower == "list"
  guard (c.columns.all fun col => ordinaryType col || col.type == ⟨.named none "point",[]⟩ ||
    col.type == ⟨.named none "int4",[]⟩)
  -- transformPartitionSpec handles expressions before ComputePartitionAttrs
  -- resolves a plain key's explicit operator class.
  if let .column _ := first.term then
    if let k :: tail := rest then
      if let .expression (.call path args) := k.term then
        guard (!byList && tail.all (plainKey c.columns) && args.all (numericAtom c.columns))
        return .lookup (← QueryLookup.callFailure path args false)
      if let .expression (.literal (.text _)) := k.term then
        guard (!byList && tail.isEmpty && plainKey c.columns first && k.collation.isNone && k.opclass.isNone)
        return .partitionType
  guard (keys.all (·.collation.isNone))
  if let .expression expr := first.term then
    guard (rest.isEmpty && first.opclass.isNone)
    match expr with
    | .literal (.int n) => guard (n ≤ 2147483647); return .partitionKey
    | .row xs => guard (xs.all (numericAtom c.columns)); return .partitionType
    | .pgScalar (.windowed w) [arg] =>
      guard (w.function == .aggregate .avg false && !w.filtered && w.frame.isNone &&
        numericAtom c.columns arg && w.window.orderBy.isEmpty &&
        w.window.partitionBy.all (fun x => x.qualifier.isNone && x.schema.isNone &&
          c.columns.any (·.name == x.name)))
      return .partitionWindow
    | .binary .add x (.fieldSelect (.cast (.literal (.text _)) ⟨.named none n,[]⟩) _) =>
      guard (numericAtom c.columns x && absentAfterCreation c.name n)
      return .lookup (.noType n)
    | _ => return ← expressionFailure c.columns expr
  guard (keys.all fun k => k.term matches .column _)
  if byList && keys.length > 1 then return .partitionKey
  let .column n := first.term | none
  if !DDLContract.userColumn n then
    guard (TableNamespace.idOK n)
    return .partitionKey
  let some col := c.columns.find? (·.name == n) | return .undefinedColumn
  if let some path := first.opclass then
    let name ← match path with
      | [s] | ["pg_catalog",s] => some s
      | _ => none
    let am := if method.toLower == "hash" then "hash" else "btree"
    guard (TableNamespace.idOK name && !(Operators.classes am).contains name)
    return .partitionClass
  guard (col.type == ⟨.named none "point",[]⟩)
  return .partitionClass

private def generationFailure (c : Advanced.CreateTable) (rs : List (Column × List TableRule)) :
    Option Error := do
  let declared := rs.filter (fun pair => !pair.2.isEmpty)
  if let [(first,[r]),(second,[s])] := declared then
    guard (c.options.partitionBy.isNone && c.columns.all (fun x =>
      x.type.name == .int && x.defaultValue.isNone) && r.attributes.isEmpty && s.attributes.isEmpty)
    let .generated (.binary .mul (.column none n none) (.literal (.int a))) true := r.clause | none
    let .generated (.binary .mul (.column none m none) (.literal (.int b))) true := s.clause | none
    guard (a ≤ 2147483647 && b ≤ 2147483647 && c.columns.any (·.name == n) &&
      n != second.name && m == first.name)
    return .generatedReference
  let [(col,clauses)] := declared | none
  guard (rs.all fun (x,_) => x == col || (ordinaryType x && x.defaultValue.isNone))
  guard (clauses.all fun r => r.name.isNone && r.attributes.isEmpty)
  if let [clause] := clauses then
    match clause.clause with
    | .compression name =>
      guard (c.options.partitionBy.isNone && col.defaultValue.isNone)
      if col.type.name == .int && ["pglz","lz4"].contains name then return .feature
      guard (col.type.name == .text && !["default","pglz","lz4"].contains name)
      return .compression
    | .storage mode =>
      guard (c.options.partitionBy.isNone && col.defaultValue.isNone &&
             col.type.name == .int && ["extended","external","main"].contains mode)
      return .feature
    | _ => pure ()
  guard (clauses.all fun r => r.clause matches .identity _ [] | .generated _ true | .nullable true)
  let identity := (clauses.filter fun r => r.clause matches .identity ..).length
  let generated := clauses.filterMap fun r => match r.clause with
    | .generated e true => some e
    | _ => none
  guard (identity + generated.length > 0)
  let serial := (DDLContract.TableStorage.serialType col.type).isSome
  guard (ordinaryType col || serial)
  if identity > 0 && !serial && ![.int,.smallInt,.bigInt].contains col.type.name then
    guard (identity == 1 && clauses.length == 1 && col.defaultValue.isNone)
    return .identityType
  if identity + generated.length > 1 || col.defaultValue.isSome || serial ||
      (identity > 0 && (col.nullable == some true || clauses.length > 1)) then
    guard (c.options.partitionBy.isNone)
    return .generationSyntax
  let [e] := generated | none
  let columns := c.columns.map Column.name
  if let some (_, [k]) := c.options.partitionBy then
    -- A checked integer expression on another column can be stored. Its
    -- result still cannot serve as a partition key, even indirectly.
    guard (k.collation.isNone && k.opclass.isNone)
    let .binary .mul (.column none n none) (.literal (.int i)) := e | none
    guard (i ≤ 2147483647 && n != col.name && [.int,.bigInt].contains col.type.name &&
      c.columns.any fun x => x.name == n && x.type == col.type)
    match k.expr with
    | .column none name none =>
      guard (name == col.name || (name == c.name && !columns.contains name && k.term matches .expression _))
    | .isNull (.column none name none) _ => guard (name == c.name && !columns.contains name)
    | .binary .mul (.column none name none) (.literal (.int j)) => guard (name == col.name && j ≤ 2147483647)
    | _ => return ← none
    return .partitionKey
  guard (c.options.partitionBy.isNone)
  match e with
  | .binary .mul (.column none n none) (.literal (.int i)) =>
    guard (i ≤ 2147483647 && DDLContract.userColumn n && n != c.name)
    if !columns.contains n then return .undefinedColumn
    guard (n == col.name && [.int,.bigInt].contains col.type.name)
    return .generatedReference
  | .call ["random"] [] =>
    guard (col.type.name == .doublePrecision)
    return .volatileGeneration
  | .call ["num_nulls"] [.column none n none] =>
    guard (n == c.name && !columns.contains n && col.type.name == .int)
    return .generatedReference
  | _ => expressionFailure c.columns e

private def typeFailure (c : Advanced.CreateTable) : Option Error := do
  let [candidate] := c.columns.filter (!ordinaryType ·) | none
  let ⟨.named ns n,[]⟩ := candidate.type | none
  guard (TableNamespace.idOK n && ns.all TableNamespace.idOK &&
    c.columns.all (fun col => col.defaultValue.isNone) && (DDLContract.TableStorage.serialType candidate.type).isNone)
  if let some schema := ns then
    if unknownSchema schema then return .lookup (.noSchema schema)
  guard (ns.all (· == "pg_catalog"))
  if !catalogNames.contains n then return .lookup (.noType n)
  guard (c.options.partitionBy.isNone && ["unknown","anyarray","anyelement","anynonarray",
    "anycompatible","anycompatiblearray","anycompatiblenonarray","anyrange","anymultirange",
    "anycompatiblerange","anycompatiblemultirange","anyenum","void","trigger"].contains n)
  return .pseudoType

private def optionFailure (c : Advanced.CreateTable) : Option Error := do
  let o := c.options
  guard (o == {
    partitionBy := o.partitionBy, accessMethod := o.accessMethod,
    writtenStorage := o.writtenStorage, storage := o.storage } &&
    c.columns.all (fun col => ordinaryType col && col.defaultValue.isNone && !col.primaryKey))
  if o.partitionBy.isSome then
    guard (noExpressionKey c)
    if o.accessMethod.isSome then return .feature
    guard (o.writtenStorage matches [⟨["fillfactor"], some (.number _)⟩])
    return .partitionOption
  guard (o.accessMethod.isNone)
  match o.storage, o.writtenStorage with
  | [("oids",none)], [] | [], [⟨["oids"], some (.keyword "true")⟩] => return .feature
  | [("fillfactor",none)], []
  | [], [⟨["fillfactor"], some (.number _)⟩,⟨["fillfactor"], some (.number _)⟩] => return .storageOption
  | _, _ => none

/-- The caller checks destination availability and confirms every negative
lookup against its own inventory. No rule passes inheritance, LIKE, prior
defaults or an unmodeled declaration. -/
private def declarationFailure (c : Advanced.CreateTable)
    (known : List Name → Name → Option Bool) : Option Error := do
  let o := c.options
  guard ((DDLContract.actionError (.createTable c)).isNone && TableNamespace.idOK c.name &&
    c.constraints.isEmpty)
  guard (c.columns.length ≤ 32 && (c.columns.map Column.name).Nodup &&
    c.columns.all (fun x => DDLContract.userColumn x.name && !x.unique &&
      !(x.primaryKey && x.nullable == some true)) &&
    (c.columns.filter (·.primaryKey)).length ≤ 1)
  if let some issue := optionFailure c then return issue
  guard (o == { persistence := o.persistence, declarations := o.declarations, partitionBy := o.partitionBy })
  if c.schema.isSome && o.persistence == .temporary then return .placement
  if !o.declarations.isEmpty then
    let rules ← o.declarations.mapM fun
      | .column col rs => some (col,rs)
      | _ => none
    guard (rules.map Prod.fst == c.columns)
    if let some failure := collationFailure c rules known <|> generationFailure c rules then
      return failure
    let code ← DDLContract.TableStorage.generatedFailure c
    return if code == "42P17" then .generatedReference else .generationArithmetic code
  if let some issue := typeFailure c then return issue
  if let some e := c.columns.findSome? Column.defaultValue then
    if let .cast (.literal (.text raw)) ⟨.jsonb,[]⟩ := e then
      guard (o == {} && c.columns.length == 1 && c.columns.all (·.type == ⟨.jsonb,[]⟩))
      let .refused code := DDLContract.TableStorage.jsonbDefault raw | none
      return .literalInput code
    guard (o.partitionBy.isNone && c.columns.all ordinaryType)
    return ← defaultFailure c.name e
  if o.partitionBy.isSome then return ← partitionFailure c
  none

/-- The initial catalog fixes these type identities. Supplied snapshots
must further establish visibility, routine and coercion facts below. -/
private def stockInput (ty : DataType) : Bool :=
  match ty.name with
  | .named ns n => ns.all (· == "pg_catalog") && ty.modifiers.isEmpty &&
      ["int4range", "money", "bool"].contains n
  | .int | .smallInt | .bigInt | .date | .timestamp | .bit | .text | .bool | .array .int =>
    decide (SelectContract.DataTypeWellFormed ty)
  | _ => false

private def inputFailure (ty : DataType) (raw : String) : Option Error := do
  guard (raw.utf8ByteSize ≤ 64)
  match ty.name with
  | .int | .smallInt | .bigInt =>
    -- An unmistakable syntax error or a pure decimal overflow. Mixed
    -- trailing junk and overflow can depend on intN input scan order.
    guard (raw.toList.head?.any Char.isAlpha || raw.toList.all Char.isDigit)
  | .bit => pure ()
  | .date | .timestamp =>
    -- An ISO calendar date is unambiguous even when DateStyle varies.
    let [y,m,d] := raw.splitOn "-" | none
    guard (y.length == 4 && m.length == 2 && d.length == 2 &&
      [y,m,d].all (fun s => s.toList.all Char.isDigit))
  | _ => return ← none
  let ty ← SelectContract.concreteType ty
  let .refused code := SelectContract.LiteralInput.classify ty raw | none
  return .literalInput code

private def hasColumn (c : Advanced.CreateTable) (n : Name) (t : Advanced.TypeName) : Bool :=
  c.columns.any (fun x => x.name == n && x.type.name == t)

/-- Limit routine failures to signatures with no implicit coercion in
pg_cast and no bootstrap overload. In particular, an int8 substr length
cannot narrow to int4 implicitly. -/
private def badApplication (c : Advanced.CreateTable) : Advanced.Expr → Option Error
  | .call [f] [.column none a none] => do
    guard (["length","char_length","lower","cardinality"].contains f && f != c.name && hasColumn c a .int)
    return .lookup (.noRoutine f)
  | .call ["public", f] [.column none a none] => do
    -- An explicitly qualified lookup does not fall back to pg_catalog.
    guard (["length","char_length"].contains f && f != c.name && hasColumn c a .text)
    return .lookup (.noRoutine ("public." ++ f))
  | .call ["substr"] [.column none a none,.literal (.int start),.literal (.int len)] => do
    guard (hasColumn c a .text && start ≤ 2147483647 && 2147483647 < len && len ≤ 9223372036854775807)
    return .lookup (.noRoutine "substr")
  | .unary .not (.column none a none) => do
    guard (hasColumn c a .int)
    return .booleanContext
  | _ => none

/-- record_in parses each field using the newly installed composite
descriptor before resolving a projection. Restrict to a single ordinary
int4 field without quoting, escaping, NULL or delimiter ambiguity. -/
private def selfRecordFailure (c : Advanced.CreateTable) (raw n field : Name) : Option Error := do
  guard (n == c.name && c.columns.all (·.type == ⟨.int,[]⟩) && raw.length ≤ 48)
  let cell := ((raw.dropPrefix "(").toString.dropSuffix ")").toString
  guard (raw == "(" ++ cell ++ ")" && !cell.isEmpty &&
    cell.toList.all (fun ch => ch.isAlpha || ch.isDigit))
  if let some issue := inputFailure ⟨.int,[]⟩ cell then return issue
  let k ← cell.toNat?
  guard (k ≤ 2147483647 && cell == toString k)
  if c.columns.length > 1 then return .literalInput "22P02"
  guard (TableNamespace.idOK field && !c.columns.any (·.name == field) &&
    field != c.name && !catalogNames.contains field && !routineNames.contains field)
  return .undefinedColumn

private def checkFailure (c : Advanced.CreateTable) : Advanced.Expr → Option Error
  | .column none n none | .unary .not (.column none n none)
  | .pgScalar (.booleanTest ..) [.column none n none] => do
    if hasColumn c n .int || hasColumn c n .text then return .checkBoolean
    guard (DDLContract.userColumn n && n != c.name && !c.columns.any (·.name == n))
    return .undefinedColumn
  | .binary .lt (.column none a none) (.cast (.literal (.text raw)) ty) => do
    guard (hasColumn c a .date && ty == ⟨.date,[]⟩)
    inputFailure ty raw
  | .isNull (.cast (.column none a none) ⟨.named none n,[]⟩) _ => do
    -- The row type is now visible. A scalar int4 has no coercion to it.
    if n == c.name && hasColumn c a .int then return .coercion
    guard (c.columns.any (·.name == a) && absentAfterCreation c.name n)
    return .lookup (.noType n)
  | .binary _ lhs (.literal (.int _)) | .binary _ lhs (.call ["cardinality"] [.column ..]) =>
    badApplication c lhs
  | e => badApplication c e

private def generatedCastFailure (c : Advanced.CreateTable) : Advanced.Expr → Option Error
  | .binary .eq (.column none "tableoid" none) (.cast (.literal (.text raw)) ⟨.named none "regclass",[]⟩) => do
    -- No OIDs or quoted identifiers. The freshly created relation is
    -- visible here and must not be reported as absent.
    let n := raw.toLower
    guard (TableNamespace.idOK n && n.toList.head?.any Char.isAlpha &&
      n.toList.all (fun x => x.isAlphanum || x == '_') && n != c.name && !relationNames.contains n)
    return .lookup (.noRelation n)
  | .binary .add (.cast (.column none a none) ⟨.int,[]⟩) (.literal (.int _)) => do
    guard (hasColumn c a .date)
    return .coercion
  | _ => none

/-- No unmodeled preceding declarations. Check included key names before
checking the default GiST operator class, as in transformIndexConstraint. -/
private def tableRuleFailure (c : Advanced.CreateTable) : TableClause → Option Error
  | .check e => checkFailure c e
  | .exclude (some "gist") [(⟨.column a,none,none,[],none,none⟩,⟨[],"&&",false⟩)] none ⟨inc,[],none⟩ => do
    guard (c.columns.any (·.name == a) && inc.length ≤ 1 && inc.all DDLContract.userColumn)
    if inc.any (fun n => !c.columns.any (·.name == n)) then return .undefinedColumn
    guard (inc.isEmpty && hasColumn c a .int)
    return .exclusionClass
  | _ => none

private def rulesFailure (c : Advanced.CreateTable) : Option Error := do
  let mut rs := []
  let mut cols := []
  for element in c.options.declarations do
    match element with
    | .column col [] => cols := col :: cols
    | .column col [⟨none,clause,[]⟩] =>
      cols := col :: cols
      rs := (some col,clause) :: rs
    | .rule ⟨none,clause,[]⟩ => rs := (none,clause) :: rs
    | _ => return ← none
  guard (cols.reverse == c.columns)
  match rs.reverse with
  | [(none,f)] => tableRuleFailure c f
  | [(some _,.check e)] => checkFailure c e
  | [(some _,.generated e true)] => generatedCastFailure c e
  | [(none,.check (.column none a none)),(none,.check .setToDefault)] =>
    guard (DDLContract.userColumn a && a != c.name && !c.columns.any (·.name == a))
    return .undefinedColumn
  | [(some _,.generated (.nullIf (.column none ref none) (.literal (.int x))) true),
     (some other,.generated (.binary .add (.column none base none) (.literal (.int y))) true)] =>
    guard (c.columns.all (·.type.name == .int) && ref == other.name && hasColumn c base .int &&
      x ≤ 2147483647 && y ≤ 2147483647)
    return .generatedReference
  | _ => none

private def freshFailure (c : Advanced.CreateTable) : Option Error := do
  let o := c.options
  guard ((DDLContract.actionError (.createTable c)).isNone &&
    o == { declarations := o.declarations, partitionBy := o.partitionBy } &&
    TableNamespace.idOK c.name && TableNamespace.idOK ("_" ++ c.name) &&
    !catalogNames.contains c.name && !relationNames.contains c.name &&
    c.columns.length ≤ 32 && (c.columns.map Column.name).Nodup &&
    c.columns.all (fun x => DDLContract.userColumn x.name && !x.unique && x.nullable.isNone && stockInput x.type))
  if let [.modifiedColumn col ⟨ty,false,false,[]⟩ [.literal (.text _)] []] := o.declarations then
    let ⟨.named none n,[]⟩ := ty | none
    guard (c.constraints.isEmpty && o.partitionBy.isNone && c.columns.isEmpty &&
      DDLContract.userColumn col.name && col.type == ty && col.defaultValue.isNone &&
      !col.unique && !col.primaryKey && col.nullable.isNone &&
      (DDLContract.TableStorage.serialType ty).isNone && absentAfterCreation c.name n)
    return .lookup (.noType n)
  let keys := c.columns.filter (·.primaryKey)
  if !keys.isEmpty || !c.constraints.isEmpty then
    guard (o == {} && c.columns.all (·.defaultValue.isNone))
    if c.constraints.isEmpty && keys.length > 1 then return .multiplePrimary
    let [.primaryKey names] := c.constraints | none
    guard (keys.isEmpty && names.length ≤ 32 && names.all DDLContract.userColumn)
    let mut seen := []
    for n in names do
      if !c.columns.any (·.name == n) then return .undefinedColumn
      if seen.contains n then return .duplicateKey
      seen := n :: seen
    return ← none
  let defaults := c.columns.filter (·.defaultValue.isSome)
  if !defaults.isEmpty then
    guard (o == {})
    -- Transform defaults in column order. An invalid int4 literal
    -- precedes a later assignment-coercion failure from now().
    if let [first,last] := defaults then
      guard (first.type == ⟨.int,[]⟩ && last.type == ⟨.int,[]⟩ &&
        last.defaultValue == some (.call ["now"] []))
      let some (.literal (.text raw)) := first.defaultValue | none
      return ← inputFailure first.type raw
    let [x] := defaults | none
    match ← x.defaultValue with
    | .fieldSelect (.cast (.literal (.text raw)) ⟨.named none n,[]⟩) field =>
      return ← selfRecordFailure c raw n field
    | .call ["length"] [.literal (.int n)] =>
      guard (n ≤ 2147483647 && c.name != "length")
      return .lookup (.noRoutine "length")
    | .literal (.text raw) => return ← inputFailure x.type raw
    | .call ["now"] [] =>
      guard (x.type.name == .int)
      return .assignment
    | .call [s,f] [.literal (.text _),.literal (.int n)] =>
      guard (unknownSchema s && TableNamespace.idOK s && TableNamespace.idOK f && n ≤ 2147483647)
      return .lookup (.noSchema s)
    | _ => return ← none
  if let some (am,[k]) := o.partitionBy then
    guard (o.declarations.isEmpty && k.collation.isNone && k.opclass.isNone)
    match k.term with
    | .column a =>
      guard (am.toLower == "hash" && hasColumn c a (.named none "money"))
      return .partitionClass
    | .expression e => return ← badApplication c e
  guard (o.partitionBy.isNone && !o.declarations.isEmpty)
  rulesFailure c

/-- LIST and RANGE choose a btree class, HASH a hash class. PostgreSQL
also tests binary-coercible input types. A negative answer therefore
needs both the operator class inventory and the cast inventory. -/
private def noDefaultClass (c : Advanced.CreateTable) : Option Error := do
  let o := c.options
  let (method,[key]) ← o.partitionBy | none
  let .column n := key.term | none
  let [col] := c.columns | none
  guard (o == {persistence:=o.persistence,partitionBy:=o.partitionBy} &&
    (o.persistence != .temporary || c.schema.isNone) && c.constraints.isEmpty &&
    TableNamespace.idOK c.name && TableNamespace.idOK ("_" ++ c.name) &&
    key.collation.isNone && key.opclass.isNone &&
    DDLContract.userColumn n && col.name == n && !col.primaryKey && !col.unique &&
    col.defaultValue.isNone && decide (SelectContract.DataTypeWellFormed col.type))
  let hash := method.toLower == "hash"
  guard (hash || method.toLower == "range" || method.toLower == "list")
  match col.type.name with
  | .json => return .noDefaultClass
  | .bit | .varbit => guard hash; return .noDefaultClass
  | _ => none

private def decideFailure (c : Advanced.CreateTable) : Option Error := do
  guard (c.schema.all (· == "public"))
  (declarationFailure c fun _ name => some (collationNames.contains name)) <|> freshFailure c <|> noDefaultClass c

open DDLContract.TableStorage in
/-- The encoding-specific inventory is complete only when supplied. A
conflicting declared collation environment does not establish absence. -/
private def registeredCollation (s : TableNamespace.State) (st : State)
    (env : CollationEnv) (path : List Name) (name : Name) : Option Bool := do
  let entries ← st.collations
  let ns := if path.length == 1 then none else some "pg_catalog"
  let hit := refId entries s.searchPath ⟨ns,name⟩
  guard (hit == (env.lookup path).map (fun x => (x.schema,x.name)))
  return hit.isSome

open DDLContract.TableStorage in
/-- Reuse declaration order only after establishing a fresh writable target
in the caller's namespace. Type names and additional routines may shadow
a missing bootstrap function via function-style coercions. Unqualified
lookup must therefore exclude both, plus the new row and array types. -/
def registeredFailure (s : TableNamespace.State) (st : State)
    (env : CollationEnv) (c : Advanced.CreateTable) : Option Error := do
  let temp := c.options.persistence == .temporary && c.schema.isNone
  let target ← if temp then st.tempSchema else some (c.schema.getD s.creationSchema)
  guard (st.builtinNamespace && s.searchPath.contains "pg_catalog" &&
    s.createSchemas.contains target && !s.relations.contains (target,c.name) &&
    !s.types.contains (target,c.name) && !s.types.contains (target,"_" ++ c.name) &&
    TableNamespace.idOK ("_" ++ c.name))
  if temp then
    guard (target == "pg_temp" || (target.startsWith "pg_temp_" &&
      (target.drop 8).toString.toNat?.isSome))
    guard (st.tempPrivilege && st.builtinOpclasses == some true && st.builtinCasts == some true)
    return ← noDefaultClass c
  guard (!target.startsWith "pg_" && st.tempSchema != some target)
  if c.options.persistence == .temporary then
    guard (st.tempPrivilege && st.tempSchema.isSome)
  let prior := declarationFailure c (registeredCollation s st env)
  -- Reuse structural and input errors only when the original stock
  -- proof's row reference resolves to this table. Check every lookup
  -- against the caller's inventory below.
  let issue ← prior <|> (do
    guard (refId (s.types ++ [(target,c.name)]) s.searchPath ⟨none,c.name⟩ == some (target,c.name))
    freshFailure c <|> noDefaultClass c)
  let unbound := fun (n : Name) => !n.contains '.' && !n.startsWith "_" && n != c.name &&
    (refId s.types s.searchPath ⟨none,n⟩).isNone
  match issue with
  | .lookup (.noRoutine n) =>
    let extra ← st.additionalRoutines
    guard (unbound n && !extra.contains n && (prior.isSome || st.builtinCasts == some true))
  | .lookup (.noType n) => guard (unbound n)
  | .lookup (.noRelation n) =>
    guard (prior.isNone && n != c.name && (refId s.relations s.searchPath ⟨none,n⟩).isNone &&
      refId s.types s.searchPath ⟨none,"regclass"⟩ == some ("pg_catalog","regclass"))
  | .lookup (.noSchema n) => guard (prior.isNone && !st.schemas.contains n)
  | .lookup _ | .pseudoType => return ← none
  | .undefinedColumn =>
    -- Field notation can resolve to a one-argument function on the new row.
    for col in c.columns do
      if let some (.fieldSelect _ field) := col.defaultValue then
        let extra ← st.additionalRoutines
        guard (unbound field && !extra.contains field)
  | .noDefaultClass | .exclusionClass =>
    guard (st.builtinOpclasses == some true && st.builtinCasts == some true)
  | .assignment | .coercion | .booleanContext | .checkBoolean => guard (st.builtinCasts == some true)
  | .partitionClass =>
    guard (st.builtinOpclasses == some true && (prior.isSome || st.builtinCasts == some true))
  | _ => pure ()
  for col in c.columns do
    if let .named ns n := col.type.name then
      unless (serialType col.type).isSome || issue == .lookup (.noType n) do
        guard (refId s.types s.searchPath ⟨ns,n⟩ == some ("pg_catalog",n))
  return issue

structure Rejection (c : Advanced.CreateTable) where
  error : Error
  rejected : decideFailure c = some error

def refute? (c : Advanced.CreateTable) : Option (Rejection c) :=
  match h : decideFailure c with
  | none => none
  | some issue => some ⟨issue,h⟩

end SQLean.InitialCatalog.CreateTable
