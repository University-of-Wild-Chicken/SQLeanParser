import SQLean.ConversionContract.Spec
namespace SQLean.SecurityLabelContract
open Advanced

def profileName := "sqlean-pg16-security-label-v0.1"

def catalogOf : LabelNamedKind → String
  | .table => "pg_class"
  | .sequence => "pg_class"
  | .view => "pg_class"
  | .materializedView => "pg_class"
  | .index => "pg_class"
  | .foreignTable => "pg_class"
  | .column => "pg_class"
  | .collation => "pg_collation"
  | .conversion => "pg_conversion"
  | .statistics => "pg_statistic_ext"
  | .tsParser => "pg_ts_parser"
  | .tsDictionary => "pg_ts_dict"
  | .tsTemplate => "pg_ts_template"
  | .tsConfig => "pg_ts_config"
  | .database => "pg_database"
  | .role => "pg_authid"
  | .subscription => "pg_subscription"
  | .tablespace => "pg_tablespace"
  | .accessMethod => "pg_am"
  | .eventTrigger => "pg_event_trigger"
  | .extension => "pg_extension"
  | .fdw => "pg_foreign_data_wrapper"
  | .language => "pg_language"
  | .publication => "pg_publication"
  | .schema => "pg_namespace"
  | .server => "pg_foreign_server"

structure Address where
  catalog : String
  oid : Nat
  subId : Int
  deriving Repr, BEq, DecidableEq, Inhabited

structure Object where
  catalog : String
  oid : Nat
  schema : Option Name
  name : Name
  /-- relkind, typtype or prokind when the object belongs to one of those catalogs. -/
  kind : String
  owned : Bool
  args : List Nat
  arrayOid : Option Nat
  columns : List (Name × Int)
  deriving Repr, BEq, Inhabited

structure Entry where
  address : Address
  provider : Name
  label : String
  deriving Repr, BEq, Inhabited

structure State where
  database : Name
  superuser : Bool
  searchPath : List Name
  usableSchemas : List Name
  providers : List Name
  /-- Whether the loaded dummy provider uses the pinned PostgreSQL test implementation. -/
  stockDummy : Bool
  objects : List Object
  labels : List Entry
  deriving Repr, BEq, Inhabited

def legal (s : State) := !s.database.isEmpty && s.providers.Nodup && (!s.stockDummy || s.providers.contains "dummy") &&
  s.searchPath.Nodup && s.searchPath.all s.usableSchemas.contains &&
  (s.objects.map fun o => (o.catalog,o.oid)).Nodup &&
  (s.objects.map fun o => (o.catalog,o.schema,o.name,o.args)).Nodup &&
  s.objects.all (fun o => o.oid > 0 && o.oid < 4294967296 && (o.columns.map Prod.fst).Nodup &&
    (o.columns.map Prod.snd).Nodup && o.columns.all (fun (_,i) => i != 0)) &&
  (s.labels.map fun l => (l.address,l.provider)).Nodup

inductive Error where | provider | kind | privilege | invalidName | sql (code : String) | outside deriving Repr

def supported : LabelNamedKind → Bool
  | .table | .sequence | .view | .materializedView | .foreignTable | .column | .database | .role | .subscription
  | .tablespace | .eventTrigger | .language | .publication | .schema => true
  | _ => false

def provider (s : State) (n : Option Name) : Except Error Name := do
  if let some p := n then
    if s.providers.contains p then return p else throw .provider
  let [p] := s.providers | throw .provider
  return p

def paths (s : State) (ns : Option Name) := (ns.map List.singleton).getD s.searchPath

def find (s : State) (catalog : String) (ns : Option Name) (n : Name) : Option Object := do
  guard (ns.all s.usableSchemas.contains)
  (paths s ns).findSome? fun schema => s.objects.find? fun o =>
    o.catalog == catalog && o.schema == some schema && o.name == n

def bindType (s : State) (t : DataType) : Option Object := do
  guard t.modifiers.isEmpty
  let (ns,n) ← ConversionContract.typeName t.name.scalarBase
  let o ← find s "pg_type" ns n
  if t.name.isArray then
    let oid ← o.arrayOid
    s.objects.find? fun a => a.catalog == "pg_type" && a.oid == oid
  else return o

def correctRelation (o : Object) : LabelNamedKind → Bool
  | .table => ["r","p"].contains o.kind | .foreignTable => o.kind == "f" | .view => o.kind == "v"
  | .materializedView => o.kind == "m" | .sequence => o.kind == "S" | .column => ["r","p","f","m","v","c"].contains o.kind
  | _ => false

private def namedObject (s : State) (kind : LabelNamedKind) (path : List Name) : Except Error (Object × Int) := do
  let cl := catalogOf kind
  if cl != "pg_class" then
    let [n] := path | throw .outside
    let some o := s.objects.find? (fun o => o.catalog == cl && o.schema.isNone && o.name == n) | throw .outside
    return (o,0)
  let ids := if kind == .column then path.dropLast else path
  let (ns,n) ← match ids with
    | [n] => pure (none,n)
    | [ns,n] => pure (some ns,n)
    | [db,ns,n] => if db == s.database then pure (some ns,n) else throw .outside
    | _ => throw .outside
  let some o := find s cl ns n | throw .outside
  unless correctRelation o kind do throw .kind
  if kind == .column then
    let some (_,i) := o.columns.find? (fun x => some x.1 == path.getLast?) | throw .outside
    return (o,i)
  return (o,0)

def named (s : State) (kind : LabelNamedKind) (path : List Name) : Except Error (Object × Int) :=
  if supported kind then
    if kind == .column && path.length < 2 then .error (.sql "42601")
    else namedObject s kind path
  else .error .kind

private def labelRoutine (s : State) (k : LabelRoutineKind) (schema : Option Name) (name : Name)
    (args : Option (List Nat)) : Except Error (Object × Int) := do
    let matching := fun (ns : Name) => s.objects.filter (fun x => x.catalog == "pg_proc" && x.name == name &&
      x.schema == some ns && args.all (· == x.args))
    let path := paths s schema
    let candidates := if args.isSome then ((path.map matching).find? (!·.isEmpty)).getD [] else path.flatMap matching
    let [o] := candidates | throw .outside
    let ok := match k with | .procedure => o.kind == "p" | .aggregate => o.kind == "a"
                           | .function => ["f","w","a"].contains o.kind | .routine => true
    unless ok do throw .outside
    return (o,0)

/-- Array syntax selects a type's array OID. A domain over an array
can be named directly, but it is not that array type. A scalar integer
keyword still requires lookup, since the pg_catalog name can be rebound. -/
private def writtenArray : RoutineTargetType → Bool
  | .named ref | .modified ref .. => ref.lookupType.name.isArray
  | _ => false

/-- These obstructions do not depend on which provider is loaded.
Provider selection can still determine the first SQLSTATE. -/
inductive Obstruction where
  | objectKind | columnPath | arrayDomain | oid (sqlstate : String)
  deriving Repr

def obstruction : LabelTarget → Option Obstruction
  | .named k ids =>
    if !supported k then some .objectKind
    else if k == .column && ids.length < 2 then some .columnPath else none
  | .writtenLargeObject raw =>
    match largeObjectOidValue raw with
    | .error code => some (.oid code)
    | .ok _ => none
  | .typeName domain t => if domain && t.name.isArray then some .arrayDomain else none
  | .writtenType domain t => if domain && writtenArray t then some .arrayDomain else none
  | _ => none

def target (s : State) : LabelTarget → Except Error (Object × Int)
  | .named k ids => named s k ids
  | .writtenType d t => do
    let o ← (ConversionContract.addressType s.database (bindType s) (fun o => (o.schema,o.name,o.kind)) t).mapError
      (fun | .outside => .outside | .sql code => .sql code)
    if d && (o.kind != "d" || writtenArray t) then throw .kind
    return (o,0)
  | .writtenLargeObject token => do
    let oid ← (largeObjectOidValue token).mapError Error.sql
    let some o := s.objects.find? (fun x => x.catalog == "pg_largeobject" && x.oid == oid) | throw .outside
    return (o,0)
  | .typeName d t => do
    let some o := bindType s t | throw .outside
    if d && (o.kind != "d" || t.name.isArray) then throw .kind
    return (o,0)
  | .largeObject oid => do
    let some o := s.objects.find? (fun x => x.catalog == "pg_largeobject" && x.oid == oid) | throw .outside
    return (o,0)
  | .routine k id => do
    unless id.schema.all s.usableSchemas.contains do throw .outside
    let args ← match id.arguments with
      | none => pure none
      | some ast => match ast.mapM (bindType s) with
        | none => throw .outside | some os => pure (some (os.map (·.oid)))
    labelRoutine s k id.schema id.name args
  | .writtenRoutine k path ds os => do
    let (schema,name) ← match path with
      | [n] => pure (none,n)
      | [ns,n] => pure (some ns,n)
      | [db,ns,n] => if db == s.database then pure (some ns,n) else throw (.sql "0A000")
      | _ => throw .outside
    unless os.isNone && schema.all s.usableSchemas.contains do throw .outside
    let args ← ds.mapM fun ts => (ts.filter (·.mode != .output)).mapM fun a => do
      let o ← (ConversionContract.addressType s.database (bindType s) (fun o => (o.schema,o.name,o.kind)) a.type).mapError
        (fun | .outside => .outside | .sql code => .sql code)
      return o.oid
    labelRoutine s k schema name args

def applyLabel (s : State) (cmd : SecurityLabel) : Except Error (Address × List Entry) := do
  let p ← provider s cmd.provider
  let (o,i) ← target s cmd.target
  unless s.superuser || o.owned do throw .privilege
  unless p == "dummy" && s.stockDummy do throw .outside
  if let some v := cmd.label then
    if ["secret","top secret"].contains v then
      unless s.superuser do throw .privilege
    else unless ["classified","unclassified"].contains v do throw .invalidName
  let addr := Address.mk o.catalog o.oid i
  let others := s.labels.filter fun x => x.address != addr || x.provider != p
  return (addr,others ++ cmd.label.toList.map (Entry.mk addr p))

structure Certificate (state : Option State) (c : SecurityLabel) where
  inventory : State
  address : Address
  after : List Entry
  supplied : state = some inventory
  input : legal inventory = true
  written : applyLabel inventory c = .ok (address,after)
  output : legal {inventory with labels := after} = true

private theorem target_possible {s : State} {t : LabelTarget} {result : Object × Int}
    (h : target s t = .ok result) : obstruction t = none := by
  cases t with
  | named k ids =>
    rw [target, named] at h
    split at h
    next yes =>
      split at h
      · contradiction
      next no => simp [obstruction, yes, no]
    · contradiction
  | writtenLargeObject raw =>
    simp only [target, Bind.bind, Except.bind, Except.mapError] at h
    cases e : largeObjectOidValue raw with
    | ok => simp [obstruction, e]
    | error => simp [e] at h
  | typeName domain t =>
    simp only [target, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · split at h
      · contradiction
      next valid => simp [obstruction]; grind
    · contradiction
  | writtenType domain t =>
    simp only [target, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · contradiction
    split at h
    · contradiction
    next valid => simp [obstruction]; grind
  | _ => rfl

theorem no_certificate_of_obstruction {c : SecurityLabel} {reason : Obstruction}
    (excluded : obstruction c.target = some reason) (state : Option State) :
    ¬ Nonempty (Certificate state c) := by
  rintro ⟨cert⟩
  have ok := cert.written
  simp only [applyLabel, Bind.bind, Except.bind] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  next bound =>
    have possible := target_possible bound
    rw [excluded] at possible
    contradiction

/-- No provider can assign a label to a missing relation or one of its columns. -/
theorem missingRelation {s : State} {cmd : SecurityLabel} {kind : LabelNamedKind}
    {ids : List Name} {ns : Option Name} {n : Name}
    (targeted : cmd.target = .named kind ids) (cls : catalogOf kind = "pg_class")
    (parent : (if kind == .column then ids.dropLast else ids) = ns.toList ++ [n])
    (miss : find s "pg_class" ns n = none) : ¬ Nonempty (Certificate (some s) cmd) := by
  rintro ⟨cert⟩
  have ok := cert.written
  rw [← Option.some.inj cert.supplied] at ok
  simp only [applyLabel,Bind.bind,Except.bind] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  next bound =>
    rw [targeted,target,named] at bound
    split at bound
    · split at bound
      · contradiction
      cases ns <;> simp [namedObject,cls,parent,miss,Bind.bind,Except.bind,pure,Except.pure] at bound
    · contradiction

end SQLean.SecurityLabelContract
