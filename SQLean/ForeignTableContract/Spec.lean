import SQLean.ForeignTableSyntax
import SQLean.ForeignContract.Spec
import SQLean.TypeDefinitionContract.Spec
import SQLean.TableNamespace

namespace SQLean.ForeignTableContract
open Advanced
abbrev FieldType := TypeDefinitionContract.FieldType
abbrev Options := ForeignContract.Options
abbrev Cmd := ForeignTableCommand DataType

def profileName := "sqlean-pg16-foreign-tables-v0.1"

structure Column where
  name : Name
  type : FieldType
  notNull : Bool
  defaultValue : Option Int
  options : Options
  deriving Repr, BEq, DecidableEq, Inhabited

structure Table where
  schema : Name
  name : Name
  owner : Name
  server : Name
  columns : List Column
  options : Options
  deriving Repr, BEq, DecidableEq, Inhabited

structure RemoteColumn where
  name : Name
  type : FieldType
  notNull : Bool
  defaultSQL : Option String
  generated : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure RemoteTable where
  name : Name
  partition : Bool
  columns : List RemoteColumn
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Remote relation/attribute catalog as seen through this effective PG16 mapping,
ordered by remote name and physical attribute number as in postgres_fdw. -/
structure RemoteSchema where
  server : Name
  mappingRole : Option Name
  schema : Name
  present : Bool
  tables : List RemoteTable
  deriving Repr, BEq, DecidableEq, Inhabited

abbrev RelationName := Name × Name

/-- The simple parent fragment observes a permanent heap or partitioned table,
with no inherited parents, generated or identity columns, check/default
expressions, indexes, triggers, row policies, or nondefault column storage. -/
structure Parent where
  id : RelationName
  owned : Bool
  simple : Bool
  columns : List Column
  method : Option Name
  key : Option Name
  hasChildren : Bool
  hasSubclass : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure Inheritance where
  child : RelationName
  parent : RelationName
  partitionBound : Option String
  dependency : String
  localColumns : List Name
  deriving Repr, BEq, DecidableEq, Inhabited

structure Hierarchy where
  parents : List Parent
  links : List Inheritance
  deriving Repr, BEq, DecidableEq, Inhabited

structure State where
  names : TableNamespace.State
  builtinUsage : List Name
  postgresWrapper : Name
  extensionSchema : Name
  tables : List Table
  remotes : List RemoteSchema
  hierarchy? : Option Hierarchy := none
  deriving Repr, BEq, Inhabited

def legal (fdw : ForeignContract.State) (s : State) := TableNamespace.wellFormed s.names &&
  s.names.searchPath.head? == some "pg_catalog" &&
  s.hierarchy?.all (fun h => (h.parents.map (·.id)).Nodup && h.parents.all (fun p =>
    s.names.relations.contains p.id && (p.columns.map (·.name)).Nodup &&
    p.method.isSome == p.key.isSome && p.method.all (["r","l","h"].contains ·) &&
    p.key.all (fun k => p.columns.any (·.name == k)) && (!p.hasChildren || p.hasSubclass)) &&
    (h.links.map (·.child)).Nodup && h.links.all (fun link =>
      s.tables.any (fun t => (t.schema,t.name) == link.child && link.localColumns.all (fun n => t.columns.any (·.name == n))) &&
      h.parents.any (fun p => p.id == link.parent && p.hasChildren) &&
      link.dependency == (if link.partitionBound.isSome then "a" else "n") && link.localColumns.Nodup)) &&
  (s.tables.map (fun t => (t.schema,t.name))).Nodup && s.tables.all (fun t =>
    s.names.relations.contains (t.schema,t.name) && s.names.types.contains (t.schema,t.name) &&
    fdw.roles.contains t.owner && fdw.servers.any (·.name == t.server) &&
    (t.columns.map (·.name)).Nodup && t.columns.length ≤ 1600 && ForeignContract.optionsOK t.options &&
    t.columns.all (fun c => DDLContract.userColumn c.name && ForeignContract.optionsOK c.options)) &&
  (s.remotes.map (fun r => (r.server,r.mappingRole,r.schema))).Nodup &&
  s.remotes.all (fun r => fdw.servers.any (·.name == r.server) && r.mappingRole.all fdw.roles.contains &&
    (r.present || r.tables.isEmpty) && (r.tables.map (·.name)).Nodup && r.tables.all (fun t =>
      TableNamespace.idOK t.name && (t.columns.map (·.name)).Nodup && t.columns.length ≤ 1600))

def stockValidator (s : State) (w : ForeignContract.Wrapper) :=
  w.name == s.postgresWrapper && w.validator == some [s.extensionSchema,"postgres_fdw_validator"]
def stockHandler (s : State) (w : ForeignContract.Wrapper) :=
  w.name == s.postgresWrapper && w.handler == some [s.extensionSchema,"postgres_fdw_handler"]

def stockOptions (column : Bool) (opts : Options) := opts.all fun (n,_) =>
  if column then n == "column_name" else ["table_name","schema_name"].contains n

def optionsValid (s : State) (w : ForeignContract.Wrapper) (column : Bool) (opts : Options) :=
  ForeignContract.optionsOK opts && (w.validator.isNone || (stockValidator s w && stockOptions column opts))

def exactType (t : FieldType) := match t.name with
  | "int2" | "int4" | "int8" | "bool" => t.modifier == -1 && t.collation.isNone
  | "text" => t.modifier == -1 && t.collation.any ["default","C","POSIX"].contains
  | "varchar" => (t.modifier == -1 || (5 ≤ t.modifier && t.modifier ≤ 10485764)) &&
    t.collation.any ["default","C","POSIX"].contains
  | _ => false

def declared (s : State) (w : ForeignContract.Wrapper) (f : ForeignField DataType) : Option Column := do
  let t ← TypeDefinitionContract.fieldType f.dataType
  guard (s.builtinUsage.contains t.name && optionsValid s w true f.options && f.defaultValue.all (TypeDefinitionContract.fits t))
  let coll ← match f.collation with
    | none => pure t.collation
    | some [n] | some ["pg_catalog",n] => do
      guard (t.collation.isSome && ["default","C","POSIX"].contains n)
      pure (some n)
    | _ => none
  return ⟨f.name,{t with collation := coll},f.notNull,f.defaultValue,f.options⟩

def serverFor (f : ForeignContract.State) (name : Name) := f.servers.find? (·.name == name)
def wrapperFor (f : ForeignContract.State) (srv : ForeignContract.Server) := f.wrappers.find? (·.name == srv.wrapper)
def serverUsage (f : ForeignContract.State) (srv : ForeignContract.Server) := f.superuser || srv.usage

def fresh (s : State) (ns n : Name) := s.names.createSchemas.contains ns && !ns.startsWith "pg_" &&
  ns != "information_schema" && DDLContract.exactName n && n.utf8ByteSize ≤ 62 &&
  !s.names.relations.contains (ns,n) && !s.names.types.contains (ns,n) &&
  !s.names.types.contains (ns,"_" ++ n)

def columnsOK (cs : List Column) := cs.length ≤ 1600 && (cs.map (·.name)).Nodup &&
  cs.all (fun c => DDLContract.userColumn c.name && exactType c.type)

def installed (s : State) (t : Table) : State :=
  let ns := s.names
  {s with tables := s.tables ++ [t], names := {ns with
    relations := ns.relations ++ [(t.schema,t.name)], types := ns.types ++ [(t.schema,t.name),(t.schema,"_" ++ t.name)]}}

inductive DefinitionIssue where
  | outside
  | sql (code : String)
  deriving Repr, BEq, Inhabited

abbrev DefinitionResult (α : Type) := Except DefinitionIssue α
private def requireDefinition (test : Bool) (code : String) : DefinitionResult Unit :=
  unless test do throw (.sql code)
private def withinDefinition (test : Bool) : DefinitionResult Unit := unless test do throw .outside

def writtenDefinition : Cmd → Option ForeignTableDefinition
  | .define w => some w
  | .create ns n g fields server opts =>
    some ⟨⟨ns.toList ++ [n],[]⟩,g,fields.map .field,.ordinary [],server,opts⟩
  | .importSchema .. => none

private def normHash (options : List (Name × Nat)) : DefinitionResult (Nat × Nat) :=
  (ConstraintActions.hashBound options).mapError DefinitionIssue.sql

def checkWrittenSyntax (w : ForeignTableDefinition) : DefinitionResult Unit := do
  requireDefinition w.target.indirection.isEmpty "42601"
  if let some code := w.elements.findSome? ConstraintActions.foreignElement then throw (.sql code)
  match w.origin with
  | .ordinary parents => requireDefinition (parents.all (·.indirection.isEmpty)) "42601"
  | .partition parent b =>
    requireDefinition parent.indirection.isEmpty "42601"
    if let some code := ConstraintActions.foreignBound b then throw (.sql code)

def actionError (cmd : Cmd) : Option String := do
  let w ← writtenDefinition cmd
  match checkWrittenSyntax w with
  | .error (.sql code) => some code
  | _ => none

private def locate (s : State) (r : ForeignRelationName) (target : Bool) : DefinitionResult RelationName := do
  let (ns,n) ← match r.path with
    | [n] => if target then pure (s.names.creationSchema,n) else do
        let some ns := s.names.searchPath.find? (fun ns => s.names.relations.contains (ns,n))
          | throw (.sql "42P01")
        pure (ns,n)
    | [ns,n] => pure (ns,n)
    | _ => throw .outside
  withinDefinition (DDLContract.exactName ns && DDLContract.exactName n && ns != "pg_temp")
  requireDefinition (s.names.namespaces.contains ns) "3F000"
  if !target then requireDefinition (s.names.relations.contains (ns,n)) "42P01"
  return (ns,n)

private def intBound : Advanced.Expr → Option Int
  | .literal (.int n) => if n ≤ 2147483647 then some n else none
  | .unary .neg (.literal (.int n)) => if n ≤ 2147483648 then some (-(n : Int)) else none
  | _ => none

private def boundDatum : PartitionDatum → Option String
  | .minimum => some "MINVALUE" | .maximum => some "MAXVALUE"
  | .value e => (intBound e).map toString
  | _ => none

private def describeBound (p : Parent) (b : ForeignBound) : DefinitionResult String := do
  let some method := p.method | throw (.sql "42P17")
  withinDefinition (!p.hasChildren)
  let some key := p.key | throw .outside
  withinDefinition (p.columns.any (fun c => c.name == key && c.type.name == "int4"))
  let bound ← match b with
    | .ordinary b => pure b
    | .hashOptions opts => do let (m,r) ← normHash opts; pure (.hash m r)
    | .listWithDefault xs =>
      requireDefinition (method == "l") "42P16"
      requireDefinition (!xs.any Option.isNone) "42601"
      throw .outside
    | .rangeWithDefault xs ys =>
      requireDefinition (method == "r") "42P16"
      requireDefinition (!(xs ++ ys).any Option.isNone) "42601"
      throw .outside
  match bound with
  | .fallback => requireDefinition (method != "h") "42P16"; return "DEFAULT"
  | .hash m r =>
      requireDefinition (method == "h") "42P16"
      withinDefinition (m ≤ 2147483647 && r ≤ 2147483647)
      requireDefinition (m > 0 && r < m) "42P16"
      return s!"FOR VALUES WITH (modulus {m}, remainder {r})"
  | .list [e] =>
      requireDefinition (method == "l") "42P16"
      let some n := intBound e | throw .outside
      return s!"FOR VALUES IN ({n})"
  | .range [lo] [hi] =>
      requireDefinition (method == "r") "42P16"
      let some a := boundDatum lo | throw .outside
      let some b := boundDatum hi | throw .outside
      let ordered := match lo,hi with
        | .minimum,.maximum | .minimum,.value _ | .value _,.maximum => true
        | .value e,.value f => (intBound e).any (fun x => (intBound f).any (x < ·))
        | _,_ => false
      requireDefinition ordered "42P17"
      return s!"FOR VALUES FROM ({a}) TO ({b})"
  | _ => throw .outside

private def parentFor (s : State) (id : RelationName) : DefinitionResult Parent := do
  let some h := s.hierarchy? | throw .outside
  let some p := h.parents.find? (·.id == id) | throw .outside
  requireDefinition p.owned "42501"
  withinDefinition (p.simple && columnsOK p.columns &&
    p.columns.all (fun c => c.options.isEmpty && c.defaultValue.isNone))
  return p

private def inheritTable (s : State) (t : Table) (p : Parent) (bound : Option String) : State :=
  let child := {t with columns := p.columns ++ t.columns}
  let finish := installed s child
  let link := Inheritance.mk (t.schema,t.name) p.id bound (if bound.isSome then "a" else "n") (t.columns.map (·.name))
  {finish with hierarchy? := s.hierarchy?.map fun h => {
    parents := h.parents.map (fun old => if old.id == p.id then {old with hasChildren := true,hasSubclass := true} else old)
    links := h.links ++ [link]}}

private def forbiddenRule (r : TableRule) : Bool := match r.clause with
  | .key .. | .references .. | .exclude .. => true
  | _ => false

private def forbiddenElement : ForeignTableElement → Bool
  | .table (.like ..) | .table (.key _) => true
  | .table (.column c rs) | .columnOptions c rs _ => c.primaryKey || c.unique || rs.any forbiddenRule
  | .table (.rule r) => forbiddenRule r
  | _ => false

private def asSimpleFields (els : List ForeignTableElement) : DefinitionResult (List (ForeignField DataType)) :=
  els.mapM fun
    | .field f => pure f
    | _ => throw .outside

/-- Analysis checks raw grammar actions, namespace and existing target, written
declarations and inheritance, then binds the server and validates options. -/
def define (fdw : ForeignContract.State) (s : State) (w : ForeignTableDefinition) : DefinitionResult State := do
  checkWrittenSyntax w
  let (dest,n) ← locate s w.target true
  requireDefinition (s.names.createSchemas.contains dest) "42501"
  if s.names.relations.contains (dest,n) then
    requireDefinition w.guarded "42P07"
    return s
  withinDefinition (fresh s dest n)
  if w.elements.any forbiddenElement then throw (.sql "0A000")
  let parent ← match w.origin with
    | .ordinary [] => pure none
    | .ordinary [r] => do
        let p ← parentFor s (← locate s r false)
        requireDefinition p.method.isNone "42809"
        pure (some (p,none))
    | .ordinary _ => throw .outside
    | .partition r bound => do
        let p ← parentFor s (← locate s r false)
        let description ← describeBound p bound
        withinDefinition w.elements.isEmpty
        pure (some (p,some description))
  let fields ← asSimpleFields w.elements
  let some server := serverFor fdw w.server | throw (.sql "42704")
  requireDefinition (serverUsage fdw server) "42501"
  let some wrapper := wrapperFor fdw server | throw .outside
  if !optionsValid s wrapper false w.options then
    if (w.options.map Prod.fst).Nodup then throw .outside else throw (.sql "42710")
  let some cols := fields.mapM (declared s wrapper) | throw .outside
  withinDefinition (cols.all (fun c => DDLContract.exactName c.name))
  requireDefinition (cols.length ≤ 1600) "54011"
  requireDefinition ((cols.map (·.name)).Nodup && cols.all (fun c => DDLContract.userColumn c.name)) "42701"
  withinDefinition (columnsOK cols)
  let t := Table.mk dest n fdw.actor w.server cols w.options
  if let some (p,bound) := parent then
    withinDefinition (columnsOK (p.columns ++ cols))
    return inheritTable s t p bound
  return installed s t

structure Flags where
  collate : Bool := true
  defaults : Bool := false
  generated : Bool := true
  notNull : Bool := true
  deriving Repr, BEq, DecidableEq, Inhabited

def importFlags (opts : Options) : Option Flags := opts.foldlM (init := {}) fun flags (n,v) => do
  let b ← match v.toLower with
    | "true" | "on" => some true | "false" | "off" => some false | _ => none
  match n with
  | "import_collate" => some {flags with collate := b}
  | "import_default" => some {flags with defaults := b}
  | "import_generated" => some {flags with generated := b}
  | "import_not_null" => some {flags with notNull := b}
  | _ => none

def selected : ImportFilter → RemoteTable → Bool
  | .all,t => !t.partition
  | .except names,t => !t.partition && !names.contains t.name
  | .limit names,t => names.contains t.name

def mapped (f : ForeignContract.State) (server : Name) : Option ForeignContract.Mapping :=
  f.mappings.find? (fun m => m.server == server && m.role == some f.actor) <|>
  f.mappings.find? (fun m => m.server == server && m.role.isNone)

def importColumn (s : State) (flags : Flags) (c : RemoteColumn) : Option Column := do
  guard (s.builtinUsage.contains c.type.name && (!flags.generated || !c.generated))
  let coll := if flags.collate then c.type.collation else c.type.collation.map (fun _ => "default")
  let type := {c.type with collation := coll}
  guard (exactType type)
  let d ← if flags.defaults && !c.generated then c.defaultSQL.mapM (fun val => do
    let n ← val.toInt?
    guard (toString n == val && TypeDefinitionContract.fits type n)
    return n) else some none
  return ⟨c.name,type,flags.notNull && c.notNull,d,[("column_name",c.name)]⟩

inductive Imported (actor schema : Name) (r : RemoteSchema) (flags : Flags) : State → List RemoteTable → State → Prop where
  | nil : Imported actor schema r flags s [] s
  | cons (room : fresh s schema t.name) (fields : t.columns.mapM (importColumn s flags) = some cs)
      (valid : columnsOK cs)
      (rest : Imported actor schema r flags (installed s ⟨schema,t.name,actor,r.server,cs,
        [("schema_name",r.schema),("table_name",t.name)]⟩) ts finish) :
      Imported actor schema r flags s (t :: ts) finish

inductive Transition (f : ForeignContract.State) (s : State) : Cmd → State → Prop where
  | definition (source : writtenDefinition cmd = some w) (checked : define f s w = .ok after) : Transition f s cmd after
  | importSchema (found : serverFor f srv = some server) (usage : serverUsage f server)
      (canCreate : s.names.createSchemas.contains dest) (handler : wrapperFor f server = some w)
      (stock : stockHandler s w && stockValidator s w) (options : importFlags opts = some flags)
      (mapping : mapped f srv = some m)
      (remote : s.remotes.find? (fun x => x.schema == schema && x.server == srv && x.mappingRole == m.role) = some r)
      (exists_ : r.present) (tables : Imported f.actor dest r flags s (r.tables.filter (selected filter)) finish) :
      Transition f s (.importSchema schema filter srv dest opts) finish

structure DefinitionRefuted (f : ForeignContract.State) (s : State) (cmd : Cmd) (code : String) : Prop where
  reason : ∃ w, writtenDefinition cmd = some w ∧ define f s w = .error (.sql code)

theorem DefinitionRefuted.excludes (h : DefinitionRefuted f s cmd code) : ¬ Transition f s cmd after := by
  rcases h.reason with ⟨w,hw,err⟩
  intro cert
  cases cert with
  | definition source checked => simp_all
  | importSchema => simp [writtenDefinition] at hw

structure Certificate (foreignState : Option ForeignContract.State) (input : Option State) (cmd : Cmd) where
  foreign : ForeignContract.State
  before : State
  grammarAction : actionError cmd = none
  suppliedForeign : foreignState = some foreign
  supplied : input = some before
  foreignValid : ForeignContract.wellFormed foreign = true
  inputValid : legal foreign before = true
  after : State
  step : Transition foreign before cmd after
  outputValid : legal foreign after = true

theorem not_certified_of_actionError (err : actionError cmd = some code) :
    ¬ Nonempty (Certificate foreignState input cmd) := by
  rintro ⟨cert⟩
  simp [cert.grammarAction] at err

end SQLean.ForeignTableContract
