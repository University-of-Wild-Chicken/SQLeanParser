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

/-- The local descriptor is independent of server bindings and type privileges. -/
def localType (f : ForeignField DataType) : Option FieldType := do
  let t ← TypeDefinitionContract.fieldType f.dataType
  guard (f.defaultValue.all (TypeDefinitionContract.fits t))
  let coll ← match f.collation with
    | none => pure t.collation
    | some [n] | some ["pg_catalog",n] => do
      guard (t.collation.isSome && ["default","C","POSIX"].contains n)
      pure (some n)
    | _ => none
  return {t with collation := coll}

def localColumn (f : ForeignField DataType) : Option Column :=
  (localType f).map fun t => ⟨f.name,t,f.notNull,f.defaultValue,f.options⟩

def usableColumn (s : State) (w : ForeignContract.Wrapper) (c : Column) : Bool :=
  s.builtinUsage.contains c.type.name && optionsValid s w true c.options

def declared (s : State) (w : ForeignContract.Wrapper) (f : ForeignField DataType) : Option Column := do
  let c ← localColumn f
  guard (usableColumn s w c)
  return c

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
def requireDefinition (test : Bool) (code : String) : DefinitionResult Unit :=
  unless test do throw (.sql code)
def withinDefinition (test : Bool) : DefinitionResult Unit := unless test do throw .outside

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

def locate (s : State) (r : ForeignRelationName) (target : Bool) : DefinitionResult RelationName := do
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

def forbiddenElement : ForeignTableElement → Bool
  | .table (.like ..) | .table (.key _) => true
  | .table (.column c rs) | .columnOptions c rs _ => c.primaryKey || c.unique || rs.any forbiddenRule
  | .table (.rule r) => forbiddenRule r
  | _ => false

def asSimpleFields (els : List ForeignTableElement) : DefinitionResult (List (ForeignField DataType)) :=
  els.mapM fun
    | .field f => pure f
    | _ => throw .outside

/-- A bare inherited column in a partition declaration identifies a
parent attribute. It adds no local column or constraint. -/
def bareOverride (w : ForeignTableDefinition) : Option Name := do
  let .partition _ _ := w.origin | none
  let [.table (.overrideColumn n false [])] := w.elements | none
  return n

private def overridePresent (p : Parent) (n : Name) : DefinitionResult Unit :=
  requireDefinition (p.columns.any (·.name == n)) "42703"

private def checkParentColumn (w : ForeignTableDefinition) (p : Parent) : DefinitionResult Unit :=
  match bareOverride w with
  | none => pure ()
  | some n => overridePresent p n

/-- An existing target guarded by IF NOT EXISTS skips the edit entirely.
For an unguarded collision, a missing inherited column can fail first. -/
private def collision (s : State) (w : ForeignTableDefinition) : DefinitionResult State := do
  if w.guarded then return s
  if let some n := bareOverride w then
    let .partition r _ := w.origin | throw .outside
    let p ← parentFor s (← locate s r false)
    overridePresent p n
  throw (.sql "42P07")

/-- Analysis checks raw grammar actions, namespace and existing target, written
declarations and inheritance, then binds the server and validates options. -/
def define (fdw : ForeignContract.State) (s : State) (w : ForeignTableDefinition) : DefinitionResult State := do
  checkWrittenSyntax w
  let (dest,n) ← locate s w.target true
  requireDefinition (s.names.createSchemas.contains dest) "42501"
  if s.names.relations.contains (dest,n) then
    return ← collision s w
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
        checkParentColumn w p
        let description ← describeBound p bound
        withinDefinition (w.elements.isEmpty || (bareOverride w).isSome)
        pure (some (p,some description))
  let fields ← asSimpleFields (if (bareOverride w).isSome then [] else w.elements)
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

/-- IF NOT EXISTS can skip bound transformation. A DEFAULT expression
inside a datum list is distinct from the valid default partition. -/
def markerConflict (w : ForeignTableDefinition) : Bool :=
  !w.guarded && match w.origin with
  | .partition _ (.listWithDefault xs) => xs.any Option.isNone
  | .partition _ (.rangeWithDefault xs ys) => (xs ++ ys).any Option.isNone
  | _ => false

def impossible (cmd : Cmd) := (writtenDefinition cmd).any markerConflict

private theorem boundValue {x : DefinitionResult α} {k : α → DefinitionResult β}
    (h : (x >>= k) = .ok z) : ∃ y, x = .ok y ∧ k y = .ok z := by
  cases x with
  | error => contradiction
  | ok v => exact ⟨v,rfl,h⟩

private theorem validDeclaredOptions {fs : List (ForeignField DataType)}
    (h : fs.mapM (declared s wrapper) = some cs) :
    ∀ f ∈ fs, ForeignContract.optionsOK f.options = true := by
  induction fs generalizing cs with
  | nil => simp
  | cons f fs ih =>
    cases first : declared s wrapper f with
    | none => simp [List.mapM_cons, first] at h
    | some c =>
      cases rest : fs.mapM (declared s wrapper) with
      | none => simp [List.mapM_cons, first, rest] at h
      | some tail =>
        simp only [List.forall_mem_cons]
        refine ⟨?_,ih rest⟩
        cases localEq : localColumn f with
        | none => simp [declared,localEq] at first
        | some col =>
          have eq : col.options = f.options := by
            obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp localEq
            rfl
          cases valid : usableColumn s wrapper col with
          | false => simp [declared,localEq,guard,valid] at first; contradiction
          | true =>
            simp only [usableColumn,optionsValid,Bool.and_eq_true] at valid
            exact eq ▸ valid.2.1

/-- Only a guarded collision can bypass validation of the table and column
options. A validator cannot legalize a malformed key. -/
theorem options_of_definition (h : define f s w = .ok after) (create : w.guarded = false)
    (ho : w.origin = .ordinary []) (plain : asSimpleFields w.elements = .ok fs) :
    ForeignContract.optionsOK w.options = true ∧
    ∀ field ∈ fs, ForeignContract.optionsOK field.options = true := by
  unfold define at h
  obtain ⟨_,_,h⟩ := boundValue h
  obtain ⟨⟨dest,n⟩,_,h⟩ := boundValue h
  obtain ⟨_,_,h⟩ := boundValue h
  split at h
  · simp only [collision,create,Bool.false_eq_true,ite_false,Bind.bind,Except.bind,
      throw,throwThe,MonadExceptOf.throw] at h
    repeat' first | contradiction | split at h
  obtain ⟨_,_,h⟩ := boundValue h
  by_cases forbid : w.elements.any forbiddenElement = true
  · rw [ite_eq_left forbid] at h
    contradiction
  rw [ite_eq_right forbid] at h
  have bare : bareOverride w = none := by simp [bareOverride,ho]
  simp only [ho,bare,Option.isSome,Bool.false_eq_true,ite_false,plain] at h
  obtain ⟨_,_,h⟩ := boundValue h
  obtain ⟨fields,matched,h⟩ := boundValue h
  cases Except.ok.inj matched
  cases hs : serverFor f w.server with
  | none => rw [hs] at h; contradiction
  | some srv =>
    rw [hs] at h
    obtain ⟨_,_,h⟩ := boundValue h
    cases hw : wrapperFor f srv with
    | none => rw [hw] at h; contradiction
    | some wrapper =>
      rw [hw] at h
      cases ok : optionsValid s wrapper false w.options with
      | false =>
        simp only [ok,Bool.not_false,ite_true,Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h
        split at h <;> contradiction
      | true =>
        simp only [ok,Bool.not_true,Bool.false_eq_true,ite_false] at h
        cases cols : fs.mapM (declared s wrapper) with
        | none => rw [cols] at h; contradiction
        | some cs => exact ⟨(Bool.and_eq_true _ _ |>.mp ok).1,validDeclaredOptions cols⟩

private theorem admissibleBound (h : describeBound p bound = .ok description) :
    (match bound with
     | .listWithDefault xs => xs.any Option.isNone
     | .rangeWithDefault xs ys => (xs ++ ys).any Option.isNone
     | _ => false) = false := by
  cases bound <;> try rfl
  all_goals
    simp only [describeBound, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    repeat' first | contradiction | split at h

private theorem defined (h : define f s w = .ok after) : markerConflict w = false := by
  unfold define at h
  obtain ⟨_,_,h⟩ := boundValue h
  obtain ⟨⟨dest,n⟩,_,h⟩ := boundValue h
  obtain ⟨_,_,h⟩ := boundValue h
  by_cases taken : s.names.relations.contains (dest,n) = true
  · rw [ite_eq_left taken] at h
    have allowed := h
    unfold collision at allowed
    cases hg : w.guarded
    · rw [hg] at allowed
      simp only [Bool.false_eq_true, ite_false, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at allowed
      repeat' first | contradiction | split at allowed
    · simp [markerConflict,hg]
  rw [ite_eq_right taken] at h
  obtain ⟨_,_,h⟩ := boundValue h
  by_cases forbidden : w.elements.any forbiddenElement = true
  · rw [ite_eq_left forbidden] at h
    contradiction
  rw [ite_eq_right forbidden] at h
  cases ho : w.origin with
  | ordinary => simp [markerConflict,ho]
  | partition r b =>
    rw [ho] at h
    obtain ⟨_,_,parent⟩ := boundValue h
    obtain ⟨_,_,parent⟩ := boundValue parent
    obtain ⟨_,_,parent⟩ := boundValue parent
    obtain ⟨_,desc,_⟩ := boundValue parent
    have ok := admissibleBound desc
    cases b <;> simp only [markerConflict,ho,Bool.and_false]
    all_goals simp only at ok; rw [ok, Bool.and_false]

theorem excludesMarkers (bad : impossible cmd = true) :
    ¬ Nonempty (Certificate foreignState input cmd) := by
  rintro ⟨c⟩
  cases c.step with
  | definition eq checked => simp [impossible,eq,defined checked] at bad
  | importSchema => simp [impossible,writtenDefinition] at bad


namespace Dependencies

def parents (w : ForeignTableDefinition) : List ForeignRelationName :=
  match w.origin with
  | .ordinary ps => ps
  | .partition p _ => [p]

def forbidden (w : ForeignTableDefinition) : Bool := w.elements.any forbiddenElement

/-- Only the creation namespace is relevant for an unqualified target.
An unqualified parent instead follows the effective search path. -/
def Present (s : State) (ref : ForeignRelationName) (creating : Bool) : Prop :=
  match ref.path with
  | [n] => ∃ ns ∈ (if creating then [s.names.creationSchema] else s.names.searchPath),
      (ns,n) ∈ s.names.relations
  | [ns,n] => (ns,n) ∈ s.names.relations
  | _ => False

private theorem located {id : RelationName} (hit : locate s ref creating = .ok id)
    (occupied : creating = true → id ∈ s.names.relations) :
    Present s ref creating := by
  unfold Present
  split
  · rename_i n path
    cases creating
    · simp only [locate,path,Bool.false_eq_true,ite_false] at hit
      split at hit
      · rename_i ns found
        exact ⟨ns,List.mem_of_find?_eq_some found,by simpa using List.find?_some found⟩
      · contradiction
    · simp only [locate,path,ite_true,Bind.bind,Except.bind,pure,Except.pure] at hit
      have eq : (s.names.creationSchema,n) = id := by
        repeat' first | contradiction | exact Except.ok.inj hit | split at hit
      exact ⟨_,by simp,eq.symm ▸ occupied rfl⟩
  · rename_i ns n path
    cases creating
    · by_cases h : (ns,n) ∈ s.names.relations
      · exact h
      have absent : s.names.relations.contains (ns,n) = false := by simpa using h
      simp only [locate,path,absent,requireDefinition,Bind.bind,Except.bind,pure,Except.pure,
        throw,throwThe,MonadExceptOf.throw] at hit
      repeat' first | contradiction | split at hit
    · simp only [locate,path,Bind.bind,Except.bind,pure,Except.pure] at hit
      have eq : (ns,n) = id := by
        repeat' first | contradiction | exact Except.ok.inj hit | split at hit
      exact eq.symm ▸ occupied rfl
  · simp only [locate] at hit
    repeat' first | contradiction | split at hit

/-- A guarded collision may skip both the grammar restrictions on local
columns and parent lookup. Otherwise all listed parents must resolve. -/
theorem necessary {s : State} {w : ForeignTableDefinition}
    (ok : define f s w = .ok after) :
    (w.guarded = true ∧ Present s w.target true) ∨
    (forbidden w = false ∧ ∀ p ∈ parents w, Present s p false) := by
  unfold define at ok
  obtain ⟨_,_,ok⟩ := boundValue ok
  obtain ⟨⟨dest,n⟩,target,ok⟩ := boundValue ok
  obtain ⟨_,_,ok⟩ := boundValue ok
  by_cases taken : s.names.relations.contains (dest,n) = true
  · rw [ite_eq_left taken] at ok
    left
    refine ⟨?_,located target (fun _ => by simpa using taken)⟩
    unfold collision at ok
    cases hg : w.guarded
    · rw [hg] at ok
      simp only [Bool.false_eq_true,ite_false,Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
      repeat' first | contradiction | split at ok
    · rfl
  rw [ite_eq_right taken] at ok
  obtain ⟨_,_,ok⟩ := boundValue ok
  by_cases blocked : w.elements.any forbiddenElement = true
  · rw [ite_eq_left blocked] at ok
    contradiction
  rw [ite_eq_right blocked] at ok
  refine .inr ⟨Bool.eq_false_iff.mpr blocked,?_⟩
  intro p mem
  cases ho : w.origin with
  | ordinary xs =>
    rw [ho] at ok
    simp only [parents,ho] at mem
    match xs with
    | [] => contradiction
    | [r] =>
      obtain rfl := List.mem_singleton.mp mem
      obtain ⟨_,found,_⟩ := boundValue ok
      exact located found (by simp)
    | _::_::_ => contradiction
  | partition r bound =>
    rw [ho] at ok
    simp only [parents,ho,List.mem_singleton] at mem
    subst p
    obtain ⟨_,found,_⟩ := boundValue ok
    exact located found (by simp)

theorem excludes {cmd : Cmd} {s : State} (written : writtenDefinition cmd = some w)
    (freshTarget : w.guarded = true → ¬ Present s w.target true)
    (invalid : forbidden w = true ∨ ∃ p ∈ parents w, ¬ Present s p false) :
    ¬ Nonempty (Certificate foreignState (some s) cmd) := by
  rintro ⟨c⟩
  have eq := Option.some.inj c.supplied
  have step := c.step
  rw [← eq] at step
  cases step with
  | importSchema => simp [writtenDefinition] at written
  | definition h ok =>
    cases Option.some.inj (h.symm.trans written)
    rcases necessary ok with ⟨g,p⟩|⟨allowed,all⟩
    · exact freshTarget g p
    rcases invalid with bad|⟨p,mem,absent⟩
    · rw [allowed] at bad; contradiction
    exact absent (all p mem)

end Dependencies

end SQLean.ForeignTableContract
