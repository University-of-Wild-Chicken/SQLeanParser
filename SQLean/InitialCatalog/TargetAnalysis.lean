import SQLean.InitialCatalog.SettingsRule
import SQLean.InitialCatalog.StandaloneUtility

/-!
Resolve one relation in the stock database. PostgreSQL distinguishes
missing namespaces in utility lookup from a missing range table entry
during query analysis. IF EXISTS suppresses only local absence. The
database qualification is checked before a namespace can be skipped.
-/
namespace SQLean.InitialCatalog.TargetAnalysis
open Advanced
open Lean (Json toJson)
open TableNamespace (idOK)

def profileName := "sqlean-pg16-initial-relation-target-v0.1"

def conditions := [
  "PostgreSQL 16.15 database postgres, bootstrap superuser, stock pg_catalog and information_schema, empty public schema and default search path. No temporary namespace has been allocated in this session.",
  "No prior user DDL, role changes, event triggers or session objects. The stock catalogs and language validators are available.",
  "Standalone utility calls run outside a transaction block. DECLARE uses an open transaction with no cursors. The statement does not inherit the effects of earlier statements."]

inductive Failure where
  | database | namespaceMissing | relation
  deriving DecidableEq, BEq, Repr

inductive Policy where
  | required | optional | range
  deriving DecidableEq, BEq, Repr

def Failure.sqlstate (failure : Failure) (policy : Policy) : Option String :=
  match failure,policy with
  | .database,_ => some "0A000"
  | _,.optional => none
  | .namespaceMissing,.required => some "3F000"
  | _,_ => some "42P01"

theorem Failure.canSkip (f : Failure) (p : Policy) :
    f.sqlstate p = none ↔ p = .optional ∧ f ≠ .database := by
  cases f <;> cases p <;> simp [sqlstate]

theorem Failure.rangeMissing {f : Failure} (h : f ≠ .database) :
    f.sqlstate .range = some "42P01" := by
  cases f <;> simp_all [sqlstate]

def locate (r : ConstraintRef) : Option Failure := do
  guard (idOK r.name && r.schema.all idOK && r.database.all idOK)
  if r.database.any (· != "postgres") then return .database
  if r.schema == some "pg_temp" || r.schema.any unknownSchema then return .namespaceMissing
  if r.schema == some "public" then return .relation
  -- An information_schema table or view has a companion composite type.
  -- Never infer the converse from the presence of a type.
  if r.schema == some "information_schema" && !informationSchemaNames.contains r.name then return .relation
  guard (r.schema.all (· == "pg_catalog") && !relationNames.contains r.name)
  return .relation

theorem otherDatabase (r : ConstraintRef) (ids : idOK r.name && r.schema.all idOK && r.database.all idOK)
    (other : r.database.any (· != "postgres")) : locate r = some .database := by
  simp [locate,ids,other,guard]

private def path? : List Name → Option ConstraintRef
  | [n] => some ⟨n,none,none⟩
  | [s,n] => some ⟨n,s,none⟩
  | [d,s,n] => some ⟨n,s,d⟩
  | _ => none

structure Result where
  phase : String
  state : Option String
  facts : Json
  unchanged : Bool := false

private def missing (r : ConstraintRef) (p : Policy) : Option Result := do
  let f ← locate r
  let code := f.sqlstate p
  let reason := match f with
    | .database => "database"
    | .namespaceMissing => "schema"
    | .relation => "relation"
  let site := match p with
    | .required => "required"
    | .optional => "if-exists"
    | .range => "range-table"
  return ⟨site,code,Json.mkObj [("target",toJson (r.database.toList ++ r.schema.toList ++ [r.name])),
    ("failure",toJson reason),("skipped",toJson code.isNone)],code.isNone⟩

private def drop? (cmd : ObjectRemoval) : Option Result := do
  let .relations kind concurrent [path] := cmd.targets | none
  guard (!concurrent || (kind == .index && !cmd.cascade))
  missing (← path? path) (if cmd.ifExists then .optional else .required)

/-- The ACL transform builds its target OID list before resolving grantees.
Only ordinary table SELECT or ALL privileges are admitted here. -/
private def grant? (cmd : ObjectPrivileges) : Option Result := do
  let ⟨.grant false,p,.objects .table [r],[who],none⟩ := cmd | none
  guard (p == .all [] || p == .listed [⟨"select",[]⟩])
  match who with
  | .publicRole => pure ()
  | .named n => guard (idOK n)
  | _ => none
  missing r .required

private def rule? (c : RuleContract.Definition) : Option Result := do
  guard (idOK c.name && c.name != "_RETURN" && !c.replace && c.predicate.isNone &&
    c.actions.isEmpty && c.instead && (c.event == .delete || c.event == .update))
  if let some m := missing c.relation .required then return m
  guard (c.event == .delete && RuleContract.resolve SettingsRule.state c.relation == some SettingsRule.target)
  let .ok a := SettingsRule.analyze c | none
  let .ok rows := SettingsRule.install c a | none
  return ⟨"install-rule",none,Json.mkObj [("relationOid",toJson SettingsRule.relationOid),
    ("before",toJson SettingsRule.state.rules),("after",toJson rows)],false⟩

private def intSelect (q : Advanced.Query) : Bool := Id.run do
  let .select s := q.body | return false
  let [.expression (.literal (.int n)) none] := s.items | return false
  return n ≤ 2147483647 && q == {body := .select {items := s.items} : Advanced.Query}

private def cursor? (c : CursorDeclaration) : Option Result := do
  guard (idOK c.name && c.options.isEmpty && c.hold.isNone && c.into.isNone)
  let q ← match c.query.body with
    | .set _ _ lhs rhs => do
      guard (intSelect lhs && c.query == {body := c.query.body : Advanced.Query})
      some rhs
    | _ => some c.query
  let .select s := q.body | none
  guard (q == {body := .select {items := s.items,source := s.source} : Advanced.Query})
  match s.source with
  | none =>
    let [.expression (.column none n none) _] := s.items | none
    guard (idOK n)
    return ⟨"unbound-column",some "42703",Json.mkObj [("column",toJson n)],false⟩
  | some (.table n none [] ns) => missing ⟨n,ns,none⟩ .range
  | some (.join .cross (.derived left alias [col] false) (.table n none [] ns) .none)
  | some (.join .cross (.derived left alias [col] false) (.table n none [] ns) .comma) =>
    let .values [[.literal (.int v)]] := left.body | none
    guard (idOK alias && idOK col && v ≤ 2147483647 && left == {body := left.body : Advanced.Query})
    missing ⟨n,ns,none⟩ .range
  | _ => none

/-- In this acyclic pair the second binding is analyzed first. Its
constant projection is well formed. The mutation's RangeVar then names
a stock-catalog miss rather than a recursive reference. -/
private def mutation? (cmd : WithStatement) : Option Result := do
  let ⟨true,[⟨a,[],none,m⟩,⟨b,[],none,.query src⟩],.query out⟩ := cmd | none
  guard (idOK a && idOK b && a != b && intSelect src && intSelect out)
  let (n,fromItem) ← match m with
    | .delete r => do
      guard (r.schema.isNone && r.alias.isNone && r.whereClause.isNone && r.returning.isEmpty)
      some (r.table,r.usingSource)
    | .update r => do
      guard (r.schema.isNone && r.alias.isNone && r.whereClause.isNone && r.returning.isEmpty)
      let [⟨col,.literal (.int _)⟩] := r.assignments | none
      guard (idOK col)
      some (r.table,r.fromSource)
    | _ => none
  guard (n != a && n != b && fromItem == some (.table b))
  missing ⟨n,none,none⟩ .range

private def simpleField (f : ForeignField DataType) : Bool :=
  idOK f.name && (f.options.isEmpty || ((f.options.map Prod.fst) == ["column_name"])) &&
  match f.dataType with
  | ⟨.int,[]⟩ => f.collation.isNone && f.defaultValue.all (fun i => 0 ≤ i && i ≤ 2147483647)
  | ⟨.bool,[]⟩ => f.collation.isNone && f.defaultValue.isNone
  | ⟨.varchar,[n]⟩ => n > 0 && n ≤ 10485760 && f.collation.all (· == ["C"]) && f.defaultValue.isNone
  | _ => false

private def foreign? (cmd : ForeignTableCommand DataType) : Option Result := do
  if let .create none name false fields server options := cmd then
    if idOK name && !relationNames.contains name && !catalogNames.contains name && idOK server &&
        !fields.isEmpty && fields.all simpleField && (fields.map (·.name)).eraseDups.length == fields.length &&
        options.all (fun o => ["schema_name","table_name"].contains o.1) &&
        (options.map Prod.fst).eraseDups.length == options.length then
      return ⟨"foreign-server",some "42704",Json.mkObj [("server",toJson server),
        ("columns",toJson (fields.map (·.name)))],false⟩
  let (n,server,col,code) ← match cmd with
    | .create none n false [⟨col,⟨.int,[]⟩,[],some ["C"],false,none⟩] s [] =>
      some (n,s,col,"42804")
    | .define t => do
      let ⟨⟨[n],[]⟩,false,[.table (.modifiedColumn defn typ [.literal (.int 0)] [])],
           .ordinary [],s,[]⟩ := t | none
      guard (defn == {name := defn.name,type := ⟨.varchar,[]⟩ : Column} &&
        typ == ⟨defn.type,false,false,[]⟩)
      some (n,s,defn.name,"22023")
    | _ => none
  guard (idOK n && idOK col && idOK server && !relationNames.contains n && !catalogNames.contains n)
  return ⟨"column-definition",some code,Json.mkObj [("column",toJson col),("server",toJson server)],false⟩

private def derive (reason : String) : Advanced.Statement → Option Result
  | .objectRemoval cmd => do guard (reason == "object_drop.catalog"); drop? cmd
  | .view (.drop ns n ie _) => do
    guard (reason == "view_namespace")
    missing ⟨n,ns,none⟩ (if ie then .optional else .required)
  | .objectPrivileges cmd => do guard (reason == "acl.state"); grant? cmd
  | .commentOn ⟨.table,path,_⟩ => do
    guard (reason == "comment.catalog")
    missing (← path? path) .required
  | .catalogObject (.comment (.attached .rule path n) _) => do
    guard (reason == "object_address.catalog" && idOK n)
    missing (← path? path) .required
  | .rule c => do guard (reason == "rule.catalog"); rule? c
  | .cursor (.declare c) => do guard (reason == "cursor_environment"); cursor? c
  | .withStatement w => do guard (reason == "with_recursive_dependency"); mutation? w
  | .foreignTable c => do guard (reason == "foreign_table.catalog"); foreign? c
  | _ => none

structure Certificate (reason : String) (stmt : Advanced.Statement) where
  answer : Result
  checked : derive reason stmt = some answer

def check? (reason : String) (stmt : Advanced.Statement) : Option (Certificate reason stmt) := do
  let ⟨a,h⟩ ← (derive reason stmt).attach
  return ⟨a,h⟩

theorem Certificate.unique {reason stmt} (x y : Certificate reason stmt) :
    x.answer = y.answer := Option.some.inj (x.checked.symm.trans y.checked)

def Certificate.issue {reason stmt} (c : Certificate reason stmt) : Option SelectContract.Diagnostic :=
  c.answer.state.map fun code => ⟨"postgresql." ++ code,
    "PostgreSQL rejects this command during " ++ c.answer.phase⟩

def Certificate.json {reason stmt} (c : Certificate reason stmt) :=
  Json.mkObj [("phase",toJson c.answer.phase),("sqlstate",toJson c.answer.state),("facts",c.answer.facts)]

/-- An empty table argument supplies none of the stock facts. License
only these checks under the additional initial-state assumptions, and
require an independent successful judgment or refutation at the same
assurance level in the stock checker. -/
def projects (reason : String) : Advanced.Statement → Bool
  | .transactionControl (.lockTable r rs ..) =>
    reason == "transaction_control_environment" && (r :: rs).any (·.schema == some "pg_temp")
  | .transactionControl (.setConstraints (some (r,[])) true) =>
    reason == "transaction_control_environment" && relationNames.contains r.name
  | .dropTable n true _ => reason == "ddl_shape" && relationNames.contains n
  | .objectRemoval ⟨.types false [.named t],true,_⟩ =>
    reason == "object_drop.catalog" && !t.setOf && (t.bounds != [] ||
      (t.base.name matches .named (some "pg_temp") _))
  | .dropRoutine c => reason == "call_environment" && c.ifExists && c.schema.any unknownSchema
  | .view (.create ns _ [] q) => Id.run do
    unless ns.all (· == "public") do return false
    let .select s := q.body | return false
    unless q == {body := .select {items := s.items} : Advanced.Query} do return false
    match s.items with
    | [.expression (.call ["public",_] _) _] => return reason == "function_signature"
    | [.expression (.pgScalar (.operatorCall op _) _) _] =>
      return reason == "pg_scalar_operands" && op.qualifiers == ["public"]
    | _ => return false
  | .doOptions [.body _] => reason == "language_routine.catalog"
  | .prepared (.prepare p) => Id.run do
    let .query q := p.body | return false
    let .select s := q.body | return false
    return reason == "prepare_inference" && q == {body := .select {items := s.items} : Advanced.Query} &&
      (s.items matches [.expression (.cast (.parameter (.numbered _)) _) _])
  | _ => false

structure Projection (schema reason : String) (stmt : Advanced.Statement) : Prop where
  empty : StandaloneUtility.accepts schema = true
  applicable : projects reason stmt = true

def project? (schema reason : String) (stmt : Advanced.Statement) :
    Option (PLift (Projection schema reason stmt)) :=
  if h : StandaloneUtility.accepts schema then
    if ok : projects reason stmt then some ⟨⟨h,ok⟩⟩ else none
  else none

def relevant : Advanced.Statement → Bool
  | .objectRemoval _ | .view _ | .objectPrivileges _ | .commentOn _ | .catalogObject _
  | .rule _ | .cursor (.declare _) | .withStatement _ | .foreignTable _ | .transactionControl _
  | .dropTable .. | .dropRoutine _ | .doOptions _ | .prepared (.prepare _) => true
  | _ => false

end SQLean.InitialCatalog.TargetAnalysis
