import SQLean.SuppliedView
import SQLean.SuppliedPoint
import SQLean.SuppliedGroupExpressions
import SQLean.InitialCatalog.MaterializationRegistration
import SQLean.SelectIntoContract.Checker
import SQLean.ViewDefinitionContract.Json

/-! Register the descriptor of a CREATE TABLE AS or CREATE MATERIALIZED
VIEW over supplied public tables. A complete materialization state has
its own rules for rows, placement, population and refresh. -/
namespace SQLean.SuppliedTableAs
open Advanced SelectContract

def profileName := "sqlean-pg16-supplied-table-as-v0.1"
def conditions := [
  "The supplied permanent public tables, their named indexes and implicit row and array types are complete. There are no other public or temporary objects. The role may read the sources and create in public.",
  "PostgreSQL 16.15 has stock pg_catalog precedence, signatures, casts, collation rules and heap defaults. Temporary creation is allowed by default. The logical pg_temp denotes the current session's temporary namespace.",
  "The projection covers registration and attributes. Execution, row contents, placement, default ACLs, hooks, concurrent DDL and subsequent refresh are external."]

structure Request where
  target : SelectIntoTarget
  materialized : Bool
  aliases : List Name
  query : Advanced.Query
  withData : Bool

/-- The plain and extended grammars retain different destination records.
Accept the extended form only with the exact plain temporary options. -/
def request? : Advanced.Statement → Option Request
  | .materialization (.create mv false ns name aliases q data) =>
    some ⟨⟨.permanent,⟨name,ns,none⟩⟩,mv,aliases,q,data⟩
  | .queryInto ⟨⟨ref,.temporary,false,aliases,none,[],false,none,none⟩,false,q,data,none⟩ =>
    some ⟨⟨.temporary,ref⟩,false,aliases,q,data⟩
  | _ => none

structure Snapshot where
  tables : Catalog
  session : ViewDefinitionContract.State

def Snapshot.catalog (s : Snapshot) := ViewContract.queryCatalog s.tables

/-- Index names share the relation namespace. Only base tables contribute
row types. Reserve their implicit array names before installing a target. -/
def Snapshot.names (s : Snapshot) : TableNamespace.State :=
  let ns := ViewDefinitionContract.defaultNamespace s.tables [] s.session.temporarySchema
  {ns with types := s.tables.flatMap fun t => [("public",t.name),("public","_" ++ t.name)]}

def snapshot? (schema : String) : Option Snapshot := do
  let obj ← (Lean.Json.parse schema >>= Lean.Json.getObj?).toOption
  guard (SuppliedAbsentCall.definitionInput (Lean.Json.obj (obj.erase "viewDefinitions")).compress)
  let state ← (ViewDefinitionContract.decode schema).toOption
  let session := state.getD {}
  let tmp := session.temporarySchema
  guard (session.views.isEmpty && (tmp == "pg_temp" ||
    (tmp.startsWith "pg_temp_" && (tmp.drop 8).toString.toNat?.any (· > 0))))
  let ts ← (Advanced.decodeCatalogJson schema).toOption
  guard (SuppliedView.ordinary ts && ViewContract.inventoryValid ts [])
  return ⟨ts,session⟩

def Request.schema (r : Request) (s : Snapshot) :=
  SelectIntoContract.targetNamespace s.names s.session.temporarySchema r.target

private def allowed (r : Request) (s : Snapshot) : Bool :=
  let id := r.target.relation
  id.database.isNone && id.schema.all (fun n => if r.target.persistence == .temporary then
    n == "pg_temp" || n == s.session.temporarySchema else n == "public") &&
    TableNamespace.idOK id.name && TableNamespace.idOK ("_" ++ id.name) &&
    !InitialCatalog.relationNames.contains id.name && !InitialCatalog.catalogNames.contains id.name &&
    !InitialCatalog.catalogNames.contains ("_" ++ id.name) && r.aliases.all TableNamespace.idOK &&
    r.query.ctes.isEmpty && r.query.locking.isEmpty && !ViewContract.parameterized r.query

private def supplied (ts : Catalog) (q : Advanced.Query) : Bool := Id.run do
  let .select b := q.body | return false
  let some (.table n alias [] ns) := b.source | return false
  return ns.all (· == "public") && alias.all TableNamespace.idOK &&
    ts.any (fun t => t.name == n && t.schema == some "public") &&
    (Advanced.queryTableReferences 1024 q).all fun (scope,name) =>
      scope.all (· == "public") && ts.any (·.name == name)

/-- The stock descriptor is independent of supplied user relations only
for this explicitly qualified join of two statistics views. -/
private def statistics (q : Advanced.Query) : Bool :=
  match q.body with
  | .select b => (b.source matches some (.join .cross
      (.table "pg_stat_user_tables" _ [] (some "pg_catalog"))
      (.table "pg_statio_user_tables" _ [] (some "pg_catalog")) _))
  | _ => false

inductive Projection (ts : Catalog) (q : Advanced.Query) : List OutputColumn → Prop where
  | descriptor (base : supplied ts q = true) (valid : Descriptor.Valid .basicV37 ts [] q cols) :
      Projection ts q cols
  | grouped (base : supplied ts q = true) (valid : SuppliedGroupExpressions.Valid ts q cols) :
      Projection ts q cols
  | point (base : supplied ts q = true) (valid : SuppliedPoint.Valid ts q cols) :
      Projection ts q cols
  | system (bound : statistics q = true)
      (valid : InitialCatalog.MaterializationRegistration.source q = some cols) : Projection ts q cols

def project? (ts : Catalog) (q : Advanced.Query) : Option {cols // Projection ts q cols} := do
  let .ok _ := RenderContract.inspectQuery q | none
  if base : supplied ts q = true then
    if let .ok c := Descriptor.check .basicV37 ts [] q 1024 then
      return ⟨c.output,.descriptor base c.valid⟩
    if let some g := SuppliedGroupExpressions.valid? ts q then return ⟨g.val,.grouped base g.property⟩
    let p ← SuppliedPoint.valid? ts q
    return ⟨p.val,.point base p.property⟩
  if bound : statistics q = true then
    let some ⟨out,h⟩ := (InitialCatalog.MaterializationRegistration.source q).attach | none
    return ⟨out,.system bound h⟩
  none

private def available (s : Snapshot) (r : Request) : Bool :=
  let id := (r.schema s,r.target.relation.name)
  !s.names.relations.contains id && !s.names.types.contains id &&
    !s.names.types.contains (id.1,"_" ++ id.2) &&
    (r.target.persistence != .temporary || s.session.canCreateTemporary)

def physical (r : Request) (s : Snapshot) : Bool :=
  !r.materialized && r.schema s != "pg_temp"

private def installed (s : Snapshot) (r : Request) (after : SelectIntoContract.Created) :=
  after.tables.find? fun t => t.name == r.target.relation.name && t.schema == some (r.schema s)

inductive Result where
  | rejected (sqlstate : String)
  | created (after : SelectIntoContract.Created) (relation : CatalogTable)

/-- A symbolic pg_temp descriptor and a materialized view are registrations.
Only a physical ordinary table yields a reusable table catalog. -/
inductive Decision (s : Snapshot) (r : Request) (out : List OutputColumn) : Result → Prop where
  | excess (free : available s r = true) (length : out.length < r.aliases.length) :
      Decision s r out (.rejected "42601")
  | refused (arity : r.aliases.length ≤ out.length)
      (reason : SelectIntoContract.create s.tables s.names s.session r.target
        (renameOutput r.aliases out) = .error (.sql code))
      (priority : (code == "42701" && available s r ||
        (code == "42P07" || code == "42501") && MaterializationContract.storedColumnsOk r.aliases out) = true) :
      Decision s r out (.rejected code)
  | created (legal : MaterializationContract.storedColumnsOk r.aliases out = true)
      (creation : SelectIntoContract.create s.tables s.names s.session r.target
        (renameOutput r.aliases out) = .ok next)
      (post : TableNamespace.wellFormed next.after = true ∧ TableNamespace.compatible next.after next.tables = true)
      (target : installed s r next = some relation)
      (usable : physical r s = true → EnvironmentEvidence .basicV37 next.tables []) :
      Decision s r out (.created next relation)

private def decide? (s : Snapshot) (r : Request) (out : List OutputColumn) :
    Option {result // Decision s r out result} := do
  if arity : r.aliases.length ≤ out.length then
    match h : SelectIntoContract.create s.tables s.names s.session r.target (renameOutput r.aliases out) with
    | .error (.sql code) =>
      if ok : (code == "42701" && available s r ||
          (code == "42P07" || code == "42501") && MaterializationContract.storedColumnsOk r.aliases out) = true then
        return ⟨_,.refused arity h ok⟩
      none
    | .ok next =>
      if ok : MaterializationContract.storedColumnsOk r.aliases out = true ∧
          TableNamespace.wellFormed next.after = true ∧ TableNamespace.compatible next.after next.tables = true then
        let some ⟨_,found⟩ := (installed s r next).attach | none
        if ready : physical r s = true then
          let env ← (checkEnvironment .basicV37 next.tables []).toOption
          return ⟨_,.created ok.1 h ok.2 found (fun _ => env.down)⟩
        else
          return ⟨_,.created ok.1 h ok.2 found (fun impossible => False.elim (ready impossible))⟩
      none
    | _ => none
  else
    if free : available s r = true then
      return ⟨_,.excess free (Nat.lt_of_not_ge arity)⟩
    none

structure Certificate (schema : String) (stmt : Advanced.Statement) where
  request : Request
  written : request? stmt = some request
  snapshot : Snapshot
  decoded : snapshot? schema = some snapshot
  namespaceValid : ViewDefinitionContract.legal snapshot.names snapshot.session snapshot.tables = true
  options : allowed request snapshot = true
  environment : EnvironmentEvidence .basicV37 snapshot.catalog []
  output : List OutputColumn
  query : Projection snapshot.catalog request.query output
  storable : output.length ≤ 1600 ∧ MaterializationContract.exactStorage output = true
  result : Result
  proof : Decision snapshot request output result

def check? (schema : String) (stmt : Advanced.Statement) : Option (Certificate schema stmt) := do
  let some ⟨r,written⟩ := (request? stmt).attach | none
  let some ⟨s,decoded⟩ := (snapshot? schema).attach | none
  if ok : ViewDefinitionContract.legal s.names s.session s.tables = true ∧ allowed r s = true then
    let env ← (checkEnvironment .basicV37 s.catalog []).toOption
    let cols ← project? s.catalog r.query
    if valid : cols.val.length ≤ 1600 ∧ MaterializationContract.exactStorage cols.val = true then
      let verdict ← decide? s r cols.val
      return ⟨r,written,s,decoded,ok.1,ok.2,env.down,cols.val,cols.property,valid,verdict.val,verdict.property⟩
  none

structure Checked (schema source : String) where
  grammar : PostgresGrammar.Parsed source
  actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none
  statement : Advanced.Statement
  parsed : Advanced.parse source = .ok statement
  proof : Certificate schema statement

def parsePostgreSQL? (schema source : String) : Option (Checked schema source) := do
  let grammar ← (PostgresGrammar.parse source 1000000).toOption
  if actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none then
    match parsed : Advanced.parse source with
    | .ok stmt => return ⟨grammar,actions,stmt,parsed,← check? schema stmt⟩
    | _ => none
  else none

end SQLean.SuppliedTableAs
