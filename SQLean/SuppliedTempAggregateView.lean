import SQLean.DDLContract.SchemaCreate
import SQLean.InitialCatalog.Relations
import SQLean.PostgresGrammar
import SQLean.PostgresGrammar.ReductionErrors
import SQLean.SuppliedAbsentCall
import SQLean.SuppliedAggregateLevels
import SQLean.SystemAttributeContract.Spec
import SQLean.ViewDefinitionContract.Checker
import SQLean.ViewDefinitionContract.Json

/-! A temporary view can store arithmetic over aggregate scalar subqueries.
The child sees the same namespace as the definition. CREATE OR REPLACE
checks the prior view's ownership and stored attributes before reporting
whether that object is replaced. -/
namespace SQLean.SuppliedTempAggregateView
open Advanced SelectContract

def conditions := SuppliedAggregateLevels.conditions ++ [
  "The supplied namespace, temporary privilege and prior view descriptors describe this session. The default inventory uses public and an empty temporary schema with permission to create temporary views.",
  "Only the declared objects occupy the target namespace. The role can read the source tables. Active users, hooks, event triggers and concurrent changes are external."]

structure Snapshot where
  tables : Catalog
  ns : TableNamespace.State
  state : ViewDefinitionContract.State

def Snapshot.catalog (s : Snapshot) :=
  ViewDefinitionContract.queryCatalog s.ns s.state s.tables

/-- Decode the view and namespace records separately. The remaining
fields must describe ordinary tables with stock routine lookup. -/
def snapshot? (schema : String) : Option Snapshot := do
  let fields ← (Lean.Json.parse schema >>= Lean.Json.getObj?).toOption
  let details ← (ViewDefinitionContract.decode schema).toOption
  let ns ← (DDLContract.SchemaCreate.decode schema).toOption
  guard (ns.isNone || details.isSome)
  let input := (Lean.Json.obj ((fields.erase "viewDefinitions").erase "tableNamespace")).compress
  guard (SuppliedAbsentCall.definitionInput input)
  let tables ← (Advanced.decodeCatalogJson schema).toOption
  let state := details.getD {}
  return ⟨tables,ViewDefinitionContract.namespaceFor ns tables [] state,state⟩

private def ordinary (s : Snapshot) : Bool :=
  let tmp := s.state.temporarySchema
  let path := s.ns.searchPath
  (tmp == "pg_temp" || (tmp.startsWith "pg_temp_" && (tmp.drop 8).toString.toNat?.any (· > 0))) &&
    (path == [tmp,"public"] || path == [tmp,"pg_catalog","public"]) &&
    SystemAttributeContract.ordinary s.tables && ViewContract.inventoryValid s.tables [] &&
    s.tables.all (fun t => t.schema.getD "public" == "public" &&
      !InitialCatalog.relationNames.contains t.name && !InitialCatalog.catalogNames.contains t.name &&
      t.columns.all (·.type.modifiers.isEmpty)) &&
    s.state.views.all (fun v => (v.schema == tmp || v.schema == "public") &&
      s.ns.types.contains (v.schema,v.name))

/-- A scalar child selects a single aggregate from an actual supplied
base table. A visible temporary object cannot stand in for that table. -/
private def child (s : Snapshot) (q : Advanced.Query) : Bool := Id.run do
  let ⟨.select ⟨[.expression e _],some (.table n alias [] ns),none,[],none,false,[]⟩,
    [],false,[],none,none,[],false⟩ := q | return false
  unless ns.all (· == "public") && alias.all DDLContract.exactName &&
      s.tables.any (·.name == n) && TableNamespace.visible s.ns "public" n do return false
  return match e with
    | .countAll | .aggregate _ (.column ..) _ => true
    | .call ["pg_catalog",f] [.column ..] => ["min","max","avg","count","sum"].contains f
    | _ => false

private def scalar (s : Snapshot) : Advanced.Expr → Bool
  | .literal (.int _) => true
  | .scalarQuery q => child s q
  | .binary op x y => AggregateContract.numericOperation op && scalar s x && scalar s y
  | _ => false

private def projection (s : Snapshot) (q : Advanced.Query) : Bool := Id.run do
  let ⟨.select ⟨items,none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | return false
  return items.all fun item => match item with
    | .expression e _ => scalar s e
    | _ => false

private def target (s : Snapshot) (d : ViewDefinition) : Bool :=
  let tmp := s.state.temporarySchema
  d.schema.all (fun n => n == "pg_temp" || n == tmp) &&
    !d.name.startsWith "_" && TableNamespace.idOK ("_" ++ d.name) &&
    (s.ns.relations.contains (tmp,d.name) || !s.ns.types.contains (tmp,"_" ++ d.name))

structure Certificate (schema : String) (d : ViewDefinition) where
  snapshot : Snapshot
  supplied : snapshot? schema = some snapshot
  ordinaryInput : ordinary snapshot = true
  inventory : ViewDefinitionContract.legal snapshot.ns snapshot.state snapshot.tables = true
  temporary : d.persistence = .temporary
  plain : d.recursive = false ∧ d.into = none ∧ d.options = [] ∧ d.checkOption = none
  destination : target snapshot d = true
  shape : projection snapshot d.query = true
  environment : EnvironmentEvidence .basicV37 snapshot.catalog []
  result : SuppliedAggregateLevels.Rows
  analyzed : SuppliedAggregateLevels.rows? snapshot.catalog 33 {} [] d.query = some result
  grouped : result.uses.clean = true ∧ result.uses.hasAggregate = true ∧ result.uses.hasTable = true
  legal : ViewContract.ColumnsValid d.aliases result.columns
  id : Name × Name
  found : ViewDefinitionContract.address snapshot.ns snapshot.state snapshot.catalog d = .ok id
  identity : id = (snapshot.state.temporarySchema,d.name)
  replaced : Bool
  previous : ViewDefinitionContract.replacement snapshot.ns snapshot.state id d.replace
    (ViewContract.viewColumns d.aliases result.columns) = .ok replaced
  options : List (Name × String)
  settings : ViewDefinitionContract.reloptions d = .ok options

def Certificate.columns (c : Certificate schema d) :=
  ViewContract.viewColumns d.aliases c.result.columns

/-- The reported attributes come from the query written in this definition,
after checking aggregate ownership and applying the view's column aliases. -/
theorem Certificate.derivation (c : Certificate schema d) :
    ∃ a : SuppliedAggregateLevels.Derivation c.snapshot.catalog
        (SuppliedAggregateLevels.rows? c.snapshot.catalog 32) {} [] d.query,
      a.result.uses.clean = true ∧ a.result.uses.hasAggregate = true ∧
      a.result.uses.hasTable = true ∧ c.columns = ViewContract.viewColumns d.aliases a.result.columns := by
  obtain ⟨a,h⟩ := SuppliedAggregateLevels.rows_derived (k := 32) c.analyzed
  exact ⟨a,by rw [h]; exact ⟨c.grouped.1,c.grouped.2.1,c.grouped.2.2,rfl⟩⟩

def check? (schema : String) (d : ViewDefinition) : Option (Certificate schema d) := do
  let some ⟨s,supplied⟩ := (snapshot? schema).attach | none
  if header : d.persistence = .temporary ∧ d.recursive = false ∧ d.into = none ∧
      d.options = [] ∧ d.checkOption = none then
    if valid : ordinary s = true ∧ ViewDefinitionContract.legal s.ns s.state s.tables = true ∧
        target s d = true ∧ projection s d.query = true then
      let .ok _ := RenderContract.inspectQuery d.query | none
      let env ← (checkEnvironment .basicV37 s.catalog []).toOption
      let some ⟨r,analysis⟩ := (SuppliedAggregateLevels.rows? s.catalog 33 {} [] d.query).attach | none
      if grouped : r.uses.clean = true ∧ r.uses.hasAggregate = true ∧ r.uses.hasTable = true then
        if cols : ViewContract.ColumnsValid d.aliases r.columns then
          match found : ViewDefinitionContract.address s.ns s.state s.catalog d with
          | .ok id =>
            if same : id = (s.state.temporarySchema,d.name) then
              let stored := ViewContract.viewColumns d.aliases r.columns
              match previous : ViewDefinitionContract.replacement s.ns s.state id d.replace stored,
                  options : ViewDefinitionContract.reloptions d with
              | .ok replaced, .ok opts =>
                return ⟨s,supplied,valid.1,valid.2.1,header.1,header.2,valid.2.2.1,valid.2.2.2,
                  env.down,r,analysis,grouped,cols,id,found,same,replaced,previous,opts,options⟩
              | _,_ => none
            none
          | _ => none
  none

structure Checked (schema source : String) where
  grammar : PostgresGrammar.Parsed source
  actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none
  definition : ViewDefinition
  parsed : Advanced.parse source = .ok (.view (.define definition))
  proof : Certificate schema definition

def parsePostgreSQL? (schema source : String) : Option (Checked schema source) := do
  let grammar ← (PostgresGrammar.parse source 1000000).toOption
  if actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none then
    match parsed : Advanced.parse source with
    | .ok (.view (.define d)) => return ⟨grammar,actions,d,parsed,← check? schema d⟩
    | _ => none
  else none

end SQLean.SuppliedTempAggregateView
