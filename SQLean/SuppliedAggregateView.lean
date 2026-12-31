import SQLean.AggregateContract.Checker
import SQLean.AdvancedParser
import SQLean.PostgresGrammar
import SQLean.PostgresGrammar.ReductionErrors
import SQLean.InitialCatalog.Relations
import SQLean.SuppliedAbsentCall
import SQLean.SystemAttributeContract.Spec
import SQLean.ViewDefinitionContract.Checker

/-! Ordinary views over grouped projections of a supplied public table.
The aggregate derivation uses the same public identities as a regular view.
Store its output through the view alias, collation and nullability rules. -/
namespace SQLean.SuppliedAggregateView
open Advanced SelectContract

def conditions := [
  "The supplied permanent public tables and named indexes give the complete ordinary relation inventory. The public creation namespace has no conflicting types, views or temporary objects.",
  "Stock PostgreSQL 16.15 pg_catalog precedes public. No additional routines, casts, operators or hooks change aggregate resolution or collation.",
  "The result describes view creation and stored attributes. Privileges, concurrent changes and later execution are external."]

private def ordinary (tables : Catalog) : Bool :=
  SystemAttributeContract.ordinary tables && tables.all fun t =>
    t.schema.getD "public" == "public" && !InitialCatalog.relationNames.contains t.name &&
    !InitialCatalog.catalogNames.contains t.name && t.columns.all (·.type.modifiers.isEmpty)

private def targetFree (tables : Catalog) (target : ViewContract.ViewName) : Bool :=
  target.schema == "public" && !InitialCatalog.relationNames.contains target.name &&
    !InitialCatalog.catalogNames.contains target.name && TableNamespace.idOK ("_" ++ target.name) &&
    tables.all (fun t => t.name != "_" ++ target.name && "_" ++ t.name != target.name)

private def grouped (q : Advanced.Query) : Bool := Id.run do
  let .select s := q.body | return false
  let some (.table n alias [] ns) := s.source | return false
  return ns.all (· == "public") && DDLContract.exactName n && alias.all DDLContract.exactName &&
    AggregateContract.handles q && !ViewContract.parameterized q

private def namespaceFor (tables : Catalog) :=
  ViewDefinitionContract.namespaceFor none tables [] {}

structure Certificate (schema : String) (cmd : ViewStatement) where
  tables : Catalog
  input : SuppliedAbsentCall.definitionInput schema = true
  decoded : Advanced.decodeCatalogJson schema = .ok tables
  physical : ordinary tables = true
  inventory : ViewContract.inventoryValid tables [] = true
  namespaceValid : ViewDefinitionContract.legal (namespaceFor tables) {} tables = true
  ns : Option Name
  name : Name
  aliases : List Name
  query : Advanced.Query
  written : cmd = .create ns name aliases query
  user : ViewContract.ordinaryName (ViewContract.target ns name) = true
  available : ViewContract.baseObject tables (ViewContract.target ns name) = false
  fresh : targetFree tables (ViewContract.target ns name) = true
  source : grouped query = true
  output : List OutputColumn
  aggregate : AggregateContract.Derivation .basicV37 (ViewContract.queryCatalog tables) [] query output []
  legal : ViewContract.ColumnsValid aliases output

def Certificate.columns (c : Certificate schema cmd) : List OutputColumn :=
  ViewContract.viewColumns c.aliases c.output

def Certificate.after (c : Certificate schema cmd) : ViewContract.Catalog :=
  [ViewContract.target c.ns c.name]

def check? (schema : String) (cmd : ViewStatement) : Option (Certificate schema cmd) := do
  match written : cmd, decoded : Advanced.decodeCatalogJson schema with
  | .create ns name aliases q, .ok ts =>
    if input : SuppliedAbsentCall.definitionInput schema = true ∧ ordinary ts = true ∧ ViewContract.inventoryValid ts [] = true ∧
        ViewDefinitionContract.legal (namespaceFor ts) {} ts = true then
      let target := ViewContract.target ns name
      if header : ViewContract.ordinaryName target = true ∧ ViewContract.baseObject ts target = false ∧
          targetFree ts target = true ∧ grouped q = true then
        let a ← (AggregateContract.analyze .basicV37 (ViewContract.queryCatalog ts) [] 1024 q).toOption
        if clean : a.uses = [] then
          if legal : ViewContract.ColumnsValid aliases a.output then
            return ⟨ts,input.1,decoded,input.2.1,input.2.2.1,input.2.2.2,ns,name,aliases,q,written,
              header.1,header.2.1,header.2.2.1,header.2.2.2,a.output,clean ▸ a.proof,legal⟩
    none
  | _,_ => none

/-- A successful source-level judgment retains the stored query and
the raw grammar actions for the same text. -/
structure Checked (schema source : String) where
  grammar : PostgresGrammar.Parsed source
  actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none
  command : ViewStatement
  parsed : Advanced.parse source = .ok (.view command)
  proof : Certificate schema command

def parsePostgreSQL? (schema source : String) : Option (Checked schema source) := do
  let grammar ← (PostgresGrammar.parse source 1000000).toOption
  if actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none then
    match parsed : Advanced.parse source with
    | .ok (.view cmd) => return ⟨grammar,actions,cmd,parsed,← check? schema cmd⟩
    | _ => none
  else none

end SQLean.SuppliedAggregateView
