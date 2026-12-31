import SQLean.SuppliedView

/-! Ordinary views over grouped projections of a supplied public table.
The aggregate derivation uses the same public identities as a regular view.
Store its output through the view alias, collation and nullability rules. -/
namespace SQLean.SuppliedAggregateView
open Advanced SelectContract

def conditions := [
  "The supplied permanent public tables and named indexes give the complete ordinary relation inventory. The public creation namespace has no conflicting types, views or temporary objects.",
  "Stock PostgreSQL 16.15 pg_catalog precedes public. No additional routines, casts, operators or hooks change aggregate resolution or collation.",
  "The result describes view creation and stored attributes. Privileges, concurrent changes and later execution are external."]

private def grouped (q : Advanced.Query) : Bool := Id.run do
  let .select s := q.body | return false
  let some (.table n alias [] ns) := s.source | return false
  return ns.all (· == "public") && DDLContract.exactName n && alias.all DDLContract.exactName &&
    AggregateContract.handles q && !ViewContract.parameterized q

structure Certificate (schema : String) (cmd : ViewStatement) where
  tables : Catalog
  decoded : Advanced.decodeCatalogJson schema = .ok tables
  ns : Option Name
  name : Name
  aliases : List Name
  query : Advanced.Query
  written : cmd = .create ns name aliases query
  header : SuppliedView.Header schema tables (ViewContract.target ns name)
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
    if ok : SuppliedView.Header schema ts (ViewContract.target ns name) ∧ grouped q = true then
      let a ← (AggregateContract.analyze .basicV37 (ViewContract.queryCatalog ts) [] 1024 q).toOption
      if clean : a.uses = [] then
        if legal : ViewContract.ColumnsValid aliases a.output then
          return ⟨ts,decoded,ns,name,aliases,q,written,ok.1,ok.2,a.output,clean ▸ a.proof,legal⟩
    none
  | _,_ => none

abbrev Checked (schema : String) := SuppliedView.Checked (Certificate schema)

def parsePostgreSQL? (schema source : String) : Option (Checked schema source) :=
  SuppliedView.parsePostgreSQL? (check? schema) source

end SQLean.SuppliedAggregateView
