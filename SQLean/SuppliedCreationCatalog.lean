import SQLean.SuppliedView

/-! Ordinary, public tables for conditional creation. A compact table
list and a verified empty routine registry have the same interpretation
here. Richer catalogs need their own namespace and privilege checks. -/
namespace SQLean.SuppliedCreationCatalog
open Advanced

structure Snapshot where
  tables : Advanced.Catalog

def Snapshot.catalog (s : Snapshot) := ViewContract.queryCatalog s.tables

/-- Indexes occupy relation names but do not have composite row types.
The namespace check rejects conflicting or truncated array names. -/
def Snapshot.names (s : Snapshot) : TableNamespace.State :=
  let ns := ViewDefinitionContract.defaultNamespace s.tables [] "pg_temp"
  {ns with types := s.tables.flatMap fun t => [("public",t.name),("public","_" ++ t.name)]}

def snapshot? (schema : String) : Option Snapshot := do
  guard (SuppliedAbsentCall.definitionInput schema)
  let ts ← (Advanced.decodeCatalogJson schema).toOption
  guard (SuppliedView.ordinary ts && ViewContract.inventoryValid ts [] && DDLContract.isolatedTables ts)
  return ⟨ts⟩

end SQLean.SuppliedCreationCatalog
