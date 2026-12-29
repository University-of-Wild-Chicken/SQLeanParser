import SQLean.DDLContract.TableStorage
import SQLean.InitialCatalog.Relations

namespace SQLean.DDLContract.CopyRequirement
open Advanced SelectContract TableStorage

def conditions := [
  "tableNamespace lists every relation in the searched PostgreSQL 16.15 schemas, including views, foreign tables and standalone composites. The effective path includes implicit catalog and temporary schemas.",
  "Lookup is stable. Missing a required source excludes creation without selecting the first SQLSTATE."]

/-- An unguarded copy requires every source, in either the single-LIKE
notation or a list of table elements. The search path and namespace are
fixed while storage, privileges and column inventories may vary. -/
structure Missing (s : TableNamespace.State) (c : CreateTable) where
  ref : TableDefinitionRef
  required : ref ∈ copyRequests c
  absent : refId s.relations s.searchPath ref = none

def Missing.path (m : Missing s c) := m.ref.schema.toList ++ [m.ref.name]

theorem Missing.excludes (m : Missing s c) :
    ¬ Nonempty (TableStorage.Certificate p tables ps s st c) := by
  rintro ⟨cert⟩
  have found := List.all_eq_true.mp cert.copied m.ref m.required
  rw [m.absent] at found
  contradiction

theorem Missing.unguarded (m : Missing s c) : c.ifNotExists = false := by
  have h := m.required
  cases e : c.ifNotExists with
  | true => simp [copyRequests,e] at h
  | false => rfl

def check? (profile : Profile) (tables : Catalog) (s : TableNamespace.State)
    (c : CreateTable) (source : String) : Option (Missing s c) := do
  guard (!(copyRequests c).isEmpty)
  let obj ← (Lean.Json.parse source >>= Lean.Json.getObj?).toOption
  guard (obj.contains "tables" && obj.contains "tableNamespace" &&
    obj.toList.all (fun (k,v) => ["tables","tableNamespace"].contains k ||
      (k == "rawModeVariables" && v == Lean.Json.arr #[])))
  guard (TableNamespace.wellFormed s && TableNamespace.compatible s tables &&
    s.searchPath.contains "pg_catalog" && !s.searchPath.contains "pg_temp" &&
    (ConstraintActions.table c).isNone)
  let .ok _ := checkEnvironment profile tables [] | none
  (copyRequests c).attach.findSome? fun ⟨ref,required⟩ =>
    if exactName ref.name && !ref.name.startsWith "pg_" &&
        !InitialCatalog.relationNames.contains ref.name &&
        ref.schema.all (fun k => s.namespaces.contains k && !k.startsWith "pg_" && k != "information_schema") then
      match absent : refId s.relations s.searchPath ref with
      | none => some ⟨ref,required,absent⟩
      | some _ => none
    else none

end SQLean.DDLContract.CopyRequirement
