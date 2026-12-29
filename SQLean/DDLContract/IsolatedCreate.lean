import SQLean.DDLContract.IsolatedCreateSpec
import SQLean.DDLContract.TableStorage
import SQLean.IndexContract.Lookup
import SQLean.InitialCatalog.Relations

namespace SQLean.DDLContract.IsolatedCreate
open Advanced SelectContract

def conditions := [
  "PostgreSQL 16.15 with one writable destination namespace, the session's own temporary namespace for TEMP and an ordinary creation schema otherwise. Required CREATE, TEMP and type privileges are available.",
  "The supplied standalone tables and all named key indexes are the complete relation inventory there. No other objects, shadowing, dependencies or type names interfere with row, array or index allocation.",
  "Stock types, default collations, heap, tablespaces and immediate B-tree keys apply. The result describes the catalog before ON COMMIT actions. Concurrent DDL, hooks, locks and execution are external."]

def certify? (tables : Catalog) (c : CreateTable) : Option (Certificate tables c) := do
  if ok : eligible tables c then
    let .ok before := checkEnvironment .basicV37 tables [] | none
    let .ok (.certified step) := TableStorage.analyze .basicV37 (qualified tables c) []
      (inventory tables c) (storage c) c false | none
    match allocated : step.result.tables.drop tables.length with
    | [t] =>
      if dest : t.schema = some (target c) ∧ t.name = c.name ∧ t.exposeUnqualified = true then
        if known : indexesKnown t then
          if aligned : (step.result.tables.take tables.length).map descriptor = tables.map descriptor ∧
              step.result.storage.stored.map attributes = [attributes (heap c)] then
            guard (step.result.storage.stored == [heap c])
            let .ok after := checkEnvironment .basicV37 (tables ++ [project t]) [] | none
            return ⟨ok,step,t,allocated,dest,known,aligned.1,aligned.2,
              ⟨before.down.wellFormed,before.down.collations,before.down.supported⟩,
              ⟨after.down.wellFormed,after.down.collations,after.down.supported⟩⟩
      none
    | _ => none
  else none

structure Report (source : String) (c : CreateTable) where
  tables : Catalog
  compact : IndexContract.Lookup.compact source = true
  decoded : (decodeCatalogJson source).toOption = some tables
  proof : Certificate tables c

def check? (source : String) (c : CreateTable) : Option (Report source c) := do
  if compact : IndexContract.Lookup.compact source then
    let ⟨ts,decoded⟩ ← (decodeCatalogJson source).toOption.attach
    let proof ← certify? ts c
    guard (proof.output.all fun t => !InitialCatalog.relationNames.contains t.name &&
      !t.name.startsWith "pg_")
    return ⟨ts,compact,decoded,proof⟩
  else none

end SQLean.DDLContract.IsolatedCreate
