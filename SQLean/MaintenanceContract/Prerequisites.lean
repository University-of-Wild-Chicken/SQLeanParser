import SQLean.MaintenanceContract.Indexes

namespace SQLean.MaintenanceContract.Indexes.Prerequisites
open Advanced
open Lean (Json toJson)

def tag : Conflict → String
  | .tableName _ => "table_as_index"
  | .concurrentSystem => "concurrent_system"

def message : Conflict → String
  | .tableName _ => "An index cannot have its table's name in the same schema"
  | .concurrentSystem => "System catalogs cannot be reindexed concurrently"

structure Exclusion (cmd : IndexMaintenance) where
  why : Conflict
  identified : conflict cmd = some why
  impossible : ∀ s r phase, ¬ Nonempty (Certificate s r phase cmd)

def exclude? (cmd : IndexMaintenance) : Option (Exclusion cmd) :=
  match h : conflict cmd with
  | some why => some ⟨why,h,noCertificate h⟩
  | none => none

def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return (obj.get? "tables").any (·.getArr?.isOk) &&
    obj.toList.all (fun (k,v) => k == "tables" || (k == "rawModeVariables" && v == Json.arr #[]))

def conditions := [
  "Ordinary permanent tables and live indexes on PostgreSQL 16.15 with stable ownership and privilege facts. The effective namespace inventory covers every reachable relation and schema.",
  "Conflicting requests cannot select an index set. The first failure can depend on the target and transaction phase. Physical files and concurrent activity are external."]

private def refPath (r : ConstraintRef) := r.database.toList ++ r.schema.toList ++ [r.name]

private structure Request where
  operation : String
  target : String
  path : List String
  index : Option String
  topLevel : Bool
  requires : List String

private def selection (concurrently : Bool) : IndexMaintenance → Request
  | .cluster _ none => ⟨"cluster","all",[],none,true,["owned-clustered-indexes"]⟩
  | .cluster _ (some (r,i)) =>
    ⟨"cluster","table",refPath r,i,false,
      ["table-owner","clusterable-index",if i.isSome then "index-of-table" else "cluster-marker"]⟩
  | .reindex _ (.index r) => ⟨"reindex","index",refPath r,none,concurrently,["index-owner","valid-index"]⟩
  | .reindex _ (.table r) => ⟨"reindex","table",refPath r,none,concurrently,["table-owner","table-indexes"]⟩
  | .reindex _ (.schema n) => ⟨"reindex","schema",[n],none,true,["schema-owner","schema-indexes"]⟩
  | .reindex _ (.database system n) =>
    ⟨"reindex",if system then "system" else "database",n.toList,none,true,
      ["current-database","database-owner",if system then "system-indexes" else "database-indexes"]⟩

/-- Invalid option syntax remains in the earlier utility-option judgment.
A tablespace request also needs a separate placement policy. -/
def report? (cmd : IndexMaintenance) : Option Json := do
  let f ← match cmd with
    | .cluster opts _ => (flags true opts).toOption
    | .reindex opts _ => (flags false opts).toOption
  let r := selection f.concurrently cmd
  return Json.mkObj [("kind","index-maintenance-prerequisites"),("operation",toJson r.operation),
    ("targetKind",toJson r.target),("path",toJson r.path),("index",toJson r.index),
    ("concurrently",toJson f.concurrently),("verbose",toJson f.verbose),("topLevel",toJson r.topLevel),
    ("obligations",toJson (["privilegeState","indexMaintenance","transaction-phase"] ++ r.requires)),
    ("obstruction",toJson ((conflict cmd).map tag)),("conditions",toJson conditions)]

end SQLean.MaintenanceContract.Indexes.Prerequisites
