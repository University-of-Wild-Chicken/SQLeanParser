import SQLean.SchemaJson
import SQLean.WindowContract.Checker

/-! PostgreSQL 16 uses a non-deferrable primary key of an ordinary table
to establish a functional dependency during GROUP BY analysis. An ordinary
unique key, even when non-null, is insufficient. Absent primary-key metadata
and absent constraint timing are distinct from explicit negative facts. -/
namespace SQLean.SuppliedWindow
open Advanced SelectContract WindowContract

def conditions := [
  "The supplied table is an ordinary base relation with its complete primary key and constraint timing.",
  "The window and comparison operators use the stock PostgreSQL 16.15 definitions."]

structure Primary where
  columns : List Name
  deferrable : Bool

/-- Require a primaryKey entry on the actual source table. A missing
entry is not evidence of absence. If the key is present, require its
constraint timing and check the key columns are declared non-null. -/
def primary? (schema : String) (table : CatalogTable) : Option Primary := do
  let json ← (Lean.Json.parse schema).toOption
  let fields ← json.getObj?.toOption
  guard (fields.size == 1)
  let rows ← (json.getObjVal? "tables" >>= Lean.Json.getArr?).toOption
  let [item] := rows.toList | none
  let columns ← (item.getObjVal? "columns" >>= Lean.Json.getArr?).toOption
  guard (columns.all fun c => (c.getObjVal? "primaryKey").toOption.isNone)
  let keys ← (item.getObjVal? "primaryKey" >>= Lean.Json.getArr?).toOption
  let names ← keys.toList.mapM (fun k => k.getStr?.toOption)
  guard (names == table.primaryKey && names.Nodup)
  let timing := (item.getObjVal? "primaryKeyDeferrable").toOption
  if names.isEmpty then
    guard timing.isNone
    return ⟨[],false⟩
  let flag ← timing
  guard (names.all fun n => table.columns.any (fun c => c.name == n && c.nullable == some false))
  return ⟨names,← flag.getBool?.toOption⟩

def Primary.covered (key : Primary) (groups : List WindowColumn) : Bool :=
  !key.deferrable && !key.columns.isEmpty && key.columns.all (fun n => groups.any (·.name == n))

/-- All ranking inputs and grouping columns resolve in one unrenamed
base relation. This rule is used only when a ranking input is absent
from the grouping columns themselves. -/
def candidate? (q : Advanced.Query) : Option RankingProjection := do
  let form ← rankingParts? q
  guard (!form.grouped && (form.source matches some (.table _ _ [] _)))
  return form

structure Derivation (schema : String) (q : Advanced.Query) (out : List OutputColumn) (accepted : Bool) : Prop where
  facts : ∃ table form key scope uses,
    Advanced.decodeCatalogJson schema = .ok [table] ∧ candidate? q = some form ∧
    primary? schema table = some key ∧
    SourceValid .basicV37 [table] [] [] form.source scope uses ∧
    KeysValid .basicV37 [table] [] scope form.groups ∧
    Valid .basicV37 [table] [] form.child out ∧ accepted = key.covered form.groups

structure Certificate (schema : String) (q : Advanced.Query) where
  output : List OutputColumn
  accepted : Bool
  checked : Derivation schema q output accepted

def check? (schema : String) (q : Advanced.Query) (fuel : Nat) : Option (Certificate schema q) := do
  match shape : candidate? q with
  | none => none
  | some form =>
    let .ok _ := RenderContract.inspectQuery q | none
    match decoded : Advanced.decodeCatalogJson schema with
    | .ok [table] =>
      match known : primary? schema table with
      | some key =>
        let src ← (checkSource fuel .basicV37 [table] [] [] form.source).toOption
        let groups ← (checkKeys .basicV37 [table] [] src.scope fuel form.groups).toOption
        let projected ← (WindowContract.check .basicV37 [table] [] form.child fuel).toOption
        return ⟨projected.output,key.covered form.groups,⟨table,form,key,_,_,decoded,shape,known,
          src.valid,groups.down,projected.valid,rfl⟩⟩
      | none => none
    | _ => none

end SQLean.SuppliedWindow
