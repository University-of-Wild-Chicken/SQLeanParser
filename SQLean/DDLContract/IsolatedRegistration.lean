import SQLean.InitialCatalog.Types
import SQLean.DDLContract.IsolatedRegistrationSpec
import SQLean.DDLContract.IsolatedCreate

namespace SQLean.DDLContract.IsolatedRegistration
open Advanced SelectContract TableStorage
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 with an empty writable destination namespace. TEMP uses the session's temporary namespace. Other declarations use an ordinary creation schema. Required privileges are available.",
  "No other relations, sequences, type names or shadowing interfere. An explicitly qualified identity sequence names the actual creation schema. Stock types, operators, functions, classes, collations and casts apply with the default heap and tablespaces.",
  "Registration describes the table, its indexes and owned sequences before transaction-end actions. Sequence values, rows, locks, hooks, concurrent DDL and execution are external."]

private def independent (r : Stored) (t : CatalogTable) : Bool :=
  let props := r.properties
  props.bound.isNone && props.constraints.all (fun x =>
    x.foreignKey.isNone && (x.kind != "c" || !(t.namedKeys.map Prod.fst).contains x.name)) &&
    props.attributes.all (fun a => a.generated.isEmpty ||
      (!a.generated.head?.any (·.startsWith "tableoid") &&
        props.partition.all (fun (_,keys) => keys.all (fun k =>
          k.attnum != 0 && t.columns[k.attnum-1]?.any (·.name != a.column)))))

def certify? (c : CreateTable) : Option (Certificate c) := do
  if eligible : eligible c then
    let .ok (.certified step) := TableStorage.analyze .basicV37 [] []
      (names c) (IsolatedCreate.storage c) c false | none
    match allocated : step.result.tables, placed : step.result.storage.stored with
    | [t],[r] =>
      guard (independent r t)
      let .ok _ := checkEnvironment .basicV37 [t] [] | none
      if good : Registered c t r step.result.namespaceState then
        return ⟨eligible,step,t,r,allocated,placed,good⟩
      none
    | _,_ => none
  else none

structure Report (source : String) (c : CreateTable) where
  compact : IndexContract.Lookup.compact source = true
  empty : decodeCatalogJson source = .ok []
  proof : Certificate c

def check? (source : String) (c : CreateTable) : Option (Report source c) := do
  guard (!InitialCatalog.relationNames.contains c.name &&
    !InitialCatalog.catalogNames.contains c.name && !InitialCatalog.catalogNames.contains ("_" ++ c.name))
  if compact : IndexContract.Lookup.compact source then
    match decoded : decodeCatalogJson source with
    | .ok [] => return ⟨compact,decoded,← certify? c⟩
    | _ => none
  else none

/-- No prior declaration refutation can be replaced by this report. -/
theorem Report.noDefect (r : Report source c) : CreationPrerequisites.defect c = none := by
  cases h : CreationPrerequisites.defect c with
  | none => rfl
  | some issue => exact False.elim (excludesCertificate h ⟨r.proof.storage⟩)

/-- A serial declaration installs nextval using the physical schema.
Expose the sequence dependency instead of exporting the model's label. -/
def Certificate.display (a : Certificate c) : CatalogTable :=
  {a.table with schema := none, columns := a.table.columns.map fun col =>
    if a.row.properties.sequences.any (fun s => s.column == col.name && s.dependency == "a") then
      {col with defaultValue := none} else col}

def Certificate.json (a : Certificate c) (render : CatalogTable → Json) : Json :=
  Json.mkObj [("table",render a.display),("persistence",toJson a.row.persistence),
    ("onCommit",toJson a.row.onCommit),("properties",toJson a.row.properties),
    ("rowType",toJson c.name),("arrayType",toJson ("_" ++ c.name)),
    ("relations",toJson (labels a.table a.row.properties))]

end SQLean.DDLContract.IsolatedRegistration
