import SQLean.DDLContract.StandalonePlacementSpec
import SQLean.DDLContract.IsolatedRegistration

namespace SQLean.DDLContract.StandalonePlacement
open Advanced SelectContract TableStorage
open Lean (Json toJson)

def conditions (c : CreateTable) :=
  let location := match c.schema with
    | some "pg_temp" => "The destination pg_temp resolves to this session's own temporary namespace."
    | some ns => "The named schema " ++ (toJson ns).compress ++ " exists and is the active creation schema."
    | none => if temporary c then "The destination is this session's own temporary namespace."
      else "The ordinary creation schema exists and is selected by the effective search path."
  [location ++ " It is empty, writable and visible. An explicitly qualified identity sequence names this same schema. All required privileges are available.",
   "PostgreSQL 16.15 stock types, functions, operators, casts, collations and operator classes apply. No additional objects or schema shadowing affect lookup. The default heap and tablespaces apply.",
   "This registration records the table and its dependencies before commit actions. Row operations, default evaluation, sequence values, concurrent changes, locks and hooks are external."]

private def independent (r : Stored) (t : CatalogTable) : Bool :=
  let p := r.properties
  p.bound.isNone && p.constraints.all (fun ct =>
    ct.kind == "p" || ct.kind == "u" || !(t.namedKeys.map Prod.fst).contains ct.name) &&
    p.attributes.all (fun a => a.generated.isEmpty ||
      (p.constraints.all (·.foreignKey.isNone) && !a.generated.head?.any (·.startsWith "tableoid") &&
        p.partition.all (fun (_,keys) => keys.all (fun k =>
          k.attnum != 0 && t.columns[k.attnum-1]?.any (·.name != a.column)))))

def certify? (c : CreateTable) : Option (Certificate c) := do
  if ok : eligible c then
    if site : permitted c then
      if ready : Ready c (names c) (storage c) then
        let .ok (.certified step) := TableStorage.analyze .basicV37 [] [] (names c) (storage c) c false | none
        match allocated : step.result.tables, placed : step.result.storage.stored with
        | [t],[r] =>
          guard (independent r t)
          if good : Registered c t r step.result.namespaceState then
            return ⟨ok,site,ready,step,t,r,allocated,placed,good⟩
          none
        | _,_ => none
      else none
    else none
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

theorem Report.noDefect (r : Report source c) : CreationPrerequisites.defect c = none := by
  cases h : CreationPrerequisites.defect c with
  | none => rfl
  | some issue => exact False.elim (excludesCertificate h ⟨r.proof.step⟩)

/-- Only a written schema is part of the public identity. The serial
default is described by its automatic sequence dependency. -/
def Certificate.display (a : Certificate c) : CatalogTable :=
  { a.table with
    schema := c.schema
    columns := a.table.columns.map fun col =>
      if a.row.properties.sequences.any (fun s => s.column == col.name && s.dependency == "a") then
        {col with defaultValue := none} else col }

/-- The only permitted foreign key target is this same registration.
Expose the same public schema on both the owner and the reference. -/
private def constraintJson (c : CreateTable) (ct : StoredConstraint) : Json :=
  match ct.foreignKey with
  | none => toJson ct
  | some f =>
    let target := Json.arr #[toJson c.schema,toJson f.target.2]
    (toJson ct).setObjVal! "foreignKey" ((toJson f).setObjVal! "target" target)

def Certificate.json (a : Certificate c) (render : CatalogTable → Json) : Json :=
  let p := a.row.properties
  let props := (toJson p).setObjVal! "constraints" (toJson (p.constraints.map (constraintJson c)))
  Json.mkObj [("table",render a.display),("persistence",toJson a.row.persistence),
    ("requiredSchema",toJson c.schema),("sessionTemporary",toJson (temporary c)),
    ("onCommit",toJson a.row.onCommit),("properties",props),
    ("rowType",toJson c.name),("arrayType",toJson ("_" ++ c.name)),
    ("relations",toJson (relationLabels a.table p))]

end SQLean.DDLContract.StandalonePlacement
