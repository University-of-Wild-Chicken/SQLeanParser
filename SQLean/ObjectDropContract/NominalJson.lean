import SQLean.ObjectDropContract.Nominal
import SQLean.NominalContract.Checker
import SQLean.ObjectDropContract.Checker
import SQLean.InitialCatalog.Types
import SQLean.SchemaJson

namespace SQLean.ObjectDropContract.Nominal
open Advanced
open Lean (Json toJson)

def stock := InitialCatalog.catalogNames ++ InitialCatalog.informationSchemaNames

abbrev Decision (s : NominalContract.Snapshot) (ts : Catalog) (cmd : ObjectRemoval) :=
  Judgment s stock ts cmd

private def extract : (targets : List RoutineTargetType) →
    Option {rs : List Ref // targets = rs.map fun r => .named (simple r)}
  | [] => some ⟨[],rfl⟩
  | .named ⟨⟨.named ns n,[]⟩,false,false,[]⟩ :: rest => do
    let ⟨rs,ok⟩ ← extract rest
    return ⟨(ns,n) :: rs,by rw [ok]; rfl⟩
  | _ => none

def inspectSnapshot? (s : NominalContract.Snapshot) (ts : Catalog) (cmd : ObjectRemoval) :
    Option (Decision s ts cmd) := do
  match shape : cmd.targets with
  | .types domain targets =>
    let ⟨refs,spelling⟩ ← extract targets
    guard (s.database.all NominalContract.nameOK)
    if good : NominalContract.WellFormed s then
      if nonempty : refs ≠ [] then
        if free : refs.all (absent s stock ts) then
          return ⟨good,domain,refs,by
            cases cmd
            simp only at shape
            rw [shape,spelling]
            rfl,nonempty,List.all_eq_true.mp free⟩
    none
  | _ => none

def conditions := [
  "The effective PostgreSQL type search path includes every visible namespace. Each qualified schema is accessible on that path.",
  "Closed namespaces include every non-stock type, including implicit arrays, domain and relation row types. The installed names and schema permissions are stable during lookup.",
  "A writable statement runs without intervening hooks or catalog changes. No dependency graph is needed when all targets are missing."]

structure Checked (source : String) (cmd : ObjectRemoval) where
  snapshot : NominalContract.Snapshot
  tables : Catalog
  inventory : NominalContract.decode? source = .ok (some snapshot)
  relations : Advanced.decodeCatalogJson source = .ok tables
  decision : Decision snapshot tables cmd

def Checked.paths (proof : Checked source cmd) := proof.decision.paths

private def accepted (env : Json) : Option Unit := do
  let obj ← env.getObj?.toOption
  let registry := Json.mkObj [("searchPath",toJson ["public"]),("definitions",Json.arr #[])]
  guard (obj.toList.all (fun (k,v) => k == "tables" || k == "typeCatalog" ||
    (k == "rawModeVariables" && v == Json.arr #[]) || (k == "routineRegistry" && v == registry)))
  let types ← obj.get? "typeCatalog"
  let keys ← types.getObj?.toOption
  guard (keys.toList.all (fun p =>
    ["searchPath","closedNamespaces","enums","relations","otherTypes","creationSchema","database"].contains p.1))

def inspect? (source : String) (cmd : ObjectRemoval) : Option (Checked source cmd) := do
  guard (cmd.targets matches .types ..)
  accepted (← (Json.parse source).toOption)
  match inventory : NominalContract.decode? source, relations : Advanced.decodeCatalogJson source with
  | .ok (some snap), .ok ts =>
    return ⟨snap,ts,inventory,relations,← inspectSnapshot? snap ts cmd⟩
  | _,_ => none

def Checked.json (proof : Checked source cmd) : Json :=
  let fields : List (String × Json) := [
    ("resolution",toJson "closed-types"),("obligations",Json.arr #[]),
    ("status",toJson (if cmd.ifExists then "valid" else "invalid")),
    ("conditions",toJson conditions),("typePaths",toJson proof.paths),("absentPaths",toJson proof.paths)]
  fields.foldl (fun o f => o.setObjVal! f.1 f.2) (requirements cmd)

end SQLean.ObjectDropContract.Nominal
