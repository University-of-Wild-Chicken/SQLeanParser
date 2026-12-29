import SQLean.SelectContract.ObligationLookup
import SQLean.SelectContract.ScopedLookup
import SQLean.SelectContract.DependencyLookup
import SQLean.SuppliedAnalysis
import SQLean.SuppliedScopes
import SQLean.SuppliedBoundary
import SQLean.PrivilegeCall.Checker

namespace SQLean.SelectContract.JointLookup
open Advanced
open Lean (Json toJson)

def profileName := "sqlean-pg16-joint-select-v0.1"

/-- The projection exposes exactly the original table component. It is
available only when both supplied namespaces close on pg_catalog and
public and neither registry contributes a non-stock identity. -/
structure Projection (src : String) where
  catalogs : RequirementLookup.Catalogs src
  absent : catalogs.registry.definitions = [] ∧ catalogs.snapshot.enums = [] ∧
    catalogs.snapshot.otherTypes = [] ∧ catalogs.snapshot.relations = []
  tables : String
  same : Advanced.decodeCatalogJson tables = Advanced.decodeCatalogJson src
  compact : IndexContract.Lookup.compact tables = true
  environment : EnvironmentEvidence .basicV37 [] []

theorem Projection.empty (p : Projection src) : Advanced.decodeCatalogJson p.tables = .ok [] :=
  p.same.trans p.catalogs.tables

private def project? (src : String) : Option (Projection src) := do
  let c ← RequirementLookup.catalogs? src
  let tableData ← (Json.parse src >>= (·.getObjVal? "tables")).toOption
  let tables := (Json.mkObj [("tables",tableData)]).compress
  let .ok env := checkEnvironment .basicV37 [] [] | none
  if h : c.registry.definitions = [] ∧ c.snapshot.enums = [] ∧
      c.snapshot.otherTypes = [] ∧ c.snapshot.relations = [] then
    if compact : IndexContract.Lookup.compact tables then
      match same : Advanced.decodeCatalogJson tables with
      | .ok [] => return ⟨c,h,tables,same.trans c.tables.symm,compact,env.down⟩
      | _ => none
  none

inductive Evidence (p : Projection src) : Advanced.Statement → Type where
  | analysis (r : SuppliedAnalysis.Result) (h : SuppliedAnalysis.Statement [] (.query q) r) :
      Evidence p (.query q)
  | scopes (r : LateralContract.Result) (h : SuppliedScopes.Statement [] (.query q) r) :
      Evidence p (.query q)
  | privilege (cert : PrivilegeCall.Certificate (.query q)) (empty : cert.tables = []) :
      Evidence p (.query q)
  | boundary (cert : SuppliedBoundary.Certificate p.tables q) : Evidence p (.query q)
  | stock (cert : StockCallLookup.Projection p.tables q) : Evidence p (.query q)
  | oid (cert : ObligationLookup.Projected q) : Evidence p (.query q)
  | dependency (miss : DependencyLookup.Refutation p.tables (.query q)) : Evidence p (.query q)
  | scoped (miss : ScopedLookup.Refutation p.tables [] (.query q)) : Evidence p (.query q)
  | recursive (cert : RequiredCallLookup.Recursive p.tables q) : Evidence p (.query q)
  | collation (cert : RequirementLookup.Conflict p.tables q) : Evidence p (.query q)
  | mutation (cert : RequirementLookup.RecursiveMutation p.tables t) : Evidence p (.mutationTree t)
  | write (cert : ScopedLookup.WriteRefusal p.tables cmd) : Evidence p (.withStatement cmd)

structure Certificate (src : String) (s : Advanced.Statement) where
  projection : Projection src
  witness : Evidence projection s

private def query? (p : Projection src) (q : Advanced.Query) (code : String) :
    Option (Evidence p (.query q)) := do
  if SuppliedScopes.applies (.query q) code then
    if let some c := SuppliedScopes.analyze? [] (.query q) then return .scopes c.val c.property
  if ["function_signature","cast_type"].contains code then
    if let some c := PrivilegeCall.check? p.tables (.query q) then
      if empty : c.tables = [] then return .privilege c empty
  if SuppliedAnalysis.applies code then
    if let some c := SuppliedAnalysis.analyze? [] (.query q) then return .analysis c.val c.property
  if ["subscript_dimensions","geometric_input","unknown_string_context"].contains code then
    if let some c := SuppliedBoundary.check? p.tables q then return .boundary c
  if ["function_signature","table_function_descriptor"].contains code then
    if let some c := StockCallLookup.project? p.tables q then return .stock c
  if let some c := ObligationLookup.project? q then return .oid c
  if let some c := RequiredCallLookup.recursive? p.tables q then return .recursive c
  if let some c := RequirementLookup.conflict? p.tables q then return .collation c
  if let some c := DependencyLookup.scan p.tables 1024 (.query q) then return .dependency c
  return .scoped (← ScopedLookup.scan p.tables 1024 [] (.query q))

def check? (src : String) (code : String) (s : Advanced.Statement) : Option (Certificate src s) := do
  let p ← project? src
  match shape : s with
  | .query q => return ⟨p,shape.symm ▸ (← query? p q code)⟩
  | .withStatement cmd => return ⟨p,shape.symm ▸ Evidence.write (← ScopedLookup.write? p.tables cmd)⟩
  | .mutationTree tree => return ⟨p,shape.symm ▸ Evidence.mutation (← RequirementLookup.mutation? p.tables tree)⟩
  | _ => none

inductive Decision where
  | valid (columns : List OutputColumn)
  | invalid (code detail : String)

structure Summary where
  decision : Decision
  basis : String
  conditions : List String
  details : List (String × Json) := []

private def success (basis : String) (conditions : List String) (cols : List OutputColumn)
    (fields : List (String × Json) := []) : Summary := ⟨.valid cols,basis,conditions,fields⟩

private def failure (basis : String) (conditions : List String) (code message : String)
    (fields : List (String × Json) := []) : Summary := ⟨.invalid code message,basis,conditions,fields⟩

def summary {p : Projection src} : Evidence p s → Option Summary
  | .analysis out _ =>
    let ok := fun cols extra => success SuppliedAnalysis.profileName SuppliedAnalysis.conditions cols extra
    match out with
    | .projected cols => some (ok cols [])
    | .call cols oid many => some (ok cols [("procedureOid",toJson oid),("returnsSet",toJson many)])
    | .rejected state detail => some (failure SuppliedAnalysis.profileName SuppliedAnalysis.conditions
        ("postgresql." ++ state) detail)
    | _ => none
  | .scopes out _ =>
    match out with
    | .projected cols => some (success SuppliedScopes.profileName SuppliedScopes.conditions cols)
    | .rejected e => some (failure SuppliedScopes.profileName SuppliedScopes.conditions
        ("postgresql." ++ e.sqlstate) e.detail)
    | _ => none
  | .privilege c _ =>
    match c.signature with
    | some sig => some (success PrivilegeCall.profileName PrivilegeCall.conditions
        [⟨c.site.outputName,⟨.bool,true⟩,none⟩] [("procedureOid",toJson sig.procedure),
          ("returnsSet",toJson false),("argumentTypeOids",toJson (sig.parameters.map PrivilegeCall.Target.oidNumber))])
    | none => some (failure PrivilegeCall.profileName PrivilegeCall.conditions "postgresql.42883"
        "No visible privilege inquiry accepts these argument types")
  | .boundary c =>
    let conditions := SuppliedBoundary.conditions c.registry
    match c.decision with
    | .project cols => some (success SuppliedBoundary.profileName conditions cols)
    | .reject state => some (failure SuppliedBoundary.profileName conditions ("postgresql." ++ state)
        (SuppliedBoundary.message state))
  | .stock c => some (success StockCallLookup.profileName StockCallLookup.projectConditions [c.column]
      [("stockFunction",toJson c.name)])
  | .oid c => some (success ObligationLookup.profileName ObligationLookup.conditions c.columns
      [("procedureOid",toJson c.procedure)])
  | .dependency c => some (failure DependencyLookup.profileName c.conditions c.code
      "A relation required during SELECT analysis is absent" [("staticContract",c.json)])
  | .scoped c => some (failure ScopedLookup.profileName c.conditions c.code
      "A required relation cannot be bound during SELECT analysis" [("staticContract",c.json)])
  | .write c => some (failure ScopedLookup.profileName ScopedLookup.writeConditions ScopedLookup.writeCode
      "The target of a writable CTE is absent" [("staticContract",c.json)])
  | .recursive c =>
    match c.result with
    | .forward a b cols _ => some (success RequiredCallLookup.profileName RequiredCallLookup.forwardConditions cols
        [("analysisOrder",toJson [a,b])])
    | .cycle a b _ => some (failure RequiredCallLookup.profileName [] "select.cte_cycle"
        "Two recursive WITH definitions require each other" [("bindings",toJson [a,b])])
    | .count n _ => some (failure RequiredCallLookup.profileName [] "select.recursive_count"
        "A recursive term cannot aggregate its own reference" [("binding",toJson n)])
  | .collation c => some (failure RequirementLookup.profileName [] "select.recursive_collation"
      "The recursive arm conflicts with the seed collation" [("collations",toJson [c.left,c.right])])
  | .mutation c => some (failure RequirementLookup.profileName [] "select.recursive_write"
      "A data-modifying WITH definition cannot read itself" [("binding",toJson c.name)])

def conditions := [
  "The complete visible routine and type catalogs have no non-stock entries. The unmodified pg_catalog precedes public on both effective paths. The table projection is identical to the supplied table list."]

end SQLean.SelectContract.JointLookup
