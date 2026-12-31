import SQLean.ExplainContract
import SQLean.SuppliedInformation
import SQLean.SuppliedCompositeScopes
import SQLean.SuppliedNestedScopes
import SQLean.SuppliedSetTargets
import SQLean.SuppliedLateralSeries
import SQLean.SuppliedRowAggregates
import SQLean.SuppliedAggregateLevels
import SQLean.SuppliedGroupExpressions
import SQLean.SuppliedWindowExpressions
import SQLean.SuppliedRelationInputs

/-! EXPLAIN reuses a concrete analysis of its query child. It returns
the plan descriptor, independent of the number and types of target items. -/
namespace SQLean.SuppliedExplain
open Advanced SelectContract

abbrev Q := Advanced.Query

structure Result where
  profile : String
  conditions : List String
  issue : Option Diagnostic

/-- A rule must return an actual certificate for this query and
this supplied catalog. Keep the child's diagnostic on refutation. -/
inductive Analysis (schema : String) (q : Q) : Result → Prop where
  | windowExpressions (run : SuppliedWindowExpressions.check? schema q = some c) :
      Analysis schema q ⟨SuppliedWindowExpressions.profileName,SuppliedWindowExpressions.conditions,c.issue⟩
  | groupExpressions (run : SuppliedGroupExpressions.check? schema q = some c) :
      Analysis schema q ⟨SuppliedGroupExpressions.profileName,SuppliedGroupExpressions.conditions,c.issue⟩
  | relation (run : SuppliedRelation.check? schema q = some c) :
      Analysis schema q ⟨SuppliedRelation.profileName,SuppliedRelation.conditions,c.issue⟩
  | aggregateLevels (run : SuppliedAggregateLevels.check? schema q = some c) :
      Analysis schema q ⟨SuppliedAggregateLevels.profileName,SuppliedAggregateLevels.conditions,c.issue⟩
  | rowAggregates (run : SuppliedRowAggregates.check? schema q = some c) :
      Analysis schema q ⟨SuppliedRowAggregates.profileName,SuppliedRowAggregates.conditions,c.issue⟩
  | nestedScopes (run : SuppliedNestedScopes.check? schema q = some c) :
      Analysis schema q ⟨SuppliedNestedScopes.profileName,SuppliedNestedScopes.conditions,c.issue⟩
  | lateralSeries (run : SuppliedLateralSeries.check? schema q = some c) :
      Analysis schema q ⟨SuppliedLateralSeries.profileName,SuppliedLateralSeries.conditions,c.issue⟩
  | setTargets (run : SuppliedSetTargets.check? schema q = some c) :
      Analysis schema q ⟨SuppliedSetTargets.profileName,SuppliedSetTargets.conditions,none⟩
  | compositeScopes (run : SuppliedCompositeScopes.check? schema q = some c) :
      Analysis schema q ⟨SuppliedCompositeScopes.profileName,SuppliedCompositeScopes.conditions,c.issue⟩
  | information (run : SuppliedInformation.check? schema q = some c) :
      Analysis schema q ⟨InitialCatalog.SystemRelations.profileName,SuppliedInformation.conditions,none⟩
  | missing (r : DependencyLookup.Refutation schema (.query q)) :
      Analysis schema q ⟨DependencyLookup.profileName,r.conditions,
        some ⟨r.code,"A relation required during SELECT analysis is absent"⟩⟩

private def analyze (schema : String) (q : Q) : Option {r // Analysis schema q r} := do
  guard (PLpgSQL.LocalValue.tablesOnly schema)
  let ts ← (Advanced.decodeCatalogJson schema).toOption
  guard (!ts.isEmpty)
  match h : SuppliedWindowExpressions.check? schema q with
  | some _ => return ⟨_,.windowExpressions h⟩
  | none => pure ()
  match h : SuppliedGroupExpressions.check? schema q with
  | some _ => return ⟨_,.groupExpressions h⟩
  | none => pure ()
  match h : SuppliedRelation.check? schema q with
  | some _ => return ⟨_,.relation h⟩
  | none => pure ()
  match h : SuppliedAggregateLevels.check? schema q with
  | some _ => return ⟨_,.aggregateLevels h⟩
  | none => pure ()
  match h : SuppliedRowAggregates.check? schema q with
  | some _ => return ⟨_,.rowAggregates h⟩
  | none => pure ()
  match h : SuppliedNestedScopes.check? schema q with
  | some _ => return ⟨_,.nestedScopes h⟩
  | none => pure ()
  match h : SuppliedCompositeScopes.check? schema q with
  | some _ => return ⟨_,.compositeScopes h⟩
  | none => pure ()
  match h : SuppliedLateralSeries.check? schema q with
  | some _ => return ⟨_,.lateralSeries h⟩
  | none => pure ()
  match h : SuppliedSetTargets.check? schema q with
  | some _ => return ⟨_,.setTargets h⟩
  | none => pure ()
  match h : SuppliedInformation.check? schema q with
  | some _ => return ⟨_,.information h⟩
  | none => pure ()
  let .ok _ := RenderContract.inspectQuery q | none
  let r ← DependencyLookup.scan schema 1024 (.query q)
  return ⟨_,.missing r⟩

inductive Child (schema : String) (q : Q) : Result → Prop where
  | direct (valid : Analysis schema q r) : Child schema q r
  | reduced (closed : SuppliedAbsentCall.tablesOnly? schema = some tables)
      (valid : Analysis tables q r) : Child schema q r
  | routine (missing : SuppliedAbsentCall.Refutation schema q) :
      Child schema q ⟨SuppliedAbsentCall.profileName,SuppliedAbsentCall.conditions,
        some ⟨"postgresql.42883","No visible routine, type conversion or attribute supplies this application"⟩⟩
  | relation (missing : SuppliedRelationInputs.Refutation schema q) :
      Child schema q ⟨SuppliedRelationInputs.profileName,SuppliedRelationInputs.conditions,
        some ⟨"select.missing_routine_input","A required stock regclass input names an absent relation"⟩⟩

private def child? (schema : String) (q : Q) : Option {r // Child schema q r} := do
  if let some a := analyze schema q then return ⟨_,.direct a.property⟩
  if let some m := SuppliedRelationInputs.check? schema q then return ⟨_,.relation m⟩
  if let some m := SuppliedAbsentCall.check? schema q then return ⟨_,.routine m⟩
  match h : SuppliedAbsentCall.tablesOnly? schema with
  | some tables =>
    let a ← analyze tables q
    return ⟨_,.reduced h a.property⟩
  | none => none

structure Certificate (schema : String) (opts : List ExplainOption) (q : Q) where
  options : ExplainContract.OptionsValid opts
  staticPlan : explainFlag opts .analyze = false
  result : Result
  checked : Child schema q result

def Certificate.output (c : Certificate schema opts q) : Option (List ExplainContract.PlanColumn) :=
  if c.result.issue.isNone then some [⟨"QUERY PLAN",ExplainContract.resultType opts,false⟩] else none

theorem Certificate.descriptor (c : Certificate schema opts q) :
    c.output = some columns ↔ c.result.issue = none ∧
      columns = [⟨"QUERY PLAN",ExplainContract.resultType opts,false⟩] := by
  unfold output
  cases c.result.issue <;> simp [eq_comm]

def check? (schema : String) (opts : List ExplainOption) (q : Q) :
    Option (Certificate schema opts q) := do
  if ok : ExplainContract.OptionsValid opts ∧ explainFlag opts .analyze = false then
    let result ← child? schema q
    return ⟨ok.1,ok.2,result.val,result.property⟩
  none

end SQLean.SuppliedExplain
