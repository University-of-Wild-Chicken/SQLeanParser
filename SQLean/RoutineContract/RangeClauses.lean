import SQLean.RoutineContract.RangeAggregates
import SQLean.RoutineContract.RangePagination

/-! Resolve all clauses over the same function range, whether the statement
being checked is a declaration with a caller or the caller itself. -/
namespace SQLean.RoutineContract.RangeClauses
open Advanced SelectContract RangeProjection
open Lean (Json)

variable {tree : Advanced.Statement} {visible : Option Source}

/-- Every retained clause refers to the original typed statement and the
same visible namespace. ORDER BY and GROUP BY may add hidden sort keys.
They never extend the output descriptor. -/
structure Plan (tree : Advanced.Statement) (visible : Option Source) where
  aggregate : Option (RangeAggregates.Certificate tree visible)
  projection : Option (RangeProjection.Certificate tree visible)
  qualifier : Option (RangeFilters.Certificate tree visible)
  grouping : Option (RangeGrouping.Certificate tree visible)
  ordering : Option (RangeOrder.Certificate tree visible)
  distinctOn : Option (RangeDistinctOn.Certificate tree visible)
  page : Option (RangePagination.Certificate tree visible)

private def sortFailure (grouping : Option (RangeGrouping.Certificate tree visible))
    (ordering : Option (RangeOrder.Certificate tree visible))
    (distinctOn : Option (RangeDistinctOn.Certificate tree visible)) :=
  ordering.bind (·.issue) <|> distinctOn.bind (·.issue) <|> grouping.bind (·.issue)

private def late (issue : Option Diagnostic) (grouping : Option (RangeGrouping.Certificate tree visible)) :=
  issue.any (·.code == "postgresql.54011") || grouping.any (·.late)

def derive? (tree : Advanced.Statement) (visible : Option Source) : Option (Plan tree visible) := do
  let aggregateQuery := (RangeAggregates.request? tree).isSome
  let aggregate := RangeAggregates.check? tree visible
  guard (!aggregateQuery || visible.isNone || aggregate.isSome)
  let projection := if aggregateQuery then none else RangeProjection.project? tree visible
  guard (aggregateQuery || visible.isNone || (RangeProjection.targets? tree).isNone || projection.isSome)
  let qualifier := projection.bind RangeFilters.check?
  let projected := projection.any fun p => p.result matches .bound ..
  guard (!projected || (RangeFilters.condition? tree).isNone || qualifier.isSome)
  let filtered := (qualifier.bind (·.issue)).isNone
  let grouped := (RangeGrouping.written? tree).isSome
  let grouping := if filtered && grouped then projection.bind RangeGrouping.check? else none
  guard (!projected || !filtered || !grouped || grouping.isSome)
  let ordering := if filtered && !grouped then projection.bind RangeOrder.check? else none
  let distinctOn := if filtered && !grouped then projection.bind RangeDistinctOn.check? else none
  guard (!projected || !filtered || grouped ||
    (!RangeOrder.needed tree && (RangeOrder.distinctKeys tree).isEmpty) || ordering.isSome || distinctOn.isSome)
  -- Pagination binding precedes the final target count and ungrouped-variable checks.
  let sortIssue := sortFailure grouping ordering distinctOn
  let canBind := projected && filtered && (sortIssue.isNone || late sortIssue grouping)
  let page := if canBind then projection.bind RangePagination.check? else none
  guard (!canBind || !RangePagination.needed tree || page.isSome)
  return ⟨aggregate,projection,qualifier,grouping,ordering,distinctOn,page⟩

structure Checked (tree : Advanced.Statement) (visible : Option Source) extends Plan tree visible where
  derived : derive? tree visible = some toPlan

def check? (tree : Advanced.Statement) (visible : Option Source) : Option (Checked tree visible) := do
  let ⟨plan,derived⟩ ← (derive? tree visible).attach
  return ⟨plan,derived⟩

theorem Checked.unique (a b : Checked tree visible) : a = b := by
  have h := Option.some.inj (a.derived.symm.trans b.derived)
  cases a; cases b; cases h; rfl

def Plan.columns (p : Plan tree visible) : List OutputColumn :=
  match p.aggregate, p.projection with
  | some a, _ => a.result.outcome.columns
  | none, some c => match c.result with
    | .bound cols _ => cols
    | .failed .. => []
  | none, none => (visible.map (·.namespace_.starColumns none)).getD []

theorem Plan.output (p : Plan tree visible) (ordinary : p.aggregate = none)
    (found : p.projection = some proj) (valid : proj.issue = none) :
    Projects proj.scope proj.items p.columns ∧ p.columns.length ≤ 1664 := by
  obtain ⟨cols,typed,width⟩ := proj.correct.mp valid
  simp only [columns,ordinary,found]
  cases proj.result with
  | failed _ _ bad => exact (bad.excludes typed).elim
  | bound _ proof => rw [← proof.unique typed] at width; exact ⟨proof,width⟩

def Plan.sortIssue (p : Plan tree visible) := sortFailure p.grouping p.ordering p.distinctOn
def Plan.pageIssue (p : Plan tree visible) := p.page.bind (·.issue)
def Plan.badBound (p : Plan tree visible) := p.page.any (·.binding)

def Plan.issue (p : Plan tree visible) : Option Diagnostic :=
  p.aggregate.bind (·.issue) <|> p.qualifier.bind (·.issue) <|>
    (if p.badBound then p.pageIssue else none) <|> p.sortIssue <|> p.projection.bind (·.issue)

/-- A completed projection certifies the exact visible output even when
a later ORDER BY introduces additional hidden columns. -/
theorem Plan.projected (p : Plan tree visible) (ok : p.issue = none)
    (ordinary : p.aggregate = none) (found : p.projection = some proj) :
    Projects proj.scope proj.items p.columns ∧ p.columns.length ≤ 1664 := by
  apply p.output ordinary found
  cases h : proj.issue with
  | none => rfl
  | some d =>
    simp only [issue,ordinary,found,Option.bind_none,Option.bind_some,h] at ok
    cases p.qualifier.bind (·.issue) <;> cases p.badBound <;> cases p.pageIssue <;>
      cases p.sortIssue <;> simp_all

open RangeAggregates in
private theorem groupedOutput (r : Result s req) (ok : r.outcome.state = none) :
    ∃ ids, ∃ proj : Targets s req.items r.outcome.columns ids, ∃ keys,
      RangeGrouping.Groups (context proj) [] req.groups keys ∧ Accepted (context proj) keys := by
  cases r with
  | targets | keys => contradiction
  | @done cols ids proj ks bound known =>
    have covered := (finish_correct _ _).mp ok
    have eq : (finish (context proj) ks).columns = cols := by
      change (finish (context proj) ks).state = none at ok
      unfold finish at ok ⊢
      dsimp only at ok ⊢
      split
      · rename_i h
        simp [h] at ok
      · rename_i h
        rw [ite_eq_right h] at ok
        split
        · rename_i h'
          simp [h'] at ok
        · rfl
    simp only [Result.outcome,eq]
    exact ⟨ids,proj,ks,bound,covered⟩

open RangeAggregates in
theorem Plan.grouped (p : Plan tree visible) (ok : p.issue = none)
    (found : p.aggregate = some a) :
    ∃ ids, ∃ proj : Targets a.scope a.request.items p.columns ids, ∃ keys,
      RangeGrouping.Groups (context proj) [] a.request.groups keys ∧ Accepted (context proj) keys := by
  simp only [columns,found]
  apply groupedOutput
  cases h : a.result.outcome.state with
  | none => rfl
  | some code => simp [issue,found,RangeAggregates.Certificate.issue,h] at ok

/-- A closed false predicate or a zero limit can eliminate the body only
under the same volatility, inlining and demand conditions as the clause proof. -/
def Plan.skips (p : Plan tree visible) (r : Routine) : Bool :=
  p.qualifier.any (fun f => f.action r == .skip) || p.page.any (fun c => c.result.skip r)

def Plan.uncertain (p : Plan tree visible) (r : Routine) : Bool :=
  p.qualifier.any (fun f => f.action r == .conditional) ||
    p.grouping.any (·.conditional) || p.pageIssue.isSome || p.page.any (·.result.zero)

def Plan.conditions (p : Plan tree visible) : List String :=
  (if p.aggregate.isSome then RangeAggregates.conditions else []) ++
  (if p.ordering.isSome || p.distinctOn.isSome then RangeOrder.conditions else []) ++
  (if p.grouping.isSome then RangeGrouping.conditions else [])

def Plan.fields (p : Plan tree visible) (r : Routine) : List (String × Json) := Id.run do
  let fields := p.aggregate.toList.map fun a => ("rangeAggregate",a.report)
  let early := (p.qualifier.bind (·.issue)).isSome || p.sortIssue.isSome || p.badBound
  let fields := fields ++ (p.projection.toList.filter fun c => !early || c.issue.isNone).map
    (fun c => ("rangeProjection",c.report))
  let fields := fields ++ p.qualifier.toList.map fun f => ("rangeFilter",f.report r)
  let lateSort := late p.sortIssue p.grouping
  let fields := if p.badBound && lateSort then fields else
    fields ++ p.ordering.toList.map (fun o => ("rangeOrder",o.report)) ++
      p.distinctOn.toList.map (fun d => ("rangeDistinctOn",d.report)) ++
      p.grouping.toList.map (fun g => ("rangeGrouping",g.report))
  let projected := p.projection.any fun c => c.result matches .bound ..
  let suppress := lateSort || (projected && (p.projection.bind (·.issue)).isSome)
  if suppress && !p.badBound then return fields
  return fields ++ p.page.toList.map fun c => ("rangePagination",c.report r)

end SQLean.RoutineContract.RangeClauses
