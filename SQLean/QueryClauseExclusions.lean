import SQLean.InitialCatalog.Transfer
import SQLean.NominalContract.Checker
import SQLean.ObjectPrerequisites

/-! SELECT clause failures independent of application objects. CYCLE
constant coercion can fail before the nonrecursive CTE is rejected. -/
namespace SQLean.QueryClauseExclusions
open Advanced
open Lean (Json toJson)

inductive NonrecursiveCycle : Advanced.Query → Prop where
  | head {cte : Advanced.CTE} (cycle : cte.options.cycle.isSome = true) :
      NonrecursiveCycle ⟨.select core,cte :: tail,false,orders,limit,offset,locks,offsetFirst⟩

theorem cycle_excludes (bad : NonrecursiveCycle q) :
    ¬ SelectContract.SelectValid p cat params q cols := by
  intro valid
  cases bad with
  | head cycle =>
    cases valid with
    | certified _ _ _ query =>
      cases query with
      | recursiveWith _ _ flag => contradiction
      | basic _ definitions =>
        cases definitions with
        | cons ordinary => simp [CTEOptions.traversal,cycle] at ordinary

def cycle? : (q : Advanced.Query) → Option (PLift (NonrecursiveCycle q))
  | ⟨.select _,h :: _,false,_,_,_,_,_⟩ =>
    if cycle : h.options.cycle.isSome then some ⟨.head cycle⟩ else none
  | _ => none

def conditions := [
  "A nonrecursive WITH definition cannot use CYCLE. Type lookup, input conversion and common-type checks can fail earlier.",
  "The exact first SQLSTATE requires the effective type search path and type input semantics."]

inductive Report (source : String) (q : Advanced.Query) where
  | cycle (bad : NonrecursiveCycle q)
  | clause (context : ObjectPrerequisites.Compact source)
      (issue : InitialCatalog.Transfer.UtilityError)
      (bad : InitialCatalog.Transfer.UtilityRejected (.query q) issue)

def inspect? (source : String) (q : Advanced.Query) (prior : String) : Option (Report source q) := do
  if prior == "cycle_mark" then
    let some bad := cycle? q | none
    if (ObjectPrerequisites.compact? source).isSome then return .cycle bad.down
    let .ok (some types) := NominalContract.decode? source | none
    guard (NominalContract.WellFormed types)
    return .cycle bad.down
  guard (["group_by","having","expanded.rejected"].contains prior)
  let ctx ← ObjectPrerequisites.compact? source
  let some ⟨issue,bad⟩ := InitialCatalog.Transfer.utilityRejection? (.query q) | none
  return .clause ctx issue bad

def Report.diagnostic : Report source q → String × String
  | .cycle _ => ("cycle.nonrecursive","CYCLE requires a recursive WITH definition.")
  | .clause _ issue _ => ("postgresql." ++ issue.code,issue.detail)

def Report.assumptions : Report source q → List String
  | .cycle _ => conditions
  | .clause .. => []

def Report.json (r : Report source q) : Json :=
  let reason := match r with
    | .cycle _ => "nonrecursive-cycle"
    | .clause _ .star _ => "unbound-star"
    | .clause _ _ _ => "misplaced-default"
  Json.mkObj [("kind",toJson "query-clause-exclusion"), ("status",toJson "invalid"),
    ("stage",toJson "analysis"), ("resolution",toJson reason), ("conditions",toJson r.assumptions)]

end SQLean.QueryClauseExclusions
