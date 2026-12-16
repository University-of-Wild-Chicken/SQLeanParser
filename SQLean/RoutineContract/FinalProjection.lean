import SQLean.RoutineContract.Checker
import SQLean.RoutineContract.LiteralResult

/-! SQL-language output parameters consume the final statement by
position. An empty body, an empty projection and a result with the wrong
width are distinct from a well-typed query which happens to yield no rows. -/
namespace SQLean.RoutineContract.FinalProjection
open Advanced SelectContract

private def closed : Advanced.WithBody → Bool
  | .query q => Id.run do
    let .select s := q.body | return false
    return q == {body := .select {items := s.items, whereClause := s.whereClause}} &&
      s.whereClause.all (fun e => e matches .literal (.bool _)) &&
      s.items.length ≤ 1664 && s.items.all fun
        | .expression e _ => (LiteralResult.column? e).isSome
        | _ => false
  | _ => false

private def commands? : RoutineBody → Option (List Advanced.WithBody)
  | .atomic qs none | .quoted qs => some qs
  | _ => none

/-- The empty command list cannot stand for a SELECT that projects a
typed NULL. It has no final descriptor at all. -/
theorem emptyResult {p cat r last} (valid : QueriesValid p cat r [] last) : last = none := by
  cases valid
  rfl

theorem arity {r cols expected}
    (outputs : (outputArgs r).isEmpty = false) (target : outputColumns? r = some expected)
    (fits : bodyOutputFits r (some cols) = true) : expected.length = cols.length := by
  simp [bodyOutputFits,outputs,target] at fits
  exact fits.1

theorem needsProjection {p cat r last} (outputs : (outputArgs r).isEmpty = false)
    (valid : QueriesValid p cat r [] last) : bodyOutputFits r last = false := by
  rw [emptyResult valid]
  simp [bodyOutputFits,outputs]

inductive FailureKind where
  | absent | width | assignment
  deriving BEq

def FailureKind.label : FailureKind → String
  | .absent => "no-final-statement"
  | .width => "projection-width"
  | .assignment => "column-assignment"

def classify (expected : List OutputColumn) : Option (List OutputColumn) → Option FailureKind
  | none => some .absent
  | some cols =>
    if cols.length != expected.length then some .width
    else if (cols.zip expected).any (fun (src,dest) =>
        LiteralResult.incompatible src.type.base dest.type.base &&
        !sqlResultAssignable src.type.base dest.type.base) then some .assignment
    else none

private def ordinary (r : Routine) : Bool :=
  r.properties.isEmpty && r.defaults.isEmpty && r.schema.all (· == "public") &&
    (r.result matches .table _ | .inferredOutput) && (allArgs r).length ≤ 100 &&
    (allArgs r).all (fun a => a.type.modifiers.isEmpty && (a.type.name matches .int | .bool | .text))

structure Rejection (r : Routine) where
  header : headerSupported r = true
  simple : ordinary r = true
  targets : List OutputColumn
  outputs : (outputArgs r).isEmpty = false
  columns : outputColumns? r = some targets
  commands : List Advanced.WithBody
  sql : commands? r.body = some commands
  scalarFields : commands.all closed = true
  last : Option (List OutputColumn)
  typed : QueriesValid .basicV37 [] r commands last
  issue : FailureKind
  selected : classify targets last = some issue
  incompatible : bodyOutputFits r last = false

theorem Rejection.refutes (proof : Rejection r) :
    ¬ bodyOutputFits r proof.last = true := by simp [proof.incompatible]

def refute? (r : Routine) : Option (Rejection r) := do
  if ok : headerSupported r = true ∧ ordinary r = true ∧ (outputArgs r).isEmpty = false then
    match outputs : outputColumns? r, sql : commands? r.body with
    | some fields, some qs =>
      if pureSQL : qs.all closed then
        let result ← (checkQueries 1024 .basicV37 [] r qs).toOption
        if bad : bodyOutputFits r result.val = false then
          match issue : classify fields result.val with
          | some why =>
            return ⟨ok.1,ok.2.1,fields,ok.2.2,outputs,qs,sql,pureSQL,_,result.property,why,issue,bad⟩
          | none => none
      none
    | _,_ => none
  none

end SQLean.RoutineContract.FinalProjection
