import SQLean.IndexContract.Lookup
import SQLean.InitialCatalog.QueryChild
import SQLean.InitialCatalog.SystemRelations
import SQLean.InitialCatalog.TableCalls
import SQLean.InitialCatalog.LookupInputs
import SQLean.RoutineContract.InitialCatalog
import SQLean.RoutineContract.SQLCallee
import SQLean.SelectContract.StockCalls

/-! A table list alone does not close the routine namespace. Require the
reported stock assumptions and distinguish the ordered transformation
failure from the evidence that a range call cannot bind. -/
namespace SQLean.SelectContract.TableSourceLookup
open Advanced InitialCatalog
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 in postgres as sqlean_test, stock pg_catalog before empty public. No additional routines, types, casts, extensions, temporary schema, shadowing, hooks or concurrent changes. The necessary names and descriptors use the stock inventories.",
  "The query is analyzed before creating a view or registering a prepared statement. Any enclosing names are free, SQL body validation is enabled, and no additional record projection supplies the requested function. Execution, side effects and row contents remain external."]

structure Report where
  issue : Option Diagnostic
  output : List OutputColumn
  json : Json

private def fields (rule : String) (n state : Option String) : Json :=
  Json.mkObj [("rule",toJson rule),("name",toJson n),("sqlstate",toJson state)]

/-- Anonymous ROW fields carry PostgreSQL's synthetic f1, f2, … names.
A positional call can project such a field before routine resolution. -/
private def callName? : Advanced.Expr → Option Name
  | .call [n] [.row xs] =>
    if (QueryLookup.rowField? n xs).isSome then none else some n
  | .call [n] _ | .namedCall [n] _ | .pgScalar (.quantifiedCall .variadic [n] _ []) _ => some n
  | _ => none

/-- The first expression in ROWS FROM is a call. Later slots may be
type modifier expressions, so a name search across that list is unsafe. -/
inductive Needed (n : Name) : Advanced.From → Prop where
  | atCall (edge : StockCalls.RequiredRange e f) (site : callName? e = some n) : Needed n f

private def needed? (n : Name) : (f : Advanced.From) → Option (PLift (Needed n f))
  | .rangeFunction e .. =>
    if h : callName? e = some n then some ⟨.atCall .call h⟩ else none
  | .functionTable _ (e :: _) =>
    if h : callName? e = some n then some ⟨.atCall .first h⟩ else none
  | .join _ l r _ =>
    (needed? n l).map (fun hit => ⟨by obtain ⟨edge,site⟩ := hit.down; exact .atCall (.left edge) site⟩) <|>
      (needed? n r).map (fun hit => ⟨by obtain ⟨edge,site⟩ := hit.down; exact .atCall (.right edge) site⟩)
  | _ => none

inductive Ordered (q : Advanced.Query) (n : Name) : Prop where
  | first (found : QueryLookup.refute? q = some (.noRoutine n)) : Ordered q n
  | child (checked : QueryChild.Rejection s) (same : checked.query = q)
      (found : checked.error = .noRoutine n) : Ordered q n

structure Missing (q : Advanced.Query) (n : Name) : Prop where
  ordered : Ordered q n
  source : ∃ s f, q.body = .select s ∧ s.source = some f ∧ Needed n f
  absent : n ∉ routineNames
  noCast : n ∉ catalogNames

/-- Every visible routine and type inventory contained in the stock
inventories lacks the required call name. This includes single argument
function notation that could otherwise designate a type conversion. -/
theorem Missing.excludes (m : Missing q n) (rs ts : List Name)
    (routines : ∀ a ∈ rs, a ∈ routineNames) (types : ∀ a ∈ ts, a ∈ catalogNames) :
    ¬ (n ∈ rs ∨ n ∈ ts) := by
  rintro (r | t)
  · exact m.absent (routines _ r)
  · exact m.noCast (types _ t)

private def missing? (q : Advanced.Query) (n : Name) (order : Ordered q n) : Option (PLift (Missing q n)) := do
  match h : q.body with
  | .select s =>
    match src : s.source with
    | some f =>
      let ⟨edge⟩ ← needed? n f
      if absent : n ∉ routineNames ∧ n ∉ catalogNames then
        return ⟨⟨order,⟨s,f,h,src,edge⟩,absent.1,absent.2⟩⟩
      none
    | _ => none
  | _ => none

private def rejection (rule : String) (e : QueryLookup.Error) (n : Name) : Report :=
  ⟨some ⟨"postgresql." ++ e.code,e.detail⟩,[],fields rule n e.code⟩

private def query? (q : Advanced.Query) : Option Report := do
  match found : QueryLookup.refute? q with
  | some (.noRoutine n) =>
    let _ ← missing? q n (.first found)
    return rejection "range-call" (.noRoutine n) n
  | _ => pure ()
  if let some cert := TableCalls.decide? q then
    match cert.val with
    | .ok cols => return ⟨none,cols,fields "descriptor" none none⟩
    | .error state =>
      return ⟨some ⟨"postgresql." ++ state,"Table function invocation or result descriptor failed analysis"⟩,
        [],fields "descriptor" none state⟩
  if let some cert := LookupInputs.decide? (.query q) then
    let .ok cols := cert.result | none
    return ⟨none,cols,fields "checked-inputs" none none⟩
  let cols ← SystemRelations.check? q
  return ⟨none,cols,fields "catalog-columns" none none⟩

def check? (schema : String) (s : Advanced.Statement) : Option Report := do
  guard (IndexContract.Lookup.compact schema)
  let .ok [] := Advanced.decodeCatalogJson schema | none
  if let .routine r := s then
    let req ← RoutineContract.SQLCallee.request? r
    guard (req.plan.site == .fromItem && req.plan.command.schema.isNone)
    let n := req.plan.command.name
    guard (!routineNames.contains n && !catalogNames.contains n)
    let d ← RoutineContract.InitialCatalog.refute? r "table_function_descriptor"
    guard (d.code == "postgresql.42883")
    return ⟨some d,[],fields "sql-body" n "42883"⟩
  if let some child := QueryChild.refute? s then
    match err : child.error with
    | .noRoutine n =>
      let _ ← missing? child.query n (.child child rfl err)
      return rejection "child-range" child.error n
    | .noSchema n =>
      guard (n == "pg_temp" && !schemas.contains n)
      return rejection "namespace" child.error n
    | _ => none
  let .query q := s | none
  query? q

end SQLean.SelectContract.TableSourceLookup
