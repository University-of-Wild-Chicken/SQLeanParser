import SQLean.InitialCatalog.Recursive
import SQLean.InitialCatalog.QueryChild
import SQLean.InitialCatalog.WindowCall
import SQLean.InitialCatalog.LookupInputs
import SQLean.InitialCatalog.TableCalls
import SQLean.LateralContract.Refutation
import SQLean.SelectContract.DependencyLookup
import SQLean.SelectContract.ScopedLookup

/-! A plan request still needs the underlying query to bind. In particular
a window in a derived table cannot hide a missing input. The compact table
list supplies no routine or type information. Negative answers therefore
record the precise additional stock visibility assumption. -/
namespace SQLean.SelectContract.WindowSources
open Advanced InitialCatalog
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 with stock pg_catalog before an empty public schema, no visible user routines, types, casts, extensions, hooks, session or temporary objects. No shadowing or concurrent catalog changes.",
  "This checks query analysis and the EXPLAIN result descriptor. Planning, permissions, function execution and rows are external."]

/-- The ordered lookup and the inventory check are separate obligations.
A type can participate in function-call notation. -/
inductive Missing (src : String) : QueryLookup.Error → Type where
  | relation (proof : ClosedAlter.Lookup src n) : Missing src (.noRelation n)
  | routine (absent : n ∉ routineNames) (noCast : n ∉ catalogNames) :
      Missing src (.noRoutine n)
  | typeName (absent : n ∉ catalogNames) : Missing src (.noType n)
  | schema (absent : n ∉ schemas) : Missing src (.noSchema n)

def Visible (relations routines types namespaces : List Name) : QueryLookup.Error → Prop
  | .noRelation n => n ∈ relations
  | .noRoutine n => n ∈ routines ∨ n ∈ types
  | .noType n => n ∈ types
  | .noSchema n => n ∈ namespaces
  | _ => False

theorem Missing.excludes (m : Missing src err)
    (rel : ∀ n ∈ rs, n ∈ relationNames) (proc : ∀ n ∈ ps, n ∈ routineNames)
    (ty : ∀ n ∈ ts, n ∈ catalogNames) (ns : ∀ n ∈ ks, n ∈ schemas) :
    ¬ Visible rs ps ts ks err := by
  cases m with
  | relation proof => exact fun h => proof.absent.1 (rel _ h)
  | routine absent noCast => exact fun h => Or.elim h (fun p => absent (proc _ p)) (fun t => noCast (ty _ t))
  | typeName absent => exact fun h => absent (ty _ h)
  | schema absent => exact fun h => absent (ns _ h)

def missing? (src : String) : (e : QueryLookup.Error) → Option (Missing src e)
  | .noRelation n => do
    guard (!n.contains '.')
    return .relation (← ClosedAlter.lookup? src none n)
  | .noRoutine n =>
    if h : n ∉ routineNames ∧ n ∉ catalogNames ∧ !n.contains '.' then
      some (.routine h.1 h.2.1)
    else none
  | .noType n =>
    if h : n ∉ catalogNames ∧ !n.contains '.' then some (.typeName h.1) else none
  | .noSchema n =>
    if h : n ∉ schemas then some (.schema h) else none
  | _ => none

/-- Use the independently typed query, operand or CTE checks to determine
the error before checking the projected inventory. -/
inductive Failure (stmt : Advanced.Statement) : QueryLookup.Error → Type where
  | child (checked : QueryChild.Rejection stmt) : Failure stmt checked.error
  | lookup (checked : LookupInputs.Decision stmt) (failed : checked.result = .error e) : Failure stmt e
  | joined (checked : WindowCall.Refuted stmt n) : Failure stmt (.noRoutine n)

inductive Required (src : String) (q : Advanced.Query) : Name → Type where
  | direct (r : DependencyLookup.Refutation src (.query q)) (table : r.kind = .table) : Required src q r.name
  | scoped (r : ScopedLookup.Refutation src [] (.query q)) (table : r.reason = .relation) : Required src q r.name

private def required? (src : String) (q : Advanced.Query) (n : Name) : Option (Required src q n) := do
  if let some r := DependencyLookup.scan src 1024 (.query q) then
    match h : r.kind with
    | .table => if e : r.name = n then return e ▸ Required.direct r h
    | _ => pure ()
  let r ← ScopedLookup.scan src 1024 [] (.query q)
  match h : r.reason with
  | .relation => if e : r.name = n then return e ▸ Required.scoped r h else none
  | _ => none

structure Report where
  issue : Option Diagnostic
  output : List ExplainContract.PlanColumn
  json : Json

private def field (kind : String) (n : Name) (state : String) : Json :=
  Json.mkObj [("lookup",toJson kind),("name",toJson n),("sqlstate",toJson state)]

/-- Relation rejection needs both the ordered lookup and an obligatory
edge in this very query. WITH uses the scoped scan so that a local CTE
cannot be mistaken for a missing relation in the catalog. -/
def ReadFailure (src : String) (stmt : Advanced.Statement) (n : Name) : Type :=
  match stmt with
  | .query q | .explain _ q => Required src q n
  | _ => Empty

def ReadFailure.check? (src : String) (stmt : Advanced.Statement) (n : Name) :
    Option (ReadFailure src stmt n) :=
  match stmt with
  | .query q | .explain _ q => required? src q n
  | _ => none

structure Refutation (src : String) (stmt : Advanced.Statement) (e : QueryLookup.Error) where
  ordered : Failure stmt e
  absent : Missing src e
  read : ∀ n, e = .noRelation n → Nonempty (ReadFailure src stmt n)

private def Refutation.report {e} (r : Refutation src stmt e) : Report :=
  let state := e.code
  let json := match r.absent with
    | .relation (n := n) _ => field "relation" n state
    | .routine (n := n) .. => field "routine-or-type" n state
    | .typeName (n := n) _ => field "type" n state
    | .schema (n := n) _ => field "schema" n state
  ⟨some ⟨"postgresql." ++ e.code,e.detail⟩,[],json⟩

private def refusal (src : String) {e} (ordered : Failure stmt e) : Option Report := do
  let m ← missing? src e
  match h : e with
  | .noRelation n =>
    let r ← ReadFailure.check? src stmt n
    return (Refutation.mk ordered m (by intro x eq; rw [h] at eq; cases eq; exact ⟨r⟩)).report
  | .noRoutine _ | .noType _ | .noSchema _ =>
    return (Refutation.mk ordered m (by intro x eq; rw [h] at eq; cases eq)).report
  | _ => none

private def plan (rule : String) (cols : List ExplainContract.PlanColumn) : Report :=
  ⟨none,cols,Json.mkObj [("rule",toJson rule),("sqlstate",Json.null)]⟩

private def explained? (src : String) (opts : List ExplainOption) (q : Advanced.Query) :
    Option Report := do
  let s := Advanced.Statement.explain opts q
  if let some c := QueryChild.refute? s then return ← refusal src (.child c)
  if let some c := LookupInputs.decide? s then
    match h : c.result with
    | .error _ => return ← refusal src (.lookup c h)
    | _ => none
  if let some _ := Recursive.explain? opts q then
    return plan "with-query" [⟨"QUERY PLAN",ExplainContract.resultType opts,false⟩]
  if let some _ := TableCalls.explain? opts q then
    return plan "table-function" [⟨"QUERY PLAN",ExplainContract.resultType opts,false⟩]
  let c ← LateralContract.statement? s
  match c.val with
  | .explained cols => return plan "lateral" cols
  | .rejected err =>
    guard (err == .missingFunction || err == .missingTable)
    return ⟨some ⟨"postgresql." ++ err.sqlstate,err.detail⟩,[],
      Json.mkObj [("rule",toJson "lateral"),("sqlstate",toJson err.sqlstate)]⟩
  | _ => none

def applies (s : Advanced.Statement) (reason : String) : Bool :=
  match s with
  | .query _ => ["window.declarations","window_query"].contains reason
  | .explain .. => ["window_query","function_signature","aggregate","aggregate_query",
      "aggregate_representation","set_returning_select","relation_source","lateral_source",
      "cast_type","table_function_descriptor"].contains reason
  | _ => false

def check? (src : String) (s : Advanced.Statement) : Option Report := do
  guard (IndexContract.Lookup.compact src)
  let .ok [] := Advanced.decodeCatalogJson src | none
  match s with
  | .explain opts q => explained? src opts q
  | .query q =>
    if let some c := WindowCall.refute? s then return ← refusal src (.joined c.property)
    guard (WindowContract.handles q)
    let c ← QueryChild.refute? s
    guard (c.error matches .noRoutine _)
    refusal src (.child c)
  | _ => none

end SQLean.SelectContract.WindowSources
