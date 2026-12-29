import SQLean.InitialCatalog.SystemRelations
import SQLean.CTERowsContract.Checker
import SQLean.IndexContract.Lookup
import SQLean.AdvancedQueryValidation

/-! Read-only projections over PostgreSQL's stock relation descriptors.
Only the requested rows enter the derivation. Successful analysis can be
transported to a completion agreeing on those lookups. A failed lookup
in this projection never establishes absence from the user's database. -/
namespace SQLean.SelectContract.CatalogProjection
open Advanced
open InitialCatalog.SystemRelations

def profileName := "sqlean-pg16-catalog-projection-v0.1"

def conditions := [
  "The listed pg_catalog relations are visible without shadowing and have their stock PostgreSQL 16.15 UTF8 descriptors, including types, nullability and collations.",
  "Stock type, cast, function, operator and collation bindings with no competing overloads, parser hooks or concurrent DDL.",
  "This checks analysis and the result descriptor. Privileges, row contents and execution remain external."]

private abbrev stock := projectionCatalog

/-- A syntactic overapproximation is harmless. CTE and alias resolution
still belong to the query checker. Missing or ambiguous names defer. -/
def names (q : Advanced.Query) : List Name :=
  ((queryTableReferences 1024 q).map Prod.snd).eraseDups

def project (cat : Catalog) (required : List Name) (ns : Option Name := some "pg_catalog") :
    Option Catalog :=
  required.mapM fun n => cat.findTable n ns

def Matches (cat : Catalog) (q : Advanced.Query) : Prop :=
  ∀ n ∈ names q, cat.findTable n (some "pg_catalog") = stock.findTable n (some "pg_catalog") ∧
    cat.findTable n = cat.findTable n (some "pg_catalog")

private theorem sameRows (ns : List Name) (cat : Catalog) (schema : Option Name)
    (h : ∀ n ∈ ns, cat.findTable n schema = stock.findTable n (some "pg_catalog")) :
    project cat ns schema = project stock ns := by
  unfold project
  induction ns with
  | nil => rfl
  | cons n tail ih =>
    have hd := h n (by simp)
    have tl := ih (fun k hk => h k (by simp [hk]))
    simp only [List.mapM_cons, hd, tl]

inductive Read (cat : Catalog) (q : Advanced.Query) where
  | select (proof : SelectContract.Certificate .basicV37 cat [] q)
  | aggregate (proof : AggregateContract.Certificate .basicV37 cat [] q)
  | nested (proof : NestedAggregateContract.Certificate .basicV37 cat [] q)
  | projectSet (proof : SetReturningContract.Certificate .basicV37 cat [] q)
  | cte (proof : CTERowsContract.Certificate .basicV37 cat [] none q)

def Read.output : Read cat q → List OutputColumn
  | .select c => c.output
  | .aggregate c => c.output
  | .nested c => c.output
  | .projectSet c => c.output
  | .cte c => c.output

structure Certificate (src : String) (q : Advanced.Query) where
  compact : IndexContract.Lookup.compact src = true
  empty : Advanced.decodeCatalogJson src = .ok []
  rows : Catalog
  projected : project stock (names q) = some rows
  analysis : Read rows q

/-- Every matching completion yields a derivation with the same output
on its visible slice. No assumption about unrelated rows or their order. -/
theorem Certificate.transfer (c : Certificate src q) (h : Matches cat q) :
    ∃ rows, project cat (names q) = some rows ∧ project cat (names q) none = some rows ∧
      ∃ proof : Read rows q, proof.output = c.analysis.output := by
  have explicit := sameRows _ cat (some "pg_catalog") (fun n hn => (h n hn).1)
  have visible := sameRows _ cat none (fun n hn => (h n hn).2.trans (h n hn).1)
  exact ⟨c.rows,explicit.trans c.projected,visible.trans c.projected,c.analysis,rfl⟩

private def analyze? (cat : Catalog) (q : Advanced.Query) : Option (Read cat q) := do
  guard q.locking.isEmpty
  let _ ← (RenderContract.inspectQuery q).toOption
  if SetReturningContract.handles q then
    return .projectSet (← (SetReturningContract.check 1024 .basicV37 cat [] q).toOption)
  if AggregateContract.handles q then
    if let .ok c := AggregateContract.check .basicV37 cat [] q 1024 then return .aggregate c
    return .nested (← (NestedAggregateContract.check .basicV37 cat [] q 1024).toOption)
  if let .ok c := checkQuery .basicV37 cat [] q 1024 then return .select c
  if let .ok c := NestedAggregateContract.check .basicV37 cat [] q 1024 then return .nested c
  return .cte (← (CTERowsContract.check .basicV37 cat [] none q 1024).toOption)

def check? (src : String) (q : Advanced.Query) : Option (Certificate src q) := do
  guard (PgCatalogContract.handles [] q && !(names q).isEmpty &&
    (queryTableReferences 1024 q).all (fun r => r.1.all (· == "pg_catalog")))
  if compact : IndexContract.Lookup.compact src then
    match empty : Advanced.decodeCatalogJson src with
    | .ok [] =>
      match eq : project stock (names q) with
      | some rows => return ⟨compact,empty,rows,eq,← analyze? rows q⟩
      | none => none
    | _ => none
  none

end SQLean.SelectContract.CatalogProjection
