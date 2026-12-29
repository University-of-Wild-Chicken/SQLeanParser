import SQLean.InitialCatalog.SignatureRegistration
import SQLean.PLpgSQL.InputBinding
import SQLean.PLpgSQL.ScalarPlanning

/-! A rejected signature has no stock invocation. Check the unchanged
declaration against a separate catalog with a fresh, nullable domain
over int4. A successful signature substitution alone would not prove
that the original PL/pgSQL text compiles or returns a value. -/
namespace SQLean.PLpgSQL.SignatureEntry

open Advanced InitialCatalog SignatureObligation BodyTransfer ScalarPlanning
open Lean (Json toJson)

variable {source : String} {r : Routine} {blocked : Rejected source r}

/-- Use the same scalar in both parameter slots, with no hidden typmods,
helper calls or domain restrictions. The finite list in the report is
the exact image over the full nullable int4 domain. -/
structure Equality (blocked : Rejected source r) (body : ComparisonProof r) where
  registered : SignatureRegistration.Certificate blocked body.plan.target false ([17000,17000],16,false)
  header : InputBinding.Header blocked
  target : header.plan.target = body.plan.target
  bound : InputBinding.Filled header registered.state
  same : bound.oid = 17000
  bounded : body.plan.fallback.getD 0 ≤ 2147483647

variable {proof : ComparisonProof r}

def Equality.values (p : Equality blocked proof) : List (Option Bool) :=
  ScalarPlanning.outcomes ⟨proof.plan,p.bounded,none⟩ none none

theorem Equality.exact (p : Equality blocked proof) (v : Option Bool) :
    v ∈ p.values ↔ ∃ x y, InRange x ∧ InRange y ∧ CompareResult proof.plan x y v := by
  simp only [values, ScalarPlanning.outcomes_iff, matchesNull, Option.all, ScalarPlanning.Binary.Executes, true_and]

theorem Equality.total (p : Equality blocked proof) (x y : Option Int)
    (hx : InRange x) (hy : InRange y) :
    ∃ v ∈ p.values, CompareResult proof.plan x y v ∧
      ∀ w, CompareResult proof.plan x y w → w = v := by
  have run := proof.transfer x y
  exact ⟨_,(p.exact _).mpr ⟨x,y,hx,hy,run⟩,run,fun _ h => ScalarCalls.comparison_unique _ _ _ h⟩

/-- The two constructors preserve the original missing-type obligation.
The array belongs to the newly introduced domain, never to OID 2278. -/
inductive Entry (blocked : Rejected source r) : Conditional blocked → Type where
  | array {failure shape}
      (registered : SignatureRegistration.Certificate blocked "void" true ([],17001,false))
      (args : r.arguments = [])
      (program : r.body = .plpgsql (.returnValue .null .done))
      (assignment : ∀ t, AssignmentContract.assignable .null none (.array t) = true)
      (returns : Reaches (.returnValue .null .done) .returned) :
      Entry blocked (.arrayResult failure shape)
  | compare {body missing castTarget result} (transfer : Equality blocked body) :
      Entry blocked (.comparison body missing castTarget result)

private def enter? (outer : Advanced.parse source = .ok (.routine r))
    : (c : Conditional blocked) → Option (Entry blocked c)
  | .arrayResult failure _ => do
    let .absentArray _ args _ program assignment returns := failure | none
    let reg ← SignatureRegistration.certify? outer blocked "void" true ([],17001,false)
    return .array reg args program assignment returns
  | .comparison body .. => do
    let reg ← SignatureRegistration.certify? outer blocked body.plan.target false ([17000,17000],16,false)
    let h ← InputBinding.header? blocked
    let filled ← InputBinding.fill? h reg.state
    if ok : h.plan.target = body.plan.target ∧ filled.oid = 17000 ∧
        body.plan.fallback.getD 0 ≤ 2147483647 then
      return .compare ⟨reg,h,ok.1,filled,ok.2.1,ok.2.2⟩
    none

structure Certificate (source : String) where
  routine : Routine
  outer : Advanced.parse source = .ok (.routine routine)
  blocked : Rejected source routine
  pending : Conditional blocked
  entry : Entry blocked pending

def certify? (source : String) : Option (Certificate source) := do
  match outer : Advanced.parse source with
  | .ok (.routine r) =>
    let blocked ← refusal? source r
    let pending ← derive? blocked
    return ⟨r,outer,blocked,pending,← enter? outer pending⟩
  | _ => none

private def fields (domain rule result : String) (path : List String) (values : Json) : Json :=
  Json.mkObj [("schema","public"),("domain",toJson domain),("baseTypeOid",toJson 23),
    ("searchPath",toJson path),("installation","supplied-domain"),("compiled",true),
    ("rule",toJson rule),("values",values),("result",toJson result),("sqlstate","00000")]

private def Entry.report {c : Conditional blocked} : Entry blocked c → Json
  | .array .. => fields "void" "return-null" "domain[]" ["public","pg_catalog"] (.arr #[.null])
  | .compare (body := body) p =>
    fields body.plan.target "integer-equality" "boolean" ["pg_catalog","public"] (toJson p.values)

def Certificate.report (c : Certificate source) : Json := c.entry.report

private def Entry.condition {c : Conditional blocked} : Entry blocked c → String
  | .array .. =>
    "Set search_path to public, pg_catalog before CREATE. The array belongs to the public domain named void. The built-in void type still has no array."
  | .compare .. =>
    "Both inputs have the same named domain and may independently be NULL or any int4 value. The two casts discard the domain without changing its representation."

def Certificate.conditions (c : Certificate source) : List String := [
  "The initial CREATE fails with 42704. In a separate fresh PostgreSQL 16.15 database, add just the named public domain over int4 with no constraints, default or NOT NULL. Install and compile this same PL/pgSQL declaration with check_function_bodies enabled.",
  "Use the displayed effective search path, stock casts, operators, bootstrap privileges and default settings. Assume sufficient resources, no interfering hooks or later changes, and entry to this overload with evaluated arguments.",
  c.entry.condition
]

end SQLean.PLpgSQL.SignatureEntry
