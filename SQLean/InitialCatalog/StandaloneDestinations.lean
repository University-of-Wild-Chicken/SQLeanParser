import SQLean.InitialCatalog.StandaloneUtility
import SQLean.InitialCatalog.DescribedTable
import SQLean.InitialCatalog.DestinationAnalysis
import SQLean.InitialCatalog.Spec

/-! The empty table list does not establish the absence of stock catalog
objects or of a prior session. These conditional judgments require a fresh
stock catalog in addition to the syntactic restrictions on the argument.
A destination descriptor, a source descriptor and a symbolic population
have distinct meanings. None exports a reusable successor catalog. -/
namespace SQLean.InitialCatalog.StandaloneDestinations
open Advanced
open Lean (Json toJson)

def relevant : Advanced.Statement → Bool
  | .materialization (.create ..) => true
  | .explainCommand opts (.materialization (.create ..)) => explainFlag opts .analyze
  | _ => false

/-- A namespace check can precede evaluation of a failing expression. Only
use the full transition's negative result on a visibly absent namespace. -/
private def absent : Advanced.Statement → Bool
  | .materialization (.create _ _ (some ns) _ _ _ _)
  | .explainCommand _ (.materialization (.create _ _ (some ns) _ _ _ _)) =>
    TableNamespace.idOK ns && unknownSchema ns
  | _ => false

/-- Role input is transformed at parse analysis, before names and values
of the destination are checked. Keep other child errors out of this rule. -/
private def roleSource : Advanced.Statement → Bool
  | .materialization (.create false _ ns _ [] q _) => Id.run do
    let .select s := q.body | return false
    unless ns.all (· == "public") && q == {body := .select {items := s.items}} do return false
    let [.expression (.cast (.literal (.text _)) ⟨.named ty "regrole",[]⟩) _] := s.items | return false
    return ty.all (· == "pg_catalog")
  | _ => false

inductive Rule (stmt : Advanced.Statement) where
  | role (rejection : QueryChild.Rejection stmt) (input : roleSource stmt = true)
      (name : Name) (missing : rejection.error = .noRole name)
  | namespaceFailure (missing : absent stmt = true) (decision : Transfer.Decision stmt)
      (issue : SelectContract.Diagnostic) (failed : decision.result = .error issue)
      (code : issue.code = "postgresql.3F000")
  | rejected (code : String)
      (witness : (Transfer.refuteDestination? stmt).map Subtype.val = some code)
  | symbolic (p : SeriesPopulation.Population) (valid : SeriesPopulation.Valid stmt p)
  | described (s : DescribedTable.Source)
      (witness : (DescribedTable.check stmt).map Subtype.val = some s)
  | analyzed (cert : DestinationAnalysis.Certificate stmt)

/-- A symbolic row is available precisely inside the signed series bounds.
In particular every such row, including random draw terms and compressed
text, has exactly the declared destination width. -/
theorem symbolicRows {stmt p} (valid : SeriesPopulation.Valid stmt p) (i : Nat) :
    (∃ row, p.rowAt i = some row ∧ row.length = p.destination.columns.length) ↔
      if 0 < p.series.step then
        p.series.first ≤ p.series.value i ∧ p.series.value i ≤ p.series.stop
      else p.series.stop ≤ p.series.value i ∧ p.series.value i ≤ p.series.first := by
  rw [← valid.rowDomain i]
  constructor
  · rintro ⟨row,h,_⟩
    simp [h]
  · intro h
    cases r : p.rowAt i with
    | none => simp [r] at h
    | some row => exact ⟨row,rfl,valid.rowWidth i r⟩

private def selectRule (stmt : Advanced.Statement) : Option (Rule stmt) := do
  if input : roleSource stmt then
    let rejection ← QueryChild.refute? stmt
    match missing : rejection.error with
    | .noRole n => return .role rejection input n missing
    | _ => return ← none
  if missing : absent stmt then
    let decision ← Transfer.decide? stmt
    match failed : decision.result with
    | .error d =>
      if code : d.code = "postgresql.3F000" then
        return .namespaceFailure missing decision d failed code
      return ← none
    | .ok _ => return ← none
  if let some code := ((Transfer.refuteDestination? stmt).map Subtype.val).attach then
    return .rejected code.val code.property
  if let some p := SeriesPopulation.check stmt then return .symbolic p.val p.property
  if let some s := ((DescribedTable.check stmt).map Subtype.val).attach then
    return .described s.val s.property
  return .analyzed (← DestinationAnalysis.check stmt)

structure Certificate (schema : String) (stmt : Advanced.Statement) where
  compact : StandaloneUtility.accepts schema = true
  creating : relevant stmt = true
  rule : Rule stmt
  selected : selectRule stmt = some rule

theorem Certificate.unique {schema stmt} (a b : Certificate schema stmt) :
    a.rule = b.rule :=
  Option.some.inj (a.selected.symm.trans b.selected)

def check? (schema prior : String) (stmt : Advanced.Statement) : Option (Certificate schema stmt) := do
  guard (prior == "materialization.catalog")
  if ok : StandaloneUtility.accepts schema = true ∧ relevant stmt = true then
    match h : selectRule stmt with
    | some rule => return ⟨ok.1,ok.2,rule,h⟩
    | none => none
  else none

def Certificate.profile {schema stmt} (c : Certificate schema stmt) : String :=
  match c.rule with
  | .role .. => InitialCatalog.profileName
  | .namespaceFailure .. | .rejected .. => Transfer.profileName
  | .symbolic .. => SeriesPopulation.profileName
  | .described .. => DescribedTable.profileName
  | .analyzed .. => DestinationAnalysis.profileName

def Certificate.issue {schema stmt} (c : Certificate schema stmt) : Option SelectContract.Diagnostic :=
  match c.rule with
  | .role r .. => some ⟨"postgresql." ++ r.error.code,r.error.detail⟩
  | .namespaceFailure _ _ d .. => some d
  | .rejected code _ =>
    some ⟨"postgresql." ++ code,"Invalid source input, query or destination in a creating utility"⟩
  | .analyzed a => match a.verdict with
    | .failure code => some ⟨"postgresql." ++ code,"Invalid creating query or destination"⟩
    | _ => none
  | _ => none

def Certificate.conditions {schema stmt} (c : Certificate schema stmt) : List String :=
  ["Standalone PostgreSQL 16.15 in postgres as bootstrap superuser sqlean_test with default search path, stock objects and roles, only plpgsql installed, empty public schema and no prior temporary namespace."] ++
  match c.rule with
  | .role .. => []
  | .namespaceFailure .. => Transfer.conditions
  | .rejected code _ => Transfer.conditions ++ match code with
    | "23514" => ["Stock information_schema.yes_or_no based on varchar(3) with the YES or NO check constraint."]
    | "2201B" => ["The stock pg_catalog.pg_class contains rows with non-null relname."]
    | _ => []
  | .symbolic .. => SeriesPopulation.conditions
  | .described .. => DescribedTable.conditions
  | .analyzed .. => DestinationAnalysis.conditions ++ [
      "Successful analysis establishes only the declared destination descriptor. Population, including the size of repeated text, and successful execution of EXPLAIN ANALYZE are external."]

def Certificate.unchanged {schema stmt} (_ : Certificate schema stmt) := false

private def plan {schema stmt} (c : Certificate schema stmt) : Bool :=
  match c.rule with
  | .analyzed a => (a.verdict matches .explanation _)
  | _ => false

def Certificate.columns {schema stmt} (c : Certificate schema stmt) : List Json :=
  if plan c then [Json.mkObj [("name","QUERY PLAN"),("type","text"),("nullable",toJson false)]] else []

def Certificate.collations {schema stmt} (c : Certificate schema stmt) : List (Option String) :=
  if plan c then [some "default"] else []

def Certificate.fields {schema stmt} (c : Certificate schema stmt) : List (String × Json) :=
  let detail := fun (rule scope : String) =>
    ("standaloneDestination",Json.mkObj [("rule",toJson rule),("scope",toJson scope),
      ("sqlstate",toJson (c.issue.map (fun d => (d.code.dropPrefix "postgresql.").toString)))])
  match c.rule with
  | .role .. => [detail "regrole" "rejection",("refutation","initial-query-child")]
  | .namespaceFailure .. => [detail "namespace" "rejection"]
  | .rejected .. => [detail "transfer" "rejection"]
  | .symbolic p _ => [detail "series" "symbolic-population",("symbolicPopulation",toJson p),
      ("catalogUnchanged",toJson false)]
  | .described s _ => [detail "source" "source-descriptor",("describedSource",toJson s)]
  | .analyzed a => match a.verdict with
    | .failure _ => [detail "analysis" "rejection"]
    | .registration table => [detail "analysis" "destination-descriptor",("destinationDescriptor",toJson table)]
    | .explanation created => [detail "explain" "destination-descriptor",("explainedDestination",toJson created)]

end SQLean.InitialCatalog.StandaloneDestinations
