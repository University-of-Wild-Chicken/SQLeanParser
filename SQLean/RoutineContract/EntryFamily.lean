import SQLean.RoutineContract.SuppliedFamilyRegistration
import SQLean.RoutineContract.InitialFamilyRegistration
import SQLean.RoutineContract.PolymorphicFamily

/-! Entry of a quoted SQL declaration with a packed variadic parameter,
a text default, a separately installed namespace, or a first-use FROM
failure. Keep the registration, conditional body, and actual call distinct. -/
namespace SQLean.RoutineContract.EntryFamily
open Advanced PolymorphicObligation
open Lean (Json toJson)

variable {source : String} {stmt : Advanced.Statement}
variable {c : PolymorphicObligation.Certificate source stmt}

inductive Installation (c : PolymorphicObligation.Certificate source stmt) where
  | initial (site : InitialFamilyRegistration.Certificate c)
  | supplied (site : SuppliedFamilyRegistration.Certificate c)

def Installation.schema : Installation c → String
  | .initial site => site.row.schema
  | .supplied site => site.row.schema

def Installation.suppliedSchema : Installation c → Bool
  | .initial _ => false
  | .supplied _ => true

theorem Installation.stored (i : Installation c) :
    (match i with
     | .initial site => site.row.source
     | .supplied site => site.row.source) = c.raw.text := by
  cases i with
  | initial site => exact site.stored
  | supplied site => exact site.stored

/-- The symbolic derivation and the partition are both indexed by the
original routine. No vector from a different declaration can be reused. -/
private def supported {r : Routine} (named : Bool) : Program r → Bool
  | .projection .. | .guarded .. => named
  | .maximum _ | .defaultText _ => true
  | _ => false

inductive Decision (i : Installation c) where
  | admitted (program : supported i.suppliedSchema c.program = true)
      (partition : PolymorphicFamily.Partition c.routine)
  | missing (plain : c.routine.properties.isEmpty = true ∧ c.routine.defaults.isEmpty = true)
      (w : Invocation.MissingRange.Certificate c.routine)
      (linked : c.program = .missing w)

structure Certificate (source : String) (stmt : Advanced.Statement) where
  binding : PolymorphicObligation.Certificate source stmt
  installation : Installation binding
  decision : Decision installation

/-- Lookup fails before any target type or coercion can depend on the
caller's element type. Compilation of the missing-range program checks
a single base relation with no CTE. A fresh supplied namespace introduces
no tables and does not activate another entry on the search path. -/
theorem missing_for_every_binding {r : Routine} {p : Program r}
    (w : Invocation.MissingRange.Certificate r) (linked : p = .missing w)
    (v : OutputShape.Binding r) : Specialized v p (.error "42P01") := by
  subst p
  exact specialize (.missing w) v trivial

/-- Project a decision without inspecting serialized reports. A positive
certificate covers the complete generated domain. A uniform missing-range
failure instead applies to every legal binding, even outside that domain. -/
theorem Decision.coverage {i : Installation c} (d : Decision i) :
    (∃ p : PolymorphicFamily.Partition c.routine,
      ∀ v ∈ p.calls, ∃ issue, (v,issue) ∈ p.decisions.outcomes ∧
        PolymorphicFamily.Decision c.routine v issue ∧
        ∀ other, (v,other) ∈ p.decisions.outcomes → other = issue) ∨
    (∀ v : OutputShape.Binding c.routine, Specialized v c.program (.error "42P01")) := by
  cases d with
  | admitted _ p =>
    left
    refine ⟨p, ?_⟩
    intro v hv
    obtain ⟨issue, member, only⟩ := p.total v hv
    exact ⟨issue, member, p.decisions.derivation _ member, only⟩
  | missing _ w linked =>
    exact .inr (missing_for_every_binding w linked)

private def decide? (i : Installation c) : Option (Decision i) := do
  if h : supported i.suppliedSchema c.program = true then
    return .admitted h (← PolymorphicFamily.partition? c.routine)
  if plain : c.routine.properties.isEmpty = true ∧ c.routine.defaults.isEmpty = true then
    match program : c.program with
    | .missing w => return .missing plain w program
    | _ => none
  none

def certify? (source : String) (stmt : Advanced.Statement) : Option (Certificate source stmt) := do
  let c ← PolymorphicObligation.certify? source stmt
  let i ← (InitialFamilyRegistration.certify? c).map Installation.initial <|>
    (SuppliedFamilyRegistration.certify? c).map Installation.supplied
  return ⟨c,i,← decide? i⟩

def Certificate.missing (p : Certificate source stmt) : Bool :=
  match p.decision with
  | .missing .. => true
  | .admitted .. => false

def Certificate.conditions (p : Certificate source stmt) (explicitTables : Bool) : List String := [
  if explicitTables then
    "Assume this exact stored SQL declaration is installed in the displayed schema. The table list supplies no registration inventory."
  else if p.installation.suppliedSchema then
    "Create the displayed empty writable schema and install the displayed overload there. The initial CREATE result still concerns the database without that schema."
  else "Install the displayed overload in public in a fresh PostgreSQL 16.15 database.",
  "Select this overload with a legal binding under stock PostgreSQL 16.15 catalogs and search path, compatible collations and no intervening changes. No actual call or runtime result is assumed.",
  if p.missing then
    "Every legal entry fails during FROM lookup before output assignment. The relation must remain absent."
  else
    "The positive judgment covers exactly polymorphicEntry.broadDecisions.accepted in declaration order after default substitution and variadic packing. Each refused vector has a separate first failure."
  ]

def Certificate.fields? (p : Certificate source stmt) (pending : Json) (explicitTables : Bool) :
    Option (List (String × Json)) := do
  let contract ← PolymorphicObligation.report? source stmt
  let rule ← (contract.getObjVal? "rule").toOption
  let schema := p.installation.schema
  let site := if explicitTables then "assumed"
    else if p.installation.suppliedSchema then "supplied-schema" else "initial"
  let fields := [("stage",toJson "sql-body"),
    ("invocationAssurance",pending.setObjVal! "staticContract" contract)]
  let metadata := [("schema",toJson schema),("installation",toJson site),("rule",rule)]
  match p.decision with
  | .missing _ w _ =>
    return ("polymorphicEntry",Json.mkObj (metadata ++
      [("relation",toJson w.name),("sqlstate","42P01")])) :: fields
  | .admitted _ partition =>
    let entry := metadata.foldl (fun obj kv => obj.setObjVal! kv.1 kv.2) partition.report
    let ctx := if explicitTables then [] else [("familyContext",partition.context schema)]
    return ("polymorphicEntry",entry) :: (ctx ++ fields)

end SQLean.RoutineContract.EntryFamily
