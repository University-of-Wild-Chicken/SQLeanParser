import SQLean.InitialCatalog.Administration
import SQLean.InitialCatalog.Definitions
import SQLean.InitialCatalog.Objects
import SQLean.InitialCatalog.Spec

/-! A guarded miss for statistics is a successful no-op. Collation
refreshes store the observed provider version. For a tablespace move we
can reject the source before enumerating any of its resident relations. -/
namespace SQLean.InitialCatalog.MaintenanceLookup
open Advanced
open Lean (Json toJson)

def relevant : Advanced.Statement → Bool
  | .statistics (.alter ..) | .refreshCollation _ => true
  | .relationAlteration cmd => (cmd.target matches .allInTablespace ..)
  | _ => false

inductive Proof (s : Advanced.Statement) where
  | statistics (result : Decision s)
  | version (result : Definitions.Decision (Objects.evaluate s))
  | tablespace (code : String)
      (failed : Administration.evaluate s = some (.error code))

def check? (s : Advanced.Statement) : Option (Proof s) := do
  match s with
  | .statistics (.alter ..) => return .statistics (← analyze s)
  | .refreshCollation _ => return .version (← Definitions.decide? (Objects.evaluate s))
  | .relationAlteration cmd =>
    guard (cmd.target matches .allInTablespace ..)
    let .reject code h ← Definitions.decide? (Administration.evaluate s) | none
    return .tablespace code h
  | _ => none

theorem move_excludes_success {s code} (h : Administration.evaluate s = some (.error code))
    (effect : Administration.Effect) : Administration.evaluate s ≠ some (.ok effect) :=
  Definitions.rejection_excludes_row h effect

def Proof.issue {s} : Proof s → Option String
  | .statistics (.unchanged _) | .version (.accept ..) => none
  | .statistics (.rejected code ..) | .version (.reject code _) | .tablespace code _ => some code

def Proof.unchanged {s} : Proof s → Bool
  | .statistics (.unchanged _) => true
  | _ => false

def Proof.conditions {s} : Proof s → List String
  | .statistics _ => [
      "PostgreSQL 16.15 bootstrap owner, stock namespaces, no temporary schema, empty public schema and no extended statistics. IF EXISTS skips a missing object only after the target is checked."]
  | .tablespace .. => Administration.conditionsFor s
  | .version _ => Objects.conditionsFor s

def Proof.json {s} (r : Proof s) : Json :=
  let fields := match r with
    | .statistics _ => [("kind",toJson "statistics"),("skipped",toJson r.unchanged)]
    | .tablespace .. => [("kind",toJson "tablespace")]
    | .version (.reject ..) => [("kind",toJson "collation")]
    | .version (.accept row _) => [("kind",toJson "collation"),("name",toJson row.name),
        ("stored",toJson row.detail)]
  Json.mkObj (("sqlstate",toJson r.issue) :: fields)

end SQLean.InitialCatalog.MaintenanceLookup
