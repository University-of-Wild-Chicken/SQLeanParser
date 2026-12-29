import SQLean.SelectContract.Profile

/-! PostgreSQL 16.15 privilege inquiry calls. These overloads are
Cartesian products of independent choices for role, object and column.
The executable uses the complete pg_proc family at the requested arity.
The native inventory check also checks for defaults and variadics. -/
namespace SQLean.PrivilegeCall
open SelectContract

inductive Input where
  | unknown | string | small | integer | objectId | other
  deriving DecidableEq, Repr

inductive Target where
  | name | text | oid | int2
  deriving DecidableEq, Repr

def Target.oidNumber : Target → Nat
  | .name => 19 | .text => 25 | .oid => 26 | .int2 => 21

structure Signature where
  procedure : Nat
  parameters : List Target
  deriving DecidableEq, Repr

private def standard (first : Nat) (obj : Target := .text) : List Signature :=
  [⟨first, [.name,obj,.text]⟩, ⟨first+1, [.name,.oid,.text]⟩,
   ⟨first+2, [.oid,obj,.text]⟩, ⟨first+3, [.oid,.oid,.text]⟩,
   ⟨first+4, [obj,.text]⟩, ⟨first+5, [.oid,.text]⟩]

def family : String → List Signature
  | "has_any_column_privilege" => standard 3024
  | "has_database_privilege" => standard 2250
  | "has_foreign_data_wrapper_privilege" => standard 3000
  | "has_function_privilege" => standard 2256
  | "has_language_privilege" => standard 2262
  | "has_schema_privilege" => standard 2268
  | "has_sequence_privilege" => standard 2181
  | "has_server_privilege" => standard 3006
  | "has_table_privilege" => standard 1922
  | "has_tablespace_privilege" => standard 2390
  | "has_type_privilege" => standard 3138
  | "pg_has_role" => standard 2705 .name
  | "has_parameter_privilege" =>
    [⟨6205,[.name,.text,.text]⟩, ⟨6206,[.oid,.text,.text]⟩, ⟨6207,[.text,.text]⟩]
  | "has_column_privilege" =>
    [⟨3012,[.name,.text,.text,.text]⟩, ⟨3013,[.name,.text,.int2,.text]⟩,
     ⟨3014,[.name,.oid,.text,.text]⟩, ⟨3015,[.name,.oid,.int2,.text]⟩,
     ⟨3016,[.oid,.text,.text,.text]⟩, ⟨3017,[.oid,.text,.int2,.text]⟩,
     ⟨3018,[.oid,.oid,.text,.text]⟩, ⟨3019,[.oid,.oid,.int2,.text]⟩,
     ⟨3020,[.text,.text,.text]⟩, ⟨3021,[.text,.int2,.text]⟩,
     ⟨3022,[.oid,.text,.text]⟩, ⟨3023,[.oid,.int2,.text]⟩]
  | _ => []

/-- Only input types with a fully audited cast row may reach this relation.
An integer can implicitly become oid. It cannot narrow to int2. -/
def accepts : Input → Target → Bool
  | .unknown, _ => true
  | .string, .name | .string, .text => true
  | .integer, .oid | .small, .oid | .objectId, .oid | .small, .int2 => true
  | _, _ => false

def viable : List Input → List Target → Bool
  | [], [] => true
  | i :: xs, t :: ts => accepts i t && viable xs ts
  | _, _ => false

def textual : Target → Bool
  | .text | .name => true
  | _ => false

/-- The winning string category must be available simultaneously at
every unknown position, including NULL. -/
def preferred : List Input → List Target → Bool
  | [], [] => true
  | i :: xs, t :: ts => (decide (i ≠ .unknown) || textual t) && preferred xs ts
  | _, _ => false

/-- Every viable rival must agree on all known positions (so exact and
preferred type scoring cannot eliminate the winner). At each unknown
position it either agrees or loses the string category vote. -/
inductive Dominates : List Input → List Target → List Target → Prop
  | nil : Dominates [] [] []
  | equal : Dominates xs ts us → Dominates (x :: xs) (t :: ts) (t :: us)
  | string : textual t = true → textual u = false → Dominates xs ts us →
      Dominates (.unknown :: xs) (t :: ts) (u :: us)

theorem Dominates.unique {xs ts us} (h : Dominates xs ts us)
    (accepted : preferred xs us = true) : ts = us := by
  induction h with
  | nil => rfl
  | equal _ ih => exact congrArg _ (ih (Bool.and_eq_true_iff.mp accepted).2)
  | string _ loses _ _ => simp [preferred, loses] at accepted

structure Winner (familyRows : List Signature) (xs : List Input) (p : Signature) : Prop where
  present : p ∈ familyRows
  possible : viable xs p.parameters = true
  selects : preferred xs p.parameters = true
  maximal : ∀ q ∈ familyRows, viable xs q.parameters = true → Dominates xs p.parameters q.parameters
  distinct : ∀ q ∈ familyRows, q.parameters = p.parameters → q.procedure = p.procedure

theorem Winner.onlyChoice (h : Winner rows xs p) (member : q ∈ rows)
    (v : viable xs q.parameters = true) (s : preferred xs q.parameters = true) :
    q.procedure = p.procedure :=
  h.distinct q member ((h.maximal q member v).unique s).symm

inductive Resolution (n : String) (xs : List Input) : Option Signature → Prop
  | found : Winner (family n) xs p → Resolution n xs (some p)
  | absent : family n ≠ [] → (∀ p ∈ family n, viable xs p.parameters = false) →
      Resolution n xs none

theorem Resolution.deterministic {a b} (x : Resolution n xs a) (y : Resolution n xs b) :
    a.map Signature.procedure = b.map Signature.procedure := by
  cases x with
  | absent _ h =>
    cases y with
    | absent => rfl
    | found w => exact False.elim (by simpa [h _ w.present] using w.possible)
  | found w =>
    cases y with
    | absent _ h => exact False.elim (by simpa [h _ w.present] using w.possible)
    | found z => exact congrArg some (z.onlyChoice w.present w.possible w.selects)

end SQLean.PrivilegeCall
