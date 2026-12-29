import SQLean.VisibleScalar.Lookup

/-! Compare the effective input vectors of all visible declarations.
A path can hide a declaration with the same effective input vector. It
cannot hide a different vector merely because it occurs later. -/
namespace SQLean.VisibleScalar
open SelectContract

abbrev Signature := List ScalarType

/-- Expansion, omission of trailing defaults and arity filtering precede
type comparisons. Choice recovers the first namespace and all ties after
a unique vector is selected. -/
def effectiveInputs (s : Snapshot) (n : String) (marked : Bool) (arity : Nat)
    (stock : List Entry) : List Signature :=
  ((stock ++ s.entries).filterMap fun r =>
    if r.name == n then r.effective marked arity else none).eraseDups

/-- The extra polymorphic unary signatures cannot survive the preference
for TEXT on an unknown input. For known inputs and polymorphic families
without a complete comparison, only an exact match can be certified. -/
def closedRanking (n : String) (args : List ScalarInput) (vectors : List Signature) : Bool :=
  let arity := args.length
  let complete :=
    if (additionalStock n).isSome then additionalComplete n
    else hasStockName n && !(n == "width_bucket" && arity == 2) &&
      (!rankingHasPseudo n arity ||
        ((args matches [.unknown _]) && vectors.contains [.text]))
  complete && args.all (fun a => a.base.all (fun t => rankingInput t.unmodified)) &&
    vectors.all (·.all rankingInput)

def exactInputs? (args : List ScalarInput) (vectors : List Signature) : Option Signature :=
  (args.mapM fun (a : ScalarInput) => a.base.map ScalarType.unmodified : Option Signature).filter vectors.contains

/-- Do not turn an empty ranking into 42883 unless every candidate
independently fails the implicit-coercion test. -/
def resolveInputs? (n : String) (args : List ScalarInput) (vectors : List Signature) :
    Option (List Signature) :=
  match exactInputs? args vectors with
  | some inputs => some [inputs]
  | none =>
    if closedRanking n args vectors then
      if vectors.any (acceptsCatalogInputs args) then
        match rankCatalogBy id args vectors with
        | [] => none
        | a :: rest => some (a :: rest)
      else some []
    else none

def signatures? (s : Snapshot) (n : String) (marked : Bool) (args : List ScalarInput) :
    Option (List Signature) := do
  -- An unknown string or NULL can be coerced to an application row.
  -- Scalar ranking alone cannot eliminate that competitor.
  guard (!s.rows.any (·.name == n) || args.head?.any (·.base.isSome))
  let stock ← concreteStock? n args.length
  resolveInputs? n args (effectiveInputs s n marked args.length stock)

theorem missing_excludes_all {n : String} {args : List ScalarInput} {vectors : List Signature}
    (missing : resolveInputs? n args vectors = some []) :
    closedRanking n args vectors = true ∧
      ∀ ts ∈ vectors, acceptsCatalogInputs args ts = false := by
  unfold resolveInputs? at missing
  split at missing
  · cases missing
  split at missing
  · rename_i closed
    split at missing
    · split at missing <;> cases missing
    · rename_i noMatch
      have absent := List.any_eq_false.mp (Bool.eq_false_iff.mpr noMatch)
      exact ⟨closed,fun ts ht => Bool.eq_false_iff.mpr (absent ts ht)⟩
  · cases missing

theorem coerced_input {n : String} {args : List ScalarInput} {vectors winners : List Signature}
    {types : Signature} (noExact : exactInputs? args vectors = none)
    (ranked : resolveInputs? n args vectors = some winners) (member : types ∈ winners) :
    closedRanking n args vectors = true ∧ types ∈ vectors ∧ acceptsCatalogInputs args types = true := by
  unfold resolveInputs? at ranked
  rw [noExact] at ranked
  dsimp only at ranked
  split at ranked
  · rename_i closed
    split at ranked
    · split at ranked
      · contradiction
      · rename_i a rest h
        have selected : types ∈ rankCatalogBy id args vectors := by
          rw [h, Option.some.inj ranked]
          exact member
        exact ⟨closed,rankCatalogBy_sound selected⟩
    · cases ranked
      contradiction
  · contradiction

end SQLean.VisibleScalar
