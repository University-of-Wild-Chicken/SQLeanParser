import SQLean.DDLContract.TableStorageSpec

/-! Necessary conditions on the typed CREATE TABLE declaration. A guarded
statement can skip the declaration when a relation already occupies the
target. This judgment does not choose a first SQLSTATE. -/
namespace SQLean.DDLContract.CreationPrerequisites
open Advanced

inductive Defect where
  | defaultCheck | defaultBound | repeatedParent | repeatedOverride | temporaryParent | heapOption
  | heapValue | columnRules | partitionRules
  | boundShape | physical | binding
  deriving Repr, DecidableEq

private def shapeDefect (c : CreateTable) : Option Defect :=
  if !DeclarationShape.compatibleBounds c.options.origin then some .boundShape
  else if DeclarationShape.badStorage c then some .physical
  else if DeclarationShape.badBinding c then some .binding
  else none

private theorem shape_clear (clear : shapeDefect c = none) :
    DeclarationShape.compatibleBounds c.options.origin = true ∧
    DeclarationShape.badStorage c = false ∧ DeclarationShape.badBinding c = false := by
  unfold shapeDefect at clear
  repeat' first | contradiction | split at clear
  rename_i bounds storage binding
  exact ⟨by simpa using bounds,Bool.eq_false_iff.mpr storage,Bool.eq_false_iff.mpr binding⟩

/-- Repeated parents and typed-table overrides refer to identities, so
neither the presence of a source nor a different lookup path can fix
the declaration. A missing source may nevertheless fail earlier. -/
def defect (c : CreateTable) : Option Defect :=
  if c.ifNotExists then none
  else if c.options.declarations.any checkMarker then some .defaultCheck
  else if boundMarker c.options.origin then some .defaultBound
  else if ¬ c.options.inherits.Nodup then some .repeatedParent
  else if ¬ (overrides c).Nodup then some .repeatedOverride
  else if sameTemporaryParent c then some .temporaryParent
  else if unknownOption c.options then some .heapOption
  else if badHeapSettings c.options then some .heapValue
  else if impossibleColumn c then some .columnRules
  else if impossiblePartition c then some .partitionRules
  else shapeDefect c

theorem admitted (ok : Admissible c) : defect c = none := by
  cases ok with
  | skip h => simp [defect,h]
  | create h => simp [defect,h.check,h.bound,h.parents,h.attributes,h.placement,h.setting,h.values,h.columns,h.partition,
      shapeDefect,h.bounds,h.storage,h.binding]

theorem excludes (bad : defect c = some issue) : ¬ Admissible c := by
  intro ok
  rw [admitted ok] at bad
  contradiction

theorem admitted_of_clear (clear : defect c = none) : Admissible c := by
  unfold defect at clear
  split at clear
  · exact .skip (by assumption)
  repeat' first | contradiction | split at clear
  rename_i unguarded checks bounds parents attributes placement option values columns partition
  obtain ⟨compatible,storage,binding⟩ := shape_clear clear
  exact .create ⟨Bool.eq_false_iff.mpr checks,Bool.eq_false_iff.mpr bounds,
    Decidable.byContradiction parents,Decidable.byContradiction attributes,
    Bool.eq_false_iff.mpr placement,Bool.eq_false_iff.mpr option,
    Bool.eq_false_iff.mpr values,Bool.eq_false_iff.mpr columns,Bool.eq_false_iff.mpr partition,
    compatible,storage,binding⟩

theorem admissible_iff : Admissible c ↔ defect c = none :=
  ⟨admitted,admitted_of_clear⟩

def evidence (c : CreateTable) : Option (PLift (Admissible c)) :=
  match h : defect c with
  | none => some ⟨admitted_of_clear h⟩
  | some _ => none

end SQLean.DDLContract.CreationPrerequisites

namespace SQLean.DDLContract.TableStorage

open Advanced

inductive Obstruction where
  | occupied
  | declaration (d : CreationPrerequisites.Defect)
  | permanentCommit
  | repeatedColumn
  deriving Repr, DecidableEq

def obstruction (tables : Catalog) (s : TableNamespace.State) (c : CreateTable)
    (x : Site) (target : Name) : Option Obstruction := do
  if s.relations.contains (target,c.name) then
    if c.ifNotExists then none else return .occupied
  if let some issue := CreationPrerequisites.defect {c with ifNotExists := false} then
    return .declaration issue
  if c.options.onCommit.isSome && !x.temp then return .permanentCommit
  if let some names := copiedNames? tables s c then
    if ¬names.Nodup then return .repeatedColumn
  none

theorem registration_iff :
    Registration tables s c x target ↔ obstruction tables s c x target = none := by
  constructor
  · intro ok
    cases ok with
    | skip guard occupied => simp [-List.contains_eq_mem,obstruction,occupied,guard]
    | fresh free valid commit distinct =>
      have clear := CreationPrerequisites.admitted
        (c := {c with ifNotExists := false}) (.create valid)
      have temp : (c.options.onCommit.isSome && !x.temp) = false := by
        cases h : c.options.onCommit.isSome with
        | true => simp [commit h]
        | false => rfl
      cases h : copiedNames? tables s c with
      | none => simp [-List.contains_eq_mem,obstruction,free,clear,temp,h]
      | some ns => simp [-List.contains_eq_mem,obstruction,free,clear,temp,h,distinct _ h]
  · intro clear
    cases occupied : s.relations.contains (target,c.name) with
    | true =>
      refine .skip ?_ occupied
      cases guard : c.ifNotExists <;> simp [-List.contains_eq_mem,obstruction,occupied,guard] at *
    | false =>
      cases checked : CreationPrerequisites.defect {c with ifNotExists := false} with
      | some issue => simp [-List.contains_eq_mem,obstruction,occupied,checked] at clear
      | none =>
        have valid : CreationPrerequisites.Fresh {c with ifNotExists := false} := by
          cases CreationPrerequisites.admitted_of_clear checked with
          | skip bad => contradiction
          | create ok => exact ok
        refine .fresh occupied valid ?_ ?_
        · intro h
          cases ht : x.temp <;> simp [-List.contains_eq_mem,obstruction,occupied,checked,h,ht] at *
        · intro names copied
          apply Decidable.byContradiction
          intro repeated
          simp [-List.contains_eq_mem,obstruction,occupied,checked,copied,repeated] at clear
          split at clear <;> contradiction

theorem obstruction_excludes (reached : opening tables s c x = .ok (some target))
    (blocked : obstruction tables s c x target = some issue)
    (agree : State.site st s c = x) : ¬ Nonempty (Certificate p tables ps s st c) := by
  rintro ⟨cert⟩
  have required := cert.registration
  rw [agree] at required
  rw [registration_iff.mp (required target reached)] at blocked
  contradiction

def registrationEvidence (tables : Catalog) (s : TableNamespace.State) (c : CreateTable)
    (x : Site) : Option (PLift (RegistrationRequired tables s c x)) := do
  match h : opening tables s c x with
  | .ok (some target) =>
    if clear : obstruction tables s c x target = none then
      return ⟨by
        intro t ok
        rw [h] at ok
        cases ok
        exact registration_iff.mpr clear⟩
    none
  | .ok none => return ⟨by intro t ok; rw [h] at ok; cases ok⟩
  | .error _ => return ⟨by intro t ok; rw [h] at ok; cases ok⟩

theorem excludesCertificate (bad : CreationPrerequisites.defect c = some issue) :
    ¬ Nonempty (Certificate p tables ps s st c) := by
  rintro ⟨cert⟩
  exact CreationPrerequisites.excludes bad cert.admissible

end SQLean.DDLContract.TableStorage
