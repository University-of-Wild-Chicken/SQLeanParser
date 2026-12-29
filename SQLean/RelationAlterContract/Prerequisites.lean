import SQLean.RelationAlterContract.Spec

namespace SQLean.RelationAlterContract.Prerequisites
open Advanced

inductive Defect where
  | selfReference | incompatibleKinds | expression | collation | storage | options | identity
  deriving Repr, DecidableEq

def defect (cmd : RelationAlteration) : Option Defect :=
  if selfReference cmd then some .selfReference
  else if incompatibleKinds cmd then some .incompatibleKinds
  else if forbiddenExpression cmd then some .expression
  else if wrongCollation cmd then some .collation
  else if wrongStorage cmd then some .storage
  else if unknownOption cmd then some .options
  else if invalidIdentity cmd then some .identity
  else none

theorem admitted (ok : Admissible cmd) : defect cmd = none := by
  simp [defect,ok.distinct,ok.kinds,ok.stored,ok.collation,ok.storage,ok.options,ok.identity]

theorem admitted_of_clear (h : defect cmd = none) : Admissible cmd := by
  unfold defect at h
  repeat' first | contradiction | split at h
  rename_i a b c d e f g
  exact ⟨Bool.eq_false_iff.mpr a,Bool.eq_false_iff.mpr b,Bool.eq_false_iff.mpr c,
    Bool.eq_false_iff.mpr d,Bool.eq_false_iff.mpr e,Bool.eq_false_iff.mpr f,Bool.eq_false_iff.mpr g⟩

theorem admissible_iff : Admissible cmd ↔ defect cmd = none :=
  ⟨admitted,admitted_of_clear⟩

def evidence (cmd : RelationAlteration) : Option (PLift (Admissible cmd)) :=
  match h : defect cmd with
  | none => some ⟨admitted_of_clear h⟩
  | some _ => none

theorem excludes (bad : defect cmd = some issue) : ¬ ∃ after, Transition s cmd after := by
  rintro ⟨_,_,_,_,ok⟩
  rw [admitted ok] at bad
  contradiction

theorem excludesCertificate (bad : defect cmd = some issue) : ¬ Nonempty (Certificate s cmd) := by
  rintro ⟨cert⟩
  exact excludes bad ⟨cert.after,cert.valid⟩

end SQLean.RelationAlterContract.Prerequisites
