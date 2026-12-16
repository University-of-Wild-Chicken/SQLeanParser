import SQLean.RowPolicyContract.Spec
import SQLean.TriggerContract.Spec
import SQLean.CompositeContract.Spec
import SQLean.TableNamespace

/-! Catalog-independent refutations for stored row predicates. No part of
the proof assumes the checker returned a particular diagnostic. -/
namespace SQLean.StoredPredicate
open Advanced SelectContract

/-- These shapes force a DEFAULT node into an expression slot. They do
not include UPDATE assignment targets or INSERT value positions. -/
inductive Misplaced : Advanced.Expr → Prop where
  | negated (inner : Misplaced a) : Misplaced (.unary .not a)
  | bare : Misplaced .setToDefault
  | unary : Misplaced (.unary op .setToDefault)
  | binary : Misplaced (.binary op .setToDefault b)
  | nullTest : Misplaced (.isNull .setToDefault neg)
  | cast : Misplaced (.cast .setToDefault t)
  | collate : Misplaced (.collate .setToDefault n)
  | like : Misplaced (.pattern .setToDefault b insensitive)
  | regex : Misplaced (.regex .setToDefault b insensitive neg)
  | distinct : Misplaced (.distinctFrom .setToDefault b neg)
  | between : Misplaced (.between .setToDefault b c neg)
  | scalar : Misplaced (.pgScalar form (.setToDefault :: rest))
  | inList : Misplaced (.inList .setToDefault rest)

def refute : (e : Advanced.Expr) → Option (PLift (Misplaced e))
  | .unary .not a => (refute a).map fun bad => ⟨.negated bad.down⟩
  | .setToDefault => some ⟨.bare⟩
  | .unary _ .setToDefault => some ⟨.unary⟩
  | .binary _ .setToDefault _ => some ⟨.binary⟩
  | .isNull .setToDefault _ => some ⟨.nullTest⟩
  | .cast .setToDefault _ => some ⟨.cast⟩
  | .collate .setToDefault _ => some ⟨.collate⟩
  | .pattern .setToDefault _ _ => some ⟨.like⟩
  | .regex .setToDefault .. => some ⟨.regex⟩
  | .distinctFrom .setToDefault .. => some ⟨.distinct⟩
  | .between .setToDefault .. => some ⟨.between⟩
  | .pgScalar _ (.setToDefault :: _) => some ⟨.scalar⟩
  | .inList .setToDefault _ => some ⟨.inList⟩
  | _ => none

theorem default_not_typed :
    ¬ ExprValidCore subqueries params env scope .setToDefault t uses := by
  intro h
  cases h
  case foldedInteger folded => simp [rawIntegerValue] at folded

private theorem default_not_list :
    ¬ ExprListValidCore subqueries params env scope (.setToDefault :: rest) ts uses := by
  intro h
  cases h with
  | cons head _ => exact default_not_typed head

theorem Misplaced.excludesExpression (h : Misplaced e) :
    ¬ ExprValidCore subqueries params env scope e t uses := by
  intro typed
  induction h generalizing t uses with
  | negated inner ih =>
    cases typed with
    | foldedInteger folded => simp [rawIntegerValue] at folded
    | unary typed _ => exact ih typed
    | notLiteral _ => cases inner
  | _ => cases typed <;> first
    | exact default_not_typed (by assumption)
    | exact default_not_list (by assumption)
    | rename_i folded; simp [rawIntegerValue] at folded
    | rename_i op _ folded
      cases op <;> simp [rawIntegerValue] at folded

theorem Misplaced.excludesPredicate (h : Misplaced e) :
    ¬ PredicateValidCore subqueries profile params env scope (some e) uses := by
  intro predicate
  cases predicate with
  | present typed | booleanInput typed => exact h.excludesExpression typed

theorem Misplaced.excludesComposite (h : Misplaced e) :
    ¬ CompositeContract.Predicate p tables scope catalog (some e) := by
  intro valid
  cases valid with
  | ordinary proof => exact h.excludesPredicate proof
  | compare left =>
    cases h
    cases left with
    | ordinary typed => exact default_not_typed typed
    | field proof => cases proof
  | nullTest field => cases h; cases field

/-- A privilege inventory alone need not enumerate pg_class. Missing
unqualified targets require a complete relation search path. -/
def absent (ns : TableNamespace.State) (schema : Option Name) (name : Name) : Bool :=
  TableNamespace.idOK name && schema.isNone &&
    ns.searchPath.all fun sc => !ns.relations.contains (sc,name)

theorem absent_excludes_visible (h : absent ns schema name = true) (sc : Name) :
    TableNamespace.visible ns sc name = false := by
  simp only [absent, Bool.and_eq_true, List.all_eq_true] at h
  have missed : ns.searchPath.find? (fun n => ns.relations.contains (n,name)) = none :=
    List.find?_eq_none.mpr (by simpa using h.2)
  unfold TableNamespace.visible
  rw [missed]
  rfl

end SQLean.StoredPredicate

namespace SQLean.RowPolicyContract

theorem impossible_using (h : cmd.usingExpr = some expr) (bad : StoredPredicate.Misplaced expr) :
    ¬ Nonempty (Certificate profile tables state policies cmd composites) := by
  rintro ⟨c⟩
  have valid := c.usingValid
  rw [h] at valid
  exact bad.excludesComposite valid

theorem impossible_check (h : cmd.checkExpr = some expr) (bad : StoredPredicate.Misplaced expr) :
    ¬ Nonempty (Certificate profile tables state policies cmd composites) := by
  rintro ⟨c⟩
  have valid := c.checkValid
  rw [h] at valid
  exact bad.excludesComposite valid

end SQLean.RowPolicyContract

namespace SQLean.TriggerContract

theorem not_certified_of_misplaced (hw : c.condition = some (.expression e))
    (bad : StoredPredicate.Misplaced e) : ¬ Nonempty (Certificate p ts s c) := by
  rintro ⟨cert⟩
  have condition := cert.predicate
  rw [hw] at condition
  cases condition with
  | expression full _ => exact bad.excludesPredicate full

end SQLean.TriggerContract
