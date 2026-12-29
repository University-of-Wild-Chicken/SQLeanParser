import SQLean.PLpgSQL.Spec
import SQLean.RenderContract.SerializationProofs

namespace SQLean.Tests.PLPerformSets
open Advanced PLpgSQL SelectContract

/-- No compound binding may silently drop the ALL flag. -/
example (bind : CompoundBinding profile ctx locals q sql)
    (shape : q.body = .set .except true l r)
    (rendered : sql.body = .set .except false a b) : False := by
  obtain ⟨_,_,h,_⟩ := bind.set_shape shape
  rw [rendered] at h
  cases h

/-- SQL's common type derivation consumes one column on each side. -/
private theorem widths (h : SetColumnsValid op all l r cols) :
    l.length = cols.length ∧ r.length = cols.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ _ _ _ _ _ _ _ ih => simp [ih.1, ih.2]

/-- Even though PERFORM discards the result, the proof checks equal
widths and the leftmost output names still determine set ordering. -/
example (bind : CompoundBinding profile ctx locals q sql)
    (shape : q.body = .set op all l r)
    (ordinary : sql.recursive = false)
    (valid : QueryValid profile ctx.readCatalog (queryParams ctx locals) [] sql output uses) :
    ∃ left right, SetColumnsValid op all left right output ∧ left.length = right.length ∧
      SetOrdersValid output q.orderBy := by
  obtain ⟨_,_,body,sort,_⟩ := bind.set_shape shape
  cases valid <;> try contradiction
  case recursiveWith => simp_all
  case set =>
    cases body
    rw [← sort]
    rename_i orders columns _ _ _ _
    exact ⟨_,_,columns,(widths columns).1.trans (widths columns).2.symm,orders⟩

example (q : Advanced.Query) :
    performSql false (RenderContract.translateParameters q) = performSql true q :=
  RenderContract.performSql_translation q false

example (q : Advanced.Query) :
    plSelectSql true (RenderContract.translateParameters q) = plSelectSql true q :=
  RenderContract.plSelectSql_translation q true

end SQLean.Tests.PLPerformSets
