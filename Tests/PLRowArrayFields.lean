import SQLean.PLpgSQL.Spec

namespace SQLean.PLpgSQL
open Advanced SelectContract

example (ctx : Context) (n : Name) (cols : List OutputColumn) :
    (ctx.withRowArray n true cols).rowArrays.lookup n = some (true,nullableFields cols) :=
  ctx.withRowArray_lookup n true cols

example (h : RowArrayIndex p ctx locals n xs cols) (h' : ctx.rowArrays.lookup n = some (true,other)) :
    False := h.writable other h'

example (h : RowArrayField p ctx locals cols path e) :
    ∃ f rest, path = .field f :: rest := h.startsWithField

example (h : RowArrayField p ctx locals cols [.field f] e) :
    ∃ c, cols.find? (·.name == f) = some c ∧ ValueFits p ctx locals c.type e := by
  cases h with
  | field present value => exact ⟨_,present,value⟩

example : pointIndices [.index .null, .slice none none] = false := by rfl
example : pointIndices [] = false := by rfl
example : pointIndices [.index x, .index y] = true := by rfl

example (c : OutputColumn) (h : c.type.base.isArray = true) : rowArrayProjections [c] = [] := by
  simp [rowArrayProjections, h]

end SQLean.PLpgSQL
