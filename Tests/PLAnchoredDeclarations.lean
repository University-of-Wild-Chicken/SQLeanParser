import SQLean.PLpgSQL.Spec

namespace SQLean.PLpgSQL
open Advanced SelectContract

example (h : RowDefault profile ctx locals cols true init) :
    ∃ es, init = some (.inl (.row es)) ∧ FieldValues profile ctx locals cols es :=
  h.required_constructor

example (h : CursorParameters p c ctx locals formals args final inner) :
    args.length = formals.length := h.arity

example (ctx : Context) (h : ctx.compositeRow? ns t = some cols) :
    ctx.anchorRow? ns t = some cols := ctx.anchorRow_supplied h

example : cursorAssignments? CursorSlot.name [.row "a" [], .row "b" []]
    [.named "a" .null .assignment, .named "a" .null .assignment] = none := by rfl

example : cursorAssignments? CursorSlot.name [.row "r" []] [.named "r" .null .assignment] =
    some [(.null,.row "r" [])] := by rfl

end SQLean.PLpgSQL
