import SQLean.PLpgSQL.Spec

namespace SQLean.Tests
open Advanced PLpgSQL

example (ctx : Context) (locals : Locals) (cols : List SelectContract.OutputColumn) :
    PositionedDestination ctx locals cols false none ctx := .command

example (ctx after : Context) (locals : Locals) (cols : List SelectContract.OutputColumn) :
    ¬ PositionedDestination ctx locals cols true none after := by
  intro h
  cases h

example (ctx after : Context) (locals : Locals) (cols : List SelectContract.OutputColumn)
    (strict : Bool) (targets : List (Name × Option Name)) :
    ¬ PositionedDestination ctx locals cols false (some (strict, targets)) after := by
  intro h
  cases h

example (c : PLPositionedClauses) (assignments : List Advanced.Assignment) :
    (PLPositionedWrite.updateRows none "t" (some "z") assignments c).command =
      .update { schema := none, table := "t", alias := some "z", assignments,
                fromSource := c.source, returning := c.returning } := rfl

example (c : PLPositionedClauses) :
    (PLPositionedWrite.deleteRows none "t" none c).command false =
      .delete { schema := none, table := "t", alias := none, usingSource := c.source,
                returning := [] } := rfl

example (decl : BoundCursor) :
    ({decl with scroll := some true, rowLocked := some true} : BoundCursor).canOpen = false := by
  simp [BoundCursor.canOpen, scrollAllowed]

example (locked : Option Bool) : scrollAllowed none locked = true := rfl
example (locked : Option Bool) : scrollAllowed (some false) locked = true := rfl
example : scrollAllowed (some true) (some false) = true := rfl
example : scrollAllowed (some true) none = false := rfl

end SQLean.Tests
