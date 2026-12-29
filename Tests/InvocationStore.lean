import SQLean.PLpgSQL.InvocationFlow

namespace SQLean.Tests.InvocationStore
open Advanced PLpgSQL PLpgSQL.InvocationFlow

private def x : Advanced.Expr := .column none "x" none
private def n : Advanced.Expr := .column none "n" none
private def one : Advanced.Expr := .literal (.int 1)
private def incoming (v : Option Int) : Scope := ⟨"f",[(some "x",.int v)],[]⟩
private def compute (v : Option Int) (p : PLProgram) (budget := 64) :=
  (Store.run budget (Store.start (incoming v) p)).map Subtype.val

private def bump : PLProgram :=
  .assign "x" (.binary .add x one) (.returnValue (.parameter (.numbered 1)) .done)

#guard compute (some 3) bump == some (.returned (some 4))
#guard compute (some 3) bump 1 == none
#guard compute none bump == some (.returned none)
#guard compute (some 2147483647) bump == some (.failed .overflow)
#guard compute (some 0) (.assign "other" one .done) == none
#guard compute (some 0) (.assign "x" (.binary .div one x) .done) == some (.failed .divisionByZero)

private def sum : PLProgram :=
  .declared [.scalar ⟨"n",⟨.int,[]⟩,false,false,some (.literal (.int 0))⟩]
    (.forRange none "x" false one x none (.assign "n" (.binary .add n x) .done)
      (.returnValue (.binary .add n x) .done)) .done

-- The sum includes each index once. On leaving the loop x denotes its
-- original argument again, including when no iteration ran.
#guard compute (some 4) sum == some (.returned (some 14))
#guard compute (some 0) sum == some (.returned (some 0))
#guard compute (some (-1)) sum == some (.returned (some (-1)))
#guard compute none sum == some (.failed .nullBound)
#guard compute (some 100) sum == none
#guard compute (some 100) sum 512 == some (.returned (some 5150))

private def countDown : PLProgram :=
  .loopStmt none (some (.binary .gt x one)) (.assign "x" (.binary .sub x one) .done)
    (.returnValue x .done)

#guard compute (some 7) countDown == some (.returned (some 1))
#guard compute none countDown == some (.returned none)
#guard compute (some 2) (.loopStmt none none .done .done) == none

private def found : PLProgram :=
  .forRange none "i" false one x none (.transfer false none none .done)
    (.branch (.column none "found" none) (.returnValue one .done) .done .done)

#guard compute (some 0) found == some .normal
#guard compute (some 1) found == some (.returned (some 1))

private def booleanScope (v : Option Bool) : Scope := ⟨"f",[(some "x",.flag v)],[]⟩
private def flip : PLProgram :=
  .assign "x" (.unary .not x)
    (.branch (.binary .and (.column (some "f") "x" none) (.parameter (.numbered 1)))
      (.returnValue one .done) .done .done)

#guard (Store.run 20 (Store.start (booleanScope (some false)) flip)).map Subtype.val == some (.returned (some 1))
#guard (Store.run 20 (Store.start (booleanScope none) flip)).map Subtype.val == some .normal
#guard (Store.write? (booleanScope none) "x" (some 0)).isNone
#guard (Store.writeScalar? (incoming none) "x" (.flag none)).isNone
#guard Store.truth? (booleanScope none) false (.binary .and x (.literal (.bool false))) == some (some false)
#guard Store.truth? (booleanScope none) true (.binary .or x (.column none "found" none)) == some (some true)
#guard Store.truth? (booleanScope none) false (.binary .or x (.column none "found" none)) == some none

-- An erroneous operand is not a SQL NULL, even if another operand
-- would make the result independent of a known NULL.
private def nonzero : Advanced.Expr := .binary .gt (.binary .div one x) one
#guard Store.truth? (incoming (some 0)) false (.binary .and (.literal (.bool false)) nonzero) == none
#guard Store.truth? (incoming (some 0)) false (.binary .or (.literal (.bool true)) nonzero) == none

private def fixed (constant required : Bool) : PLProgram :=
  .declared [.scalar ⟨"n",⟨.bool,[]⟩,constant,required,some (.literal (.bool true))⟩]
    (.assign "n" .null (.branch (.isNull n false) (.returnValue one .done) .done .done)) .done

#guard compute none (fixed false false) == some (.returned (some 1))
#guard compute none (fixed true false) == none
#guard compute none (fixed false true) == none

private def status : Advanced.Expr := .column none "found" none
private def booleanCase (choices : List Advanced.Expr) : PLProgram :=
  .caseStmt (some status) (.whenArm choices .done .missing) .done

#guard compute (some 0) (booleanCase [nonzero]) == some (.failed .divisionByZero)
#guard compute (some 0) (booleanCase [.isNull nonzero false]) == some (.failed .divisionByZero)
#guard compute (some 0) (booleanCase [.binary .eq status nonzero]) == some (.failed .divisionByZero)
#guard compute (some 0) (booleanCase [.binary .eq nonzero status]) == some (.failed .divisionByZero)
#guard (compute (some 0) (booleanCase [.binary .eq nonzero nonzero])).isNone
#guard (compute (some 0) (booleanCase [nonzero,status])).isNone

private def receive (strict : Bool) (pred : Option Advanced.Expr) : PLProgram :=
  .selectInto [x] strict ["x"] pred
    (.branch status (.returnValue x .done)
      (.branch (.isNull x false) (.returnValue one .done) .done .done) .done)

#guard compute none (receive true none) == some (.returned none)
#guard compute (some 4) (receive false (some status)) == some (.returned (some 1))
#guard compute (some 4) (receive true (some status)) == some (.failed .noDataFound)
#guard compute (some 4) (.perform .null (receive true (some status))) == some (.returned (some 4))
#guard compute (some 0) (.perform nonzero (receive true none)) == some (.failed .divisionByZero)
#guard (Store.selected? false (.ok false) (.error .overflow)).isNone
#guard (Store.selected? true (.error .divisionByZero) (.error .overflow)).isNone

example (a : Store.Terminates start (.returned val)) (err : Fault) :
    ¬ Store.Terminates start (.failed err) := by
  intro bad
  have := a.unique bad
  contradiction

example (s : Store.State) (x y : Finish) (hx : Store.Terminates s x) (hy : Store.Terminates s y) :
    ∃ k, ∀ j ≥ k, (Store.run j s).map Subtype.val = some y ∧ y = x := by
  obtain ⟨k,run⟩ := hy.recover
  exact ⟨k,fun j large => ⟨run j large,hy.unique hx⟩⟩

end SQLean.Tests.InvocationStore
