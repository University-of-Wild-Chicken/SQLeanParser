import SQLean.PLpgSQL.InvocationFlow

namespace SQLean.Tests.InvocationHandlers
open Advanced PLpgSQL PLpgSQL.InvocationFlow

private def x : Advanced.Expr := .column none "x" none
private def one : Advanced.Expr := .literal (.int 1)
private def divide : Advanced.Expr := .binary .div one x
private def arg (v : Option Int) : Scope := ⟨"f",[(some "x",.int v)],[]⟩
private def compute (v : Option Int) (p : PLProgram) :=
  (Store.run 100 (Store.start (arg v) p)).map Subtype.val

private def ret := PLProgram.returnValue one .done
private def useArg := PLProgram.returnValue x .done
private def recoverDiv (body : PLProgram) : PLProgram :=
  .handled [] body (.last [.named "division_by_zero"] ret) .done

#guard compute (some 0) (recoverDiv (.returnValue divide .done)) == some (.returned (some 1))
#guard compute none (recoverDiv (.returnValue divide .done)) == some (.returned none)

-- The category arm owns this exception before the more specific arm.
private def ordered : PLProgram :=
  .handled [] (.perform divide .done)
    (.more [.named "data_exception"] useArg (.last [.sqlstate "22012"] ret)) .done

#guard compute (some 0) ordered == some (.returned (some 0))
#guard compute (some 1) ordered == some .normal

example (code : String) :
    conditionMatches code (.sqlstate "00000") = conditionMatches code .others := rfl

#guard compute (some 0) (.handled [] (.perform divide .done)
    (.more [.sqlstate "00000"] .done (.last [.others] ret)) .done) == some .normal

private def keep : PLProgram :=
  .handled [] (.assign "x" (.binary .add x one) (.assign "x" divide .done))
    (.last [.others] useArg) .done

#guard compute (some (-1)) keep == some (.returned (some 0))
#guard compute (some 2147483647) keep == some (.returned (some 2147483647))

private def repeatError : PLProgram :=
  .handled [] (.perform divide .done)
    (.more [.named "division_by_zero"] (.rethrow .done) (.last [.others] useArg)) .done

#guard compute (some 0) repeatError == some (.failed .divisionByZero)
#guard compute (some 0) (recoverDiv repeatError) == some (.returned (some 1))
#guard (compute (some 0) (.rethrow .done)).isNone

private def state (code : String) : PLProgram :=
  .handled [] (.raiseStructured .exception (.sqlstate code) [] .done)
    (.last [.others] ret) .done

#guard compute none (state "PX123") == some (.returned (some 1))
#guard compute none (state "P0004") == some (.failed (.explicit "P0004"))
#guard compute none (state "57014") == some (.failed (.explicit "57014"))

-- A fault evaluating a message precedes its declared exception.
#guard compute (some 0) (recoverDiv (.raiseMessage .exception "%" [divide] .done)) ==
  some (.returned (some 1))
#guard compute (some 1) (recoverDiv (.raiseMessage .exception "%" [divide] .done)) ==
  some (.failed (.explicit "P0001"))

private def initError : PLProgram :=
  .handled [.scalar ⟨"y",⟨.int,[]⟩,false,false,some divide⟩] .done (.last [.others] useArg) .done

#guard compute (some 0) initError == some (.failed .divisionByZero)
#guard compute (some 0) (recoverDiv initError) == some (.returned (some 1))

end SQLean.Tests.InvocationHandlers
