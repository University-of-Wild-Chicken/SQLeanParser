import SQLean.PLpgSQL.TriggerFallthrough

namespace SQLean.Tests.PLpgSQLTriggerFallthrough
open SQLean.Advanced SQLean.PLpgSQL
open TriggerFallthrough TriggerTransfer

private def update : SQLean.Advanced.Expr :=
  .binary .eq (.column none "tg_op" none) (.literal (.text "UPDATE"))

private def rowLevel : SQLean.Advanced.Expr :=
  .binary .eq (.column none "tg_level" none) (.literal (.text "ROW"))

private def ret : PLProgram := .returnValue .null .done

private def command : PLProgram :=
  .branch update
    (.branch (.literal (.bool false)) ret .done .done)
    (.branch rowLevel (.skip .done) .done .done)
    (.skip .done)

private theorem quiet : Silent command :=
  .both .operation (.no .done .done) (.both .level (.skip .done) .done .done) (.skip .done)

#guard (silent? .done).isSome
#guard (silent? command).isSome
#guard (silent? (.branch (.literal (.bool true)) .done ret .done)).isSome
#guard (silent? (.branch (.literal (.bool false)) .done ret .done)).isNone
#guard (silent? (.branch rowLevel .done .done ret)).isNone
#guard (silent? (.branch update ret .done .done)).isNone
#guard (silent? (.branch update .done ret .done)).isNone
#guard (silent? (.branch (.column (some "new") "flag" none) .done .done .done)).isNone
#guard (silent? (.raiseMessage .notice "hello" [] .done)).isNone
#guard (silent? (.perform (.literal (.int 1)) .done)).isNone
#guard (silent? ret).isNone

example (observe : SQLean.Advanced.Expr → Bool) : completes observe command = true :=
  quiet.all_observations observe

example (e : Environment) (f : Frame) :
    Runs e ⟨f,[command]⟩ answer ↔ answer = ⟨f,.failed "2F005"⟩ :=
  quiet.exact

example (h : Runs e ⟨f,[command]⟩ answer) :
    answer.frame = f ∧ answer.signal ≠ .returned image := by
  rw [quiet.exact.mp h]
  exact ⟨rfl,by simp⟩

example : ¬ Silent ret := by intro h; cases h

end SQLean.Tests.PLpgSQLTriggerFallthrough
